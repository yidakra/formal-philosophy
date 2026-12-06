"""Build the knowledge graph from the declaration index, the registry and the curated layer.

Usage: python3 kg/build.py [--check]

Inputs (all committed): index/*.json (scripts/index_upstream.py), registry/tasks.json,
kg/curated.json. Writes kg/graph.json (committed: metadata, hashes, locations and short source-status annotations)
and, when the local upstream copy exists, upstream/kg/graph_full.json (the same graph with
statement text, docstrings and cited passages; never committed).

Every edge carries a `basis`:
  machine   derived by Lean from elaborated terms (kernel-checked proof terms, collectAxioms,
            definitional fidelity checks); `verified` is true where the kernel checked the
            relation itself
  textual   derived mechanically from source text or hashes (module membership, imports,
            identical printed statements); exact but not a semantic check
  registry  recorded in registry/tasks.json by us; its status is the task's status
  heuristic derived from names; may be wrong
  curated   interpretative, written by hand in kg/curated.json; unreviewed unless stated

With --check, rebuilds in memory and fails if kg/graph.json or kg/citations.lock.json is stale.
"""
import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGES = ['notes-v3', 'openquestions-v5', 'pilot', 'bridge', 'companion']
OWN = {'pilot', 'bridge', 'companion'}
SOURCE_OF = {'notes-v3': 'arxiv-2609.26806v3', 'openquestions-v5': 'arxiv-2609.36279v5',
             'pilot': 'this-repository', 'bridge': 'this-repository', 'companion': 'this-repository'}
EMBEDDING_MODULES = {'Notes.HOMLinHOL', 'Notes.HOMLinHOLonlyK', 'Notes.HOMLinHOLonlyS4',
                     'PhilosophyPilot.HOML', 'PhilosophyPilot.Modal'}
PRIMITIVES = {'e', 'i', 'σ', 'τ', 'R', 'existsAt', 'P'}
BASE_POSTULATES = {'iNonempty', 'eNonempty'}
FRAME_CONDITIONS = {'Rrefl', 'Rsymm', 'Rtrans'}
AUTO_SUFFIXES = ('.rec', '.recOn', '.casesOn', '.noConfusion', '.noConfusionType', '.injEq',
                 '.inj', '.ctorIdx', '.below', '.brecOn', '.sizeOf_spec', '._sizeOf_1')
CONNECTIVE = re.compile(r'^(M[a-z]|«|⌊)')
MACHINE_VERIFIED = {'proof_uses', 'depends_on_assumption', 'uses_hypothesis', 'fidelity_checked'}
CURATED_TYPES = {'challenges', 'revises', 'responds_to', 'parody_of', 'supports'}
REVIEW = {'machine': 'not_required', 'textual': 'not_required', 'heuristic': 'unreviewed',
          'curated': 'unreviewed'}


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def load(path):
    return json.loads((ROOT / path).read_text(encoding='utf-8'))


def short(name):
    return name.rsplit('.', 1)[-1]


def is_auto(name):
    return name.endswith(AUTO_SUFFIXES) or '«' in name or '.match_' in name or '._' in name


class Graph:
    def __init__(self):
        self.nodes, self.edges, self._ekeys = {}, [], set()

    def node(self, nid, **attrs):
        n = self.nodes.setdefault(nid, {'id': nid})
        n.update({k: v for k, v in attrs.items() if v is not None})
        return n

    def edge(self, s, t, typ, basis, **attrs):
        if s == t or s not in self.nodes or t not in self.nodes:
            return False
        key = (s, t, typ)
        if key in self._ekeys:
            return True
        self._ekeys.add(key)
        e = {'s': s, 't': t, 'type': typ, 'basis': basis,
             'verified': basis == 'machine' and typ in MACHINE_VERIFIED}
        if basis in REVIEW:
            e['review_status'] = REVIEW[basis]
        e.update({k: v for k, v in attrs.items() if v is not None})
        self.edges.append(e)
        return True


def role_of(pkg, module, d):
    name, kind = d['name'], d['kind']
    s = short(name)
    if kind == 'axiom':
        if s in PRIMITIVES:
            return 'primitive'
        if s in BASE_POSTULATES:
            return 'base_postulate'
        if s in FRAME_CONDITIONS:
            return 'frame_condition'
        return 'theory_postulate'
    if module in EMBEDDING_MODULES or (pkg not in OWN and CONNECTIVE.match(s)):
        return 'embedding'
    if pkg not in OWN and s in PRIMITIVES:
        return 'primitive'
    if kind == 'inductive':
        return 'hypothesis_bundle' if s == 'Axioms' else 'structure'
    if kind == 'constructor':
        return 'constructor'
    if kind == 'theorem':
        if pkg in OWN and re.search(r'\.Axioms\.[^.]+$', name):
            return 'premise_field'
        if pkg in ('bridge', 'companion') and (s.endswith('_iff') or s in ('axioms', 'nonempty', 's5', 's4')):
            return 'fidelity_check'
        return 'theorem'
    return 'definition'


def module_logic(axioms):
    f = frozenset(axioms & FRAME_CONDITIONS)
    return {frozenset(): 'K', frozenset({'Rrefl', 'Rsymm', 'Rtrans'}): 'S5',
            frozenset({'Rrefl', 'Rtrans'}): 'S4', frozenset({'Rsymm'}): 'KB',
            frozenset({'Rrefl'}): 'T', frozenset({'Rtrans'}): 'K4',
            frozenset({'Rrefl', 'Rsymm'}): 'B'}.get(f, '+'.join(sorted(f)))


def theory_attrs(module):
    m = module.split('.', 1)[-1]
    quant = ('mixed' if 'AndersonQuant' in m else 'possibilist' if re.search(r'[Pp]oss', m)
             else 'actualist')
    fam = None
    for pat, f in [(r'GoedelVariantHOML1', 'goedel-v1'), (r'GoedelVariantHOML2|Variant2', 'goedel-v2'),
                   (r'Variant3Plain', 'goedel-v3plain'), (r'GoedelVariantHOML3|Variant3', 'goedel-v3'),
                   (r'Scott', 'scott'), (r'Evil', 'evil'), (r'Tests', 'base-tests'),
                   (r'HOMLinHOL', 'embedding'), (r'Th4FromConjunction', 'goedel-v2')]:
        if re.search(pat, m):
            fam = f
            break
    return {'variant_heuristic': fam, 'quantification_heuristic': quant}


def build(with_text=False):
    g = Graph()
    cur = load('kg/curated.json')
    reg = load('registry/tasks.json')
    idx = {p: load(f'index/{p}.json') for p in PACKAGES}

    for s in cur['sources']:
        g.node(f'src:{s["id"]}', kind='source', title=s['title'], url=s['url'], license=s['license'])

    # Modules and declarations.
    mod_pkg, mod_decls, mod_imports, mod_axioms, decls = {}, defaultdict(dict), {}, {}, {}
    for p in PACKAGES:
        for m in idx[p]['modules']:
            mod = m['module']
            mod_pkg[mod] = p
            mod_imports[mod] = m.get('imports', [])
            mod_axioms[mod] = {short(d['name']) for d in m['declarations'] if d['kind'] == 'axiom'}
            g.node(f'mod:{p}:{mod}', kind='module', package=p, module=mod, source=SOURCE_OF[p],
                   **({} if p in OWN else theory_attrs(mod)))
            for d in m['declarations']:
                name = d['name']
                if d['kind'] == 'recursor' or is_auto(name):
                    continue
                qual = name if p in OWN else f'{mod}.{name}'
                nid = f'decl:{p}:{qual}'
                line = d.get('line') or (d.get('pos') or {}).get('line')
                g.node(nid, kind='declaration', package=p, module=mod, name=qual, short=short(qual),
                       decl_kind=d['kind'], role=role_of(p, mod, d), line=line,
                       statement_sha256=d.get('statement_sha256') or (sha(d['type']) if 'type' in d else None),
                       value_hash=d.get('value_hash') or None,
                       nonstandard_axioms=d.get('nonstandard_axioms') or None,
                       axioms=d.get('axioms') if p in OWN else None,
                       uses_sorry=d.get('uses_sorry') or None,
                       doc=(d.get('doc') or None) if p == 'pilot' else None)
                decls[nid] = d
                mod_decls[mod][qual if p in OWN else name] = nid
        for ex in idx[p].get('anonymous_examples', []):
            g.node(f'ex:{p}:{ex["module"]}:{ex["line"]}', kind='example_claim', package=p,
                   module=ex['module'], line=ex['line'], name=ex['source_name'],
                   status_in_source=ex['status_in_source'], marker=ex['marker'],
                   annotation=ex['annotation'], statement_sha256=ex['statement_sha256'])

    closures = {}

    def closure(mod):
        if mod not in closures:
            seen, stack = set(), [mod]
            while stack:
                for im in mod_imports.get(stack.pop(), []):
                    if im in mod_pkg and im not in seen:
                        seen.add(im)
                        stack.append(im)
            closures[mod] = sorted(seen)
        return closures[mod]

    for mod, p in mod_pkg.items():
        mid = f'mod:{p}:{mod}'
        g.edge(mid, f'src:{SOURCE_OF[p]}', 'from_source', 'textual')
        for im in mod_imports[mod]:
            if im in mod_pkg:
                g.edge(mid, f'mod:{mod_pkg[im]}:{im}', 'imports', 'textual')
        if p not in OWN:
            ax = set(mod_axioms[mod])
            for im in closure(mod):
                ax |= mod_axioms[im]
            g.nodes[mid]['logic'] = module_logic(ax)

    def resolve(c, mod):
        for own in OWN:
            if f'decl:{own}:{c}' in g.nodes:
                return f'decl:{own}:{c}'
        if c in mod_decls[mod]:
            return mod_decls[mod][c]
        for im in closure(mod):
            if c in mod_decls[im]:
                return mod_decls[im][c]
        return None

    unresolved = defaultdict(int)
    for nid, d in decls.items():
        n = g.nodes[nid]
        mod = n['module']
        g.edge(nid, f'mod:{n["package"]}:{mod}', 'in_module', 'textual')
        for field in ('type_consts', 'value_consts'):
            for c in d.get(field, []):
                t = resolve(c, mod)
                if t is None:
                    unresolved[c] += 1
                    continue
                if t == nid or g.nodes[t].get('role') in ('embedding', 'primitive'):
                    continue
                et = 'statement_uses' if field == 'type_consts' else \
                    'proof_uses' if n['decl_kind'] == 'theorem' else 'definition_uses'
                g.edge(nid, t, et, 'machine')
        for a in d.get('nonstandard_axioms') or []:
            t = resolve(a, mod)
            if t and g.nodes[t].get('role') in ('theory_postulate', 'frame_condition', 'base_postulate'):
                g.edge(nid, t, 'depends_on_assumption', 'machine', via='collectAxioms')
    for n in [n for n in g.nodes.values() if n['kind'] == 'example_claim']:
        g.edge(n['id'], f'mod:{n["package"]}:{n["module"]}', 'in_module', 'textual')

    # Hypothesis fields used by our theorems: closure of proof_uses within our packages.
    uses = defaultdict(set)
    for e in g.edges:
        if e['type'] in ('proof_uses', 'definition_uses'):
            uses[e['s']].add(e['t'])
    memo = {}

    def fields(nid, stack=()):
        if nid in memo:
            return memo[nid]
        out = set()
        for t in uses.get(nid, ()):
            tn = g.nodes[t]
            if tn.get('role') == 'premise_field':
                out.add(t)
            elif t not in stack and tn.get('package') in OWN and tn.get('decl_kind') == 'theorem':
                out |= fields(t, stack + (nid,))
        memo[nid] = out
        return out

    for nid, n in list(g.nodes.items()):
        if n.get('package') == 'pilot' and n.get('role') == 'theorem':
            for f in sorted(fields(nid)):
                g.edge(nid, f, 'uses_hypothesis', 'machine', via='projection constants in proof terms',
                       caveat='a field used only through pattern matching on the bundle is not seen')

    # Identical printed statements across modules (canonical = first id).
    groups = defaultdict(list)
    for n in g.nodes.values():
        if n['kind'] in ('declaration', 'example_claim') and n.get('statement_sha256') and \
                n.get('role') not in ('embedding', 'primitive', 'constructor') and n.get('package') not in OWN:
            groups[(n['kind'], n['statement_sha256'], short(n.get('name') or ''))].append(n['id'])
    for ids in groups.values():
        ids.sort()
        for other in ids[1:]:
            g.edge(other, ids[0], 'same_printed_statement', 'textual',
                   caveat='same text and names; a name may denote different constants in different modules')

    # Fidelity checks (bridge, companion): our declaration against its upstream counterpart.
    examples_by_mod = defaultdict(list)
    for n in g.nodes.values():
        if n['kind'] == 'example_claim':
            examples_by_mod[n['module']].append(n)
    for nid, n in list(g.nodes.items()):
        if n.get('role') != 'fidelity_check':
            continue
        d = decls[nid]
        consts = set(d.get('type_consts', [])) | set(d.get('value_consts', []))
        ours = [f'decl:pilot:{c}' for c in sorted(consts) if f'decl:pilot:{c}' in g.nodes
                and g.nodes[f'decl:pilot:{c}']['role'] not in ('embedding', 'constructor')]
        ups = [m for m in closure(n['module']) if mod_pkg[m] not in OWN]
        base = n['short'][:-4] if n['short'].endswith('_iff') else None
        targets = set()
        if base:
            for m in ups:
                if base in mod_decls[m]:
                    targets.add(mod_decls[m][base])
                targets |= {x['id'] for x in examples_by_mod[m] if x['name'] == base}
        if not targets:
            for c in consts:
                for m in ups:
                    t = mod_decls[m].get(c)
                    if t and g.nodes[t]['role'] in ('theory_postulate', 'definition', 'frame_condition',
                                                    'base_postulate'):
                        targets.add(t)
        for o in ours:
            for t in sorted(targets):
                g.edge(o, t, 'fidelity_checked', 'machine', via=n['name'],
                       caveat=None if base else 'counterpart matched by the constants of the check')

    # Registry.
    for th in reg['theories']:
        tid = f'theory:{th["id"]}'
        g.node(tid, kind='theory', label=th['id'], summary=th['description'], file=th['file'])
        for sm in th.get('source_modules', []):
            mod = sm.split()[0]
            if mod in mod_pkg:
                g.edge(tid, f'mod:{mod_pkg[mod]}:{mod}', 'formalizes', 'registry')
        mod = th['file'][:-5].replace('/', '.')
        if mod in mod_pkg:
            g.edge(tid, f'mod:pilot:{mod}', 'realized_in', 'registry')
    theory_mods = {th['id']: [sm.split()[0] for sm in th.get('source_modules', [])] for th in reg['theories']}
    for pr in reg['premises']:
        pid = f'premise:{pr["id"]}'
        g.node(pid, kind='premise', label=pr['id'], theory=pr['theory'], lean=pr['lean'],
               upstream=pr.get('upstream'))
        g.edge(pid, f'theory:{pr["theory"]}', 'in_theory', 'registry')
        g.edge(pid, f'decl:pilot:{pr["lean"]}', 'realized_by', 'registry')
        for up in re.split(r',\s*', pr.get('upstream') or ''):
            for mod in theory_mods.get(pr['theory'], []):
                t = mod_decls.get(mod, {}).get(up)
                if t:
                    g.edge(pid, t, 'formalizes', 'registry')

    def passage(src, file, line, end):
        pid = f'psg:{src}:{file}:{line}-{end}'
        g.node(pid, kind='passage', source=src, file=file, line=line, end_line=end)
        g.edge(pid, f'src:{src}', 'part_of', 'textual')
        return pid

    def upstream_ref(ref):
        m = re.match(r'upstream:([^:]+):([^#]+?)(?::(\d+))?#(.*)$', ref)
        if not m:
            return None
        src, file, line, name = m.groups()
        if file.endswith('.lean'):
            mod = file[:-5].replace('/', '.')
            if mod not in mod_pkg:
                return None
            eid = f'ex:{mod_pkg[mod]}:{mod}:{line}'
            return eid if line and eid in g.nodes else mod_decls[mod].get(name)
        return passage(src, file, int(line), int(line)) if line else None

    for t in reg['tasks']:
        g.node(f'task:{t["id"]}', kind='task', label=t['id'], task_kind=t['kind'], status=t['status'],
               claim=t['claim'], context=t['context'], dependency_reading=t['dependency_reading'],
               expected_credit=t['expected_credit'], reviewer_notes=t.get('reviewer_notes'),
               source_location=t.get('source_location'), evidence=t.get('evidence'),
               declaration=t['declaration'])
    for t in reg['tasks']:
        tid, st = f'task:{t["id"]}', t['status']
        g.edge(tid, f'theory:{t["theory"]}', 'in_theory', 'registry', status=st)
        g.edge(tid, f'decl:pilot:{t["declaration"]}', 'realized_by', 'registry', status=st)
        for pr in t['premises']:
            g.edge(tid, f'premise:{pr}', 'assumes', 'registry', status=st)
        for r in t.get('relations', []):
            tgt = upstream_ref(r['target']) if r['target'].startswith('upstream:') else f'task:{r["target"]}'
            if not tgt:
                continue
            g.edge(tid, tgt, r['type'], 'registry', status=st)
            if st == 'machine_checked' and g.nodes[tgt]['kind'] == 'example_claim' \
                    and r['type'] == 'reproduces' and t['kind'] == 'countermodel':
                g.nodes[tgt]['local_status'] = 'countermodel_machine_checked_here'
            if st == 'machine_checked' and r['type'] == 'addresses':
                g.nodes[tgt]['local_status'] = 'addressed_by_unreviewed_result_here'
    for c in reg.get('candidate_targets', []):
        g.node(f'cand:{c["id"]}', kind='candidate_target', label=c['id'], status=c['status'],
               task_kind=c['kind'], upstream=c.get('upstream'), status_in_source=c.get('status_in_source'),
               status_latest_literature=c.get('status_latest_literature'), use=c.get('use'))

    # Claim families by name (heuristic).
    fam = defaultdict(list)
    for n in g.nodes.values():
        if n['kind'] == 'example_claim' and n.get('name'):
            fam[n['name']].append(n['id'])
    for n in g.nodes.values():
        if n['kind'] == 'declaration' and n['role'] in ('theorem', 'theory_postulate', 'definition') \
                and n['short'] in fam:
            fam[n['short']].append(n['id'])
    for name, ids in fam.items():
        g.node(f'fam:{name}', kind='claim_family', label=name)
        for i in ids:
            g.edge(i, f'fam:{name}', 'instance_of', 'heuristic',
                   caveat='same name, not necessarily the same statement')

    # Curated layer.
    for c in cur['concepts']:
        cid = f'concept:{c["id"]}'
        g.node(cid, kind='concept', label=c['label'], summary=c['summary'], review_status='unreviewed')
        pats = [re.compile(p) for p in c['name_patterns']]
        for n in list(g.nodes.values()):
            nm = {'declaration': n.get('short'), 'example_claim': n.get('name'),
                  'claim_family': n.get('label')}.get(n['kind'])
            if nm and n.get('role') not in ('embedding', 'primitive', 'constructor') \
                    and any(p.search(nm) for p in pats):
                g.edge(n['id'], cid, 'concept_of', 'heuristic', caveat='name pattern')
    for a in cur['arguments']:
        g.node(f'arg:{a["id"]}', kind='argument', label=a['id'], arg_kind=a['kind'], summary=a['summary'],
               review_status=a['review_status'], interpretation_note=a.get('interpretation_note'))
    for a in cur['arguments']:
        aid = f'arg:{a["id"]}'
        for c in a['concepts']:
            if not g.edge(aid, f'concept:{c}', 'about', 'curated'):
                raise SystemExit(f'curated: {aid}: unknown concept {c}')
        for kind, typ in (('targets', 'targets'), ('formal_support', 'formally_supported_by')):
            for t in a[kind]:
                if not g.edge(aid, t, typ, 'curated'):
                    raise SystemExit(f'curated: {aid}: unknown {kind} node {t}')
        for ct in a['cites']:
            g.edge(aid, passage(ct['source'], ct['file'], ct['line'], ct['end_line']), 'cites', 'curated')
    for r in cur['relations']:
        if r['type'] not in CURATED_TYPES:
            raise SystemExit(f'curated relation: bad type {r["type"]}')
        if not g.edge(r['source'], r['target'], r['type'], 'curated', note=r.get('note')):
            raise SystemExit(f'curated relation: unknown node in {r}')

    cites = [{'source': n['source'], 'file': n['file'], 'line': n['line'], 'end_line': n['end_line']}
             for n in g.nodes.values() if n['kind'] == 'passage']
    if with_text:
        attach_text(g, cur)
    return g, cites, dict(unresolved)


def source_root(cur, src):
    return next((s['local_root'] for s in cur['sources'] if s['id'] == src), None)


def cite_hashes(cites, cur):
    """SHA-256 of each cited line range, where the source is available locally."""
    out = {}
    for c in cites:
        key = f'{c["source"]}:{c["file"]}:{c["line"]}-{c["end_line"]}'
        root = source_root(cur, c['source'])
        f = ROOT / root / c['file'] if root else None
        if f is None:
            out[key] = None
        elif not f.exists():
            out[key] = 'missing-local-copy'
        else:
            lines = f.read_text(encoding='utf-8').splitlines()
            if not 1 <= c['line'] <= c['end_line'] <= len(lines):
                raise SystemExit(f'citation out of range: {key}')
            out[key] = sha('\n'.join(lines[c['line'] - 1:c['end_line']]))
    return dict(sorted(out.items()))


SOURCE_DIR = {'notes-v3': 'upstream/arxiv-2609.26806v3/anc',
              'openquestions-v5': 'upstream/arxiv-2609.36279v5/anc/OpenQuestions/lean',
              'pilot': '.', 'bridge': 'bridge', 'companion': 'companion'}


def attach_text(g, cur):
    by_id = {}
    for p in PACKAGES:
        f = ROOT / 'upstream' / 'index' / f'{p}.json'
        if not f.exists():
            continue
        data = json.loads(f.read_text(encoding='utf-8'))
        for m in data['modules']:
            for d in m['declarations']:
                by_id[f'decl:{p}:{d["name"] if p in OWN else m["module"] + "." + d["name"]}'] = d
        for ex in data.get('anonymous_examples', []):
            by_id[f'ex:{p}:{ex["module"]}:{ex["line"]}'] = ex
    for nid, n in g.nodes.items():
        d = by_id.get(nid)
        pos = (d or {}).get('pos') or {}
        # Source text: every declaration of ours, and upstream definitions, whose printed type
        # alone does not show what they define (local only, like full upstream passages).
        if d and pos.get('line') and (n.get('package') in OWN or n.get('role') == 'definition'):
            f = ROOT / SOURCE_DIR[n['package']] / (n['module'].replace('.', '/') + '.lean')
            lines = f.read_text(encoding='utf-8').splitlines()
            n['source_text'] = '\n'.join(lines[pos['line'] - 1:pos.get('end_line') or pos['line']])
        if d:
            if d.get('type'):
                n['text'] = d['type']
            if d.get('statement'):
                n['text'] = d['statement']
            if d.get('doc'):
                n['doc'] = d['doc']
        if n['kind'] == 'passage':
            root = source_root(cur, n['source'])
            f = ROOT / root / n['file'] if root else None
            if f and f.exists():
                n['text'] = '\n'.join(f.read_text(encoding='utf-8').splitlines()[n['line'] - 1:n['end_line']])


def serialize(g, extra):
    nodes = sorted(g.nodes.values(), key=lambda n: n['id'])
    edges = sorted(g.edges, key=lambda e: (e['s'], e['type'], e['t']))
    counts = defaultdict(int)
    for n in nodes:
        counts[f'node:{n["kind"]}'] += 1
    for e in edges:
        counts[f'edge:{e["basis"]}:{e["type"]}'] += 1
    head = {'schema_version': 1, 'note': 'Generated by kg/build.py; see kg/schema.md.', **extra,
            'counts': dict(sorted(counts.items()))}
    out = ['{', f' "header": {json.dumps(head, ensure_ascii=False, sort_keys=True)},', ' "nodes": [']
    out += [f'  {json.dumps(n, ensure_ascii=False, sort_keys=True)}' + (',' if i < len(nodes) - 1 else '')
            for i, n in enumerate(nodes)]
    out += [' ],', ' "edges": [']
    out += [f'  {json.dumps(e, ensure_ascii=False, sort_keys=True)}' + (',' if i < len(edges) - 1 else '')
            for i, e in enumerate(edges)]
    out += [' ]', '}']
    return '\n'.join(out) + '\n'


def inputs_digest():
    files = [f'index/{p}.json' for p in PACKAGES] + ['registry/tasks.json', 'kg/curated.json']
    return {f: sha((ROOT / f).read_text(encoding='utf-8')) for f in files}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args(argv)
    cur = load('kg/curated.json')
    g, cites, unresolved = build()
    lock_path = ROOT / 'kg' / 'citations.lock.json'
    old = json.loads(lock_path.read_text()) if lock_path.exists() else {}
    hashes = cite_hashes(cites, cur)
    changed = []
    for k, v in list(hashes.items()):
        if v == 'missing-local-copy':
            hashes[k] = old.get(k)
        elif old.get(k) and old[k] != v:
            changed.append(k)
    text = serialize(g, {'inputs_sha256': inputs_digest()})
    lock_text = json.dumps(hashes, indent=1) + '\n'
    if args.check:
        ok = (ROOT / 'kg' / 'graph.json').read_text(encoding='utf-8') == text and \
            lock_path.exists() and lock_path.read_text() == lock_text and not changed
        print('kg/graph.json and citations up to date' if ok else
              f'stale graph or changed citations {changed}: run kg/build.py and review')
        return 0 if ok else 1
    for k in changed:
        print(f'warning: cited text changed since the lock: {k}', file=sys.stderr)
    (ROOT / 'kg' / 'graph.json').write_text(text, encoding='utf-8')
    lock_path.write_text(lock_text)
    if (ROOT / 'upstream' / 'index').is_dir():
        gf, _, _ = build(with_text=True)
        out = ROOT / 'upstream' / 'kg' / 'graph_full.json'
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(serialize(gf, {'inputs_sha256': inputs_digest(), 'local_only': True}), encoding='utf-8')
    counts = defaultdict(int)
    for n in g.nodes.values():
        counts[n['kind']] += 1
    for e in g.edges:
        counts[f'{e["basis"]}:{e["type"]}'] += 1
    print(json.dumps(dict(sorted(counts.items())), indent=1))
    print('unresolved constants (top 10):', sorted(unresolved.items(), key=lambda kv: -kv[1])[:10])
    return 0


if __name__ == '__main__':
    sys.exit(main())
