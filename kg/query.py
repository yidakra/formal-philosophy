"""Query the knowledge graph: CLI and Python API for agents.

Usage:
  python3 kg/query.py search QUERY [--kind KIND] [--limit N]
  python3 kg/query.py node ID
  python3 kg/query.py neighbors ID [--type T] [--basis B] [--dir out|in|both]
  python3 kg/query.py claim-status NAME
  python3 kg/query.py compare MODULE_A MODULE_B
  python3 kg/query.py assumptions DECL
  python3 kg/query.py countermodels NAME
  python3 kg/query.py objections TARGET
  python3 kg/query.py context QUERY [--budget CHARS] [--holdout PATTERN ...]

Reads upstream/kg/graph_full.json when present (statement text, local only), else
kg/graph.json. Every answer keeps each relation's `basis` (machine, textual, registry,
heuristic, curated) so a caller can tell checked facts from interpretation.
"""
import argparse
import itertools
import json
import math
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FULL = ROOT / 'upstream' / 'kg' / 'graph_full.json'
PUBLIC = ROOT / 'kg' / 'graph.json'
TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9_']*|\d+")
TEXT_FIELDS = ('id', 'name', 'label', 'summary', 'claim', 'context', 'doc', 'text', 'module',
               'annotation', 'reviewer_notes', 'interpretation_note', 'title')
BASIS_RANK = {'curated': 0, 'registry': 1, 'machine': 2, 'textual': 3, 'heuristic': 4}


def tokens(s):
    out = []
    for t in TOKEN.findall(s or ''):
        out.append(t.lower())
        parts = re.findall(r'[A-Z]?[a-z]+|[A-Z]+(?![a-z])|\d+', t)
        if len(parts) > 1:
            out += [p.lower() for p in parts]
    return out


class KG:
    def __init__(self, path=None, paragraphs=False):
        """paragraphs: also load every paragraph of the two papers as a passage node (local only,
        needs the upstream copy), with heuristic `mentions` edges to the claim families and concepts
        it names. Without it, the graph holds paper text only for the passages curated arguments cite."""
        path = Path(path) if path else (FULL if FULL.exists() else PUBLIC)
        data = json.loads(path.read_text(encoding='utf-8'))
        self.path = path
        self.has_text = 'local_only' in data['header']
        self.nodes = {n['id']: n for n in data['nodes']}
        self.edges = data['edges']
        if paragraphs:
            self._add_paragraphs()
        self.out, self.inc = defaultdict(list), defaultdict(list)
        for e in self.edges:
            self.out[e['s']].append(e)
            self.inc[e['t']].append(e)
        self._index()

    def _add_paragraphs(self):
        from textsearch import corpus  # same segmentation as the text baseline
        cur = json.loads((ROOT / 'kg' / 'curated.json').read_text(encoding='utf-8'))
        pats = [(f'concept:{c["id"]}', [re.compile(p) for p in c.get('name_patterns', [])]) for c in cur['concepts']]
        srcs = {'arxiv-2609.26806v3', 'arxiv-2609.36279v5'}
        self.edges = list(self.edges)
        for c in corpus():
            m = re.match(r'^upstream/(arxiv-[\d.]+v\d+)/main\.tex$', c['file'])
            if not m or m.group(1) not in srcs:
                continue
            nid = f'psg:{m.group(1)}:main.tex:{c["line"]}-{c["end_line"]}'
            if nid in self.nodes:
                continue
            self.nodes[nid] = {'id': nid, 'kind': 'passage', 'segment': 'paragraph', 'source': m.group(1),
                               'file': 'main.tex', 'line': c['line'], 'end_line': c['end_line'], 'text': c['text']}
            self.edges.append({'s': nid, 't': f'src:{m.group(1)}', 'type': 'part_of', 'basis': 'textual',
                               'verified': False})
            names = set(re.findall(r'\\tc\{([^{}]+)\}', c['text']))
            names = {n.replace('\\_', '_') for n in names}
            targets = {f'fam:{n}' for n in names if f'fam:{n}' in self.nodes}
            targets |= {cid for cid, ps in pats if any(p.search(n) for p in ps for n in names)}
            for t in sorted(targets):
                self.edges.append({'s': nid, 't': t, 'type': 'mentions', 'basis': 'heuristic', 'verified': False,
                                   'review_status': 'unreviewed'})

    # ---- search ---------------------------------------------------------------------------
    def _index(self):
        self.doc_tokens, df = {}, defaultdict(int)
        for nid, n in self.nodes.items():
            toks = []
            for f in TEXT_FIELDS:
                v = n.get(f)
                if isinstance(v, str):
                    toks += tokens(v) * (3 if f in ('name', 'label', 'id') else 1)
            self.doc_tokens[nid] = toks
            for t in set(toks):
                df[t] += 1
        self.idf = {t: math.log(1 + len(self.nodes) / c) for t, c in df.items()}

    def search(self, query, kind=None, limit=20, holdout=None):
        q = set(tokens(query))
        scored = []
        for nid, toks in self.doc_tokens.items():
            n = self.nodes[nid]
            if kind and n['kind'] != kind:
                continue
            if holdout and holdout.hides(nid):
                continue
            if n.get('role') in ('embedding', 'primitive', 'constructor'):
                continue
            hit = q.intersection(toks)
            if not hit:
                continue
            s = sum(self.idf.get(t, 0) for t in hit) / (1 + 0.02 * len(toks))
            # Exact name matches rank first.
            for f in ('short', 'name', 'label'):
                if isinstance(n.get(f), str) and n[f].lower() in q:
                    s += 5
            scored.append((s, nid))
        scored.sort(key=lambda x: (-x[0], x[1]))
        return [self.brief(nid) | {'score': round(s, 3)} for s, nid in scored[:limit]]

    # ---- basic access ---------------------------------------------------------------------
    def brief(self, nid):
        n = self.nodes[nid]
        keep = ('id', 'kind', 'role', 'name', 'label', 'module', 'line', 'status', 'status_in_source',
                'local_status', 'logic', 'quantification_heuristic', 'review_status', 'decl_kind')
        return {k: n[k] for k in keep if k in n}

    def node(self, nid):
        n = dict(self.nodes[nid])
        n['out'] = sorted({(e['type'], e['basis']) for e in self.out[nid]})
        n['in'] = sorted({(e['type'], e['basis']) for e in self.inc[nid]})
        return n

    def neighbors(self, nid, type=None, basis=None, direction='both', holdout=None):
        res = []
        if direction in ('out', 'both'):
            res += [dict(e, other=e['t'], dir='out') for e in self.out[nid]]
        if direction in ('in', 'both'):
            res += [dict(e, other=e['s'], dir='in') for e in self.inc[nid]]
        res = [e for e in res if (not type or e['type'] == type) and (not basis or e['basis'] == basis)
               and not (holdout and holdout.hides(e['other']))]
        return sorted(res, key=lambda e: (BASIS_RANK.get(e['basis'], 9), e['type'], e['other']))

    def resolve(self, ref):
        """A node id, a full or short declaration name, a module or a claim name."""
        if ref in self.nodes:
            return [ref]
        for pre in ('decl:pilot:', 'mod:'):
            hits = [i for i in self.nodes if i.startswith(pre) and (i.endswith(':' + ref) or i.endswith('.' + ref))]
            if hits and pre == 'decl:pilot:':
                return hits
            if hits:
                return hits
        hits = [i for i, n in self.nodes.items() if n['kind'] == 'declaration' and
                (n.get('name') == ref or n.get('name', '').endswith('.' + ref))]
        return hits or [i for i, n in self.nodes.items() if n.get('label') == ref]

    # ---- research queries -----------------------------------------------------------------
    def claim_status(self, name, holdout=None):
        """Every example claim and named result with this name, with source and local status."""
        fam = f'fam:{name}'
        ids = [e['s'] for e in self.inc.get(fam, [])]
        ids += [i for i, n in self.nodes.items() if n['kind'] == 'declaration' and n.get('short') == name]
        out = []
        for i in sorted(set(ids)):
            if holdout and holdout.hides(i):
                continue
            n = self.nodes[i]
            mod = self.nodes.get(f'mod:{n.get("package")}:{n.get("module")}', {})
            row = self.brief(i) | {'logic': mod.get('logic'), 'quantification': mod.get('quantification_heuristic'),
                                   'variant': mod.get('variant_heuristic')}
            if n['kind'] == 'declaration' and n.get('decl_kind') == 'theorem':
                row['status_in_source'] = 'proved' if not n.get('uses_sorry') else 'sorry'
            row['tasks'] = [{'task': e['s'], 'relation': e['type'], 'status': e.get('status')}
                            for e in self.inc[i] if e['basis'] == 'registry' and not (holdout and holdout.hides(e['s']))]
            out.append(row)
        return out

    def compare_theories(self, a, b):
        """Declarations by short name in two modules: same or different statement/definition."""
        ma, mb = self._module(a), self._module(b)

        def decls(m):
            return {self.nodes[e['s']]['short']: self.nodes[e['s']] for e in self.inc[m]
                    if e['type'] == 'in_module' and self.nodes[e['s']]['kind'] == 'declaration'
                    and self.nodes[e['s']].get('role') not in ('embedding', 'primitive', 'constructor')}
        da, db = decls(ma), decls(mb)
        same, differ = [], []
        for k in sorted(set(da) & set(db)):
            x, y = da[k], db[k]
            st = x.get('statement_sha256') == y.get('statement_sha256')
            vh = x.get('value_hash') == y.get('value_hash')
            (same if st and vh else differ).append(
                {'name': k, 'role': x.get('role'), 'same_statement': st,
                 'same_definition_body': vh if x.get('decl_kind') == 'def' else None})
        na, nb = self.nodes[ma], self.nodes[mb]
        attrs = ('logic', 'quantification_heuristic', 'variant_heuristic')
        return {'a': ma, 'b': mb, 'a_attrs': {k: na.get(k) for k in attrs},
                'b_attrs': {k: nb.get(k) for k in attrs},
                'differ': differ, 'same_count': len(same),
                'only_in_a': sorted(set(da) - set(db)), 'only_in_b': sorted(set(db) - set(da)),
                'basis': 'textual (printed statement hash) and machine (definition body hash)',
                'caveat': 'a different hash can come from a different name in the printed term'}

    def _module(self, ref):
        if ref in self.nodes:
            return ref
        hits = [i for i in self.nodes if i.startswith('mod:') and (i.endswith(':' + ref) or i.endswith('.' + ref))]
        if len(hits) != 1:
            raise KeyError(f'module {ref!r}: {hits or "not found"}')
        return hits[0]

    def assumptions(self, ref, holdout=None):
        """Assumptions a result depends on, machine-derived, plus registry dependency readings."""
        out = []
        for nid in self.resolve(ref):
            n = self.nodes[nid]
            if n['kind'] != 'declaration':
                continue
            row = {'decl': nid, 'module': n.get('module'),
                   'postulates_used (collectAxioms)': sorted(
                       self.nodes[e['t']]['short'] for e in self.out[nid] if e['type'] == 'depends_on_assumption'),
                   'hypothesis_fields_used': sorted(
                       self.nodes[e['t']]['name'] for e in self.out[nid] if e['type'] == 'uses_hypothesis'),
                   'statement_mentions': sorted(
                       self.nodes[e['t']]['name'] for e in self.out[nid] if e['type'] == 'statement_uses'),
                   'kernel_axioms': n.get('axioms'),
                   'reading': 'sufficient: what this proof uses; not shown necessary'}
            row['registry'] = [{'task': e['s'], 'dependency_reading': self.nodes[e['s']].get('dependency_reading'),
                                'status': self.nodes[e['s']].get('status')}
                               for e in self.inc[nid] if e['type'] == 'realized_by' and e['s'].startswith('task:')
                               and not (holdout and holdout.hides(e['s']))]
            out.append(row)
        return out

    def countermodels(self, name, holdout=None):
        rows = [r for r in self.claim_status(name, holdout) if r.get('status_in_source') == 'refuted_in_source'
                or any(t['relation'] == 'reproduces' for t in r.get('tasks', []))]
        checked = []
        for i, n in self.nodes.items():
            if n['kind'] == 'task' and n.get('task_kind') == 'countermodel' and name in n.get('label', '') \
                    and not (holdout and holdout.hides(i)):
                checked.append({'task': i, 'status': n['status'], 'declaration': n.get('declaration'),
                                'claim': n.get('claim')})
        name_l = name.lower()
        for i, n in self.nodes.items():
            if n['kind'] == 'task' and n.get('task_kind') == 'countermodel' and name_l in n['label'].replace('-', '') \
                    and i not in {c['task'] for c in checked} and not (holdout and holdout.hides(i)):
                checked.append({'task': i, 'status': n['status'], 'declaration': n.get('declaration'),
                                'claim': n.get('claim')})
        return {'refuted_statements': rows, 'checked_countermodels': checked}

    def objections(self, target, holdout=None):
        """Curated objections against a node, its module/theory, or its concepts, with replies."""
        ids = set(self.resolve(target)) or {target}
        for i in list(ids):
            n = self.nodes.get(i, {})
            if n.get('module'):
                ids.add(f'mod:{n["package"]}:{n["module"]}')
            ids |= {e['t'] for e in self.out[i] if e['type'] in ('concept_of', 'formalizes', 'realized_in')}
            ids |= {e['s'] for e in self.inc[i] if e['type'] in ('formalizes', 'realized_in')}
        out = []
        for i in sorted(ids):
            for e in self.inc[i]:
                if e['type'] in ('challenges', 'parody_of') and not (holdout and holdout.hides(e['s'])):
                    a = self.nodes[e['s']]
                    out.append({'objection': e['s'], 'relation': e['type'], 'against': i,
                                'summary': a.get('summary'), 'review_status': e['review_status'],
                                'cites': [c['t'] for c in self.out[e['s']] if c['type'] == 'cites'],
                                'replies': [r['s'] for r in self.inc[e['s']] if r['type'] in ('responds_to', 'revises')]})
        return out

    # ---- agent context --------------------------------------------------------------------
    def render(self, nid, with_text=True, holdout=None):
        n = self.nodes[nid]
        k = n['kind']
        if k == 'declaration':
            head = f"[{nid}] {n.get('decl_kind')} ({n.get('role')}), {n.get('module')}:{n.get('line')}"
            bits = []
            deps = sorted(self.nodes[e['t']]['short'] for e in self.out[nid] if e['type'] == 'depends_on_assumption')
            hyp = sorted(self.nodes[e['t']]['short'] for e in self.out[nid] if e['type'] == 'uses_hypothesis')
            if deps:
                bits.append('postulates used (machine): ' + ', '.join(deps))
            if hyp:
                bits.append('hypotheses used (machine): ' + ', '.join(hyp))
            if n.get('doc'):
                bits.append('doc: ' + n['doc'].strip())
            if with_text and n.get('source_text'):
                bits.append('source:\n' + n['source_text'][:900])
            elif with_text and n.get('text'):
                bits.append('statement: ' + n['text'][:600])
            return head + ('\n  ' + '\n  '.join(bits) if bits else '')
        if k == 'example_claim':
            mod = self.nodes.get(f'mod:{n["package"]}:{n["module"]}', {})
            s = (f"[{nid}] example {n.get('name')} in {n['module']} (logic {mod.get('logic')}): "
                 f"{n.get('status_in_source')}; {n.get('annotation') or ''}"
                 f"{'; here: ' + n['local_status'] if self._local_status_visible(nid, holdout) else ''}")
            if with_text and n.get('text'):
                s += '\n  statement: ' + n['text'][:500]
            return s
        if k == 'argument':
            cites = [e['t'] for e in self.out[nid] if e['type'] == 'cites']
            rels = [f"{e['type']} {e['t']}" for e in self.out[nid] if e['basis'] == 'curated'
                    and e['type'] in ('challenges', 'revises', 'responds_to', 'parody_of', 'supports')]
            return (f"[{nid}] {n.get('arg_kind')} (curated, {n.get('review_status')}): {n.get('summary')}"
                    + (f"\n  relations: {'; '.join(rels)}" if rels else '')
                    + (f"\n  cites: {', '.join(cites)}" if cites else ''))
        if k == 'passage':
            s = f"[{nid}] {n['source']} {n['file']} lines {n['line']}-{n['end_line']}"
            if with_text and n.get('text'):
                s += '\n  ' + n['text'].replace('\n', '\n  ')[:900]
            return s
        if k == 'task':
            return (f"[{nid}] {n.get('task_kind')} ({n.get('status')}): {n.get('claim')} "
                    f"Lean: {n.get('declaration')}. Reading: {n.get('dependency_reading')}. "
                    f"Notes: {n.get('reviewer_notes') or ''}")
        if k == 'module':
            return (f"[{nid}] module, logic {n.get('logic')}, quantification {n.get('quantification_heuristic')}"
                    f" (heuristic), variant {n.get('variant_heuristic')}")
        if k in ('concept', 'theory'):
            return f"[{nid}] {k}: {n.get('summary')}"
        return f"[{nid}] {k} {n.get('label') or n.get('name') or ''}"

    def _local_status_visible(self, nid, holdout):
        """A derived status shows only if a task that grounds it is visible."""
        return bool(self.nodes[nid].get('local_status')) and any(
            e['basis'] == 'registry' and not (holdout and holdout.hides(e['s'])) for e in self.inc[nid])

    def context(self, query, budget=8000, holdout=None, seeds=12, strategy='dfs'):
        """Graph-assisted retrieval: search seeds, then expand along typed edges.

        strategy 'dfs' (benchmark run1): expand each seed to depth 3 before the next seed.
        strategy 'bfs' (run2, revised after run1): first a structural comparison of any modules
        the query names, then the seeds, then their neighbours level by level, so the budget is
        spread over all seeds; passages cited by an argument come right after it.
        """
        hits = [h['id'] for h in self.search(query, limit=seeds, holdout=holdout)]
        if strategy == 'bfs':
            return self._context_bfs(query, hits, budget, holdout)
        order, seen = [], set()

        def add(i):
            if i not in seen and i in self.nodes and not (holdout and holdout.hides(i)):
                seen.add(i)
                order.append(i)
                return True
            return False

        def expand(i, depth):
            """Add a node, then the neighbours that explain it, depth-first."""
            if not add(i) or depth == 0:
                return
            n = self.nodes[i]
            for e in self.neighbors(i, holdout=holdout):
                t, o = e['type'], self.nodes[e['other']]
                if n['kind'] == 'argument' and t in ('cites', 'responds_to', 'challenges', 'revises',
                                                     'parody_of', 'supports'):
                    expand(e['other'], depth - 1)
                elif n['kind'] == 'concept' and t == 'about':
                    expand(e['other'], depth - 1)
                elif n['kind'] == 'task' and t in ('realized_by', 'reproduces'):
                    expand(e['other'], depth - 1)
                elif n['kind'] == 'declaration' and n.get('package') == 'pilot' and t == 'proof_uses' \
                        and e['dir'] == 'out' and o.get('package') == 'pilot' and o.get('role') != 'premise_field':
                    expand(e['other'], depth - 1)
                elif n['kind'] in ('module', 'theory', 'claim_family', 'declaration', 'example_claim') and (
                        t in ('challenges', 'parody_of', 'reproduces', 'realized_by', 'addresses', 'formalizes',
                              'fidelity_checked', 'instance_of', 'realized_in')
                        or o['kind'] in ('argument', 'task')):
                    expand(e['other'], depth - 1)
        for h in hits:
            expand(h, 3)
        parts, used = [], 0
        for i in order:
            block = self.render(i, holdout=holdout)
            if used + len(block) + 1 > budget:
                continue
            parts.append(block)
            used += len(block) + 1
        return '\n'.join(parts)


    def _explains(self, n, e):
        """Whether the edge e of node n leads to a node that explains n (the 'dfs' rule)."""
        t, o = e['type'], self.nodes[e['other']]
        if n['kind'] == 'argument':
            return t in ('cites', 'responds_to', 'challenges', 'revises', 'parody_of', 'supports')
        if n['kind'] == 'concept':
            return t == 'about'
        if n['kind'] == 'passage':  # paper paragraphs (paragraphs=True): what they mention
            return t == 'mentions' and e['dir'] == 'out'
        if n['kind'] == 'task':
            return t in ('realized_by', 'reproduces')
        if n['kind'] == 'declaration' and n.get('package') == 'pilot' and t == 'proof_uses' and e['dir'] == 'out' \
                and o.get('package') == 'pilot' and o.get('role') != 'premise_field':
            return True
        return n['kind'] in ('module', 'theory', 'claim_family', 'declaration', 'example_claim') and (
            t in ('challenges', 'parody_of', 'reproduces', 'realized_by', 'addresses', 'formalizes',
                  'fidelity_checked', 'instance_of', 'realized_in') or o['kind'] in ('argument', 'task'))

    def _module_comparisons(self, query, holdout):
        mods = []
        for m in re.findall(r'\b((?:Notes|OpenQuestions|PhilosophyPilot)\.[A-Za-z0-9_]+)\b', query):
            try:
                mid = self._module(m)
            except (KeyError, ValueError):
                continue
            if mid not in mods and not (holdout and holdout.hides(mid)):
                mods.append(mid)
        blocks, shown = [], []
        for x, y in itertools.combinations(mods, 2):
            c = self.compare_theories(x, y)
            lines = [f"[cmp:{x}|{y}] structural comparison ({c['basis']}; {c['caveat']}): "
                     f"{c['same_count']} shared declarations identical; logic {c['a_attrs']['logic']} vs "
                     f"{c['b_attrs']['logic']}"]
            for d in c['differ']:
                lines.append(f"  differs: {d['name']} ({d['role']}): same statement {d['same_statement']}, "
                             f"same definition body {d['same_definition_body']}")
                shown += [f"decl:{x.split(':')[1]}:{x.split(':', 2)[2]}.{d['name']}",
                          f"decl:{y.split(':')[1]}:{y.split(':', 2)[2]}.{d['name']}"]
            if c['only_in_a'] or c['only_in_b']:
                lines.append(f"  only in first: {', '.join(c['only_in_a'][:15]) or '-'}; "
                             f"only in second: {', '.join(c['only_in_b'][:15]) or '-'}")
            blocks.append('\n'.join(lines))
        return blocks, [i for i in shown if i in self.nodes and not (holdout and holdout.hides(i))]

    def _context_bfs(self, query, hits, budget, holdout):
        parts, used, seen = [], 0, set()

        def put(block):
            nonlocal used
            if used + len(block) + 1 > budget:
                return False
            parts.append(block)
            used += len(block) + 1
            return True

        def emit(i):
            if i in seen or i not in self.nodes or (holdout and holdout.hides(i)):
                return False
            seen.add(i)
            if not put(self.render(i, holdout=holdout)):
                return False
            n = self.nodes[i]
            if n['kind'] == 'argument':  # its passages next, while budget lasts
                for e in self.out[i]:
                    if e['type'] == 'cites':
                        emit(e['t'])
            return True

        cmp_blocks, cmp_decls = self._module_comparisons(query, holdout)
        for b in cmp_blocks:
            put(b)
        for i in cmp_decls:
            emit(i)
        level = list(hits)
        for _ in range(4):
            nxt = []
            for i in level:
                emit(i)
            for i in level:
                if i not in self.nodes:
                    continue
                for e in self.neighbors(i, holdout=holdout):
                    if self._explains(self.nodes[i], e) and e['other'] not in seen:
                        nxt.append(e['other'])
            level = list(dict.fromkeys(nxt))
            if not level:
                break
        return '\n'.join(parts)


class Holdout:
    """Node ids or regexes over node ids, and the nodes derived from them, hidden from retrieval."""

    def __init__(self, patterns=()):
        self.res = [re.compile(p) for p in patterns]

    def hides(self, nid):
        return any(r.search(nid) for r in self.res)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('cmd')
    ap.add_argument('args', nargs='*')
    ap.add_argument('--kind')
    ap.add_argument('--type')
    ap.add_argument('--basis')
    ap.add_argument('--dir', default='both')
    ap.add_argument('--limit', type=int, default=20)
    ap.add_argument('--budget', type=int, default=8000)
    ap.add_argument('--strategy', default='bfs', choices=['bfs', 'dfs'])
    ap.add_argument('--holdout', nargs='*', default=[])
    ap.add_argument('--graph')
    a = ap.parse_args(argv)
    kg = KG(a.graph)
    h = Holdout(a.holdout)
    arg = ' '.join(a.args)
    if a.cmd == 'search':
        res = kg.search(arg, kind=a.kind, limit=a.limit, holdout=h)
    elif a.cmd == 'node':
        res = kg.node(arg)
    elif a.cmd == 'neighbors':
        res = kg.neighbors(arg, a.type, a.basis, a.dir, h)
    elif a.cmd == 'claim-status':
        res = kg.claim_status(arg, h)
    elif a.cmd == 'compare':
        res = kg.compare_theories(*a.args)
    elif a.cmd == 'assumptions':
        res = kg.assumptions(arg, h)
    elif a.cmd == 'countermodels':
        res = kg.countermodels(arg, h)
    elif a.cmd == 'objections':
        res = kg.objections(arg, h)
    elif a.cmd == 'context':
        print(kg.context(arg, a.budget, h, strategy=a.strategy))
        return 0
    else:
        ap.error(f'unknown command {a.cmd}')
    print(json.dumps(res, indent=1, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    sys.exit(main())
