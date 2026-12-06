"""Flag Lean constructs that run code at build time, bypass the kernel, or add postulates.

Usage: python3 scripts/lint_lean.py DIR [DIR ...] [--json]

This is a coarse textual screen run before building third-party or solver-supplied Lean
code; it is not a soundness checker. Comments and string literals are removed first so
that prose mentioning `sorry` or `axiom` is not counted. Exit status is 0 even when
constructs are found: the caller decides which categories are admissible.
"""
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

CATEGORIES = {
    # code executed during elaboration / build
    'exec': [r'#eval\b', r'\brun_cmd\b', r'\brun_elab\b', r'\brun_meta\b', r'\binitialize\b',
             r'\bbuiltin_initialize\b', r'\bIO\.', r'\bSystem\.', r'\bimplemented_by\b',
             r'@\[\s*extern\b', r'\bunsafe\b'],
    # user-defined syntax and elaborators (can hide what a statement means)
    'syntax': [r'^\s*(?:scoped\s+|local\s+)?elab\b', r'^\s*(?:scoped\s+|local\s+)?macro\b',
               r'^\s*(?:scoped\s+|local\s+)?syntax\b', r'\bmacro_rules\b', r'\belab_rules\b',
               r'^\s*(?:scoped\s+|local\s+)?notation\b', r'^\s*(?:scoped\s+|local\s+)?infix[lr]?\b',
               r'^\s*(?:scoped\s+|local\s+)?prefix\b', r'^\s*(?:scoped\s+|local\s+)?postfix\b'],
    # proof holes and kernel bypasses
    'unsound': [r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b', r'\bofReduceBool\b',
                r'\bLean\.trustCompiler\b', r'\bdebug\.skipKernelTC\b'],
    # postulates
    'axiom': [r'^\s*(?:private\s+|protected\s+)?axiom\b'],
    'options': [r'^\s*set_option\b'],
}


def strip_comments_and_strings(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
        elif src.startswith('/-', i):
            depth += 1
            i += 2
        elif depth > 0 and src.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth > 0:
            out.append('\n' if src[i] == '\n' else ' ')
            i += 1
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append('""')
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    return ''.join(out)


def lint_file(path):
    text = strip_comments_and_strings(path.read_text(encoding='utf-8'))
    hits = defaultdict(list)
    for cat, pats in CATEGORIES.items():
        for pat in pats:
            for m in re.finditer(pat, text, re.M):
                line = text.count('\n', 0, m.start()) + 1
                hits[cat].append({'line': line, 'match': m.group(0).strip()})
    imports = re.findall(r'^\s*import\s+(\S+)', text, re.M)
    return {'imports': imports, 'hits': dict(hits)}


def lint(dirs):
    report = {}
    for d in dirs:
        for p in sorted(Path(d).rglob('*.lean')):
            if '.lake' in p.parts:
                continue
            report[str(p)] = lint_file(p)
    return report


def summarize(report):
    totals, imports = Counter(), Counter()
    for r in report.values():
        for cat, hs in r['hits'].items():
            totals[cat] += len(hs)
        imports.update(i.split('.')[0] for i in r['imports'])
    return {'files': len(report), 'hits_by_category': dict(totals), 'import_roots': dict(imports)}


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    if not args:
        sys.exit(__doc__)
    rep = lint(args)
    if '--json' in sys.argv:
        print(json.dumps({'summary': summarize(rep), 'files': rep}, indent=1))
    else:
        print(json.dumps(summarize(rep), indent=1))
        for f, r in rep.items():
            for cat in ('exec', 'unsound'):
                for h in r['hits'].get(cat, []):
                    print(f'{cat}: {f}:{h["line"]}: {h["match"]}')
