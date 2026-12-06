"""Check a Lean answer to a frozen target (registry/targets.json).

Usage: python3 scripts/check_solution.py TARGET_ID ANSWER.lean [--json]

The answer is Lean source without imports. It must contain exactly one of
  theorem solution : Targets.<M>.statement := ...     (a proof), or
  theorem disproof : ¬ Targets.<M>.statement := ...   (a refutation),
as the target accepts, and may define helper lemmas and definitions before it.

Rules, after Left to Solve's Lean contract:
- the statement is pinned: the checker restates the frozen statement itself (`_root_`) and
  requires the answer's theorem to have that type;
- forbidden tokens: sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, opaque,
  partial, import, set_option, macro, syntax, elab, notation, infix, any `#` command, any
  double quote, `run_cmd`-style commands, and redefinitions of `Targets`;
- `#print axioms` must show only propext, Classical.choice and Quot.sound;
- banned constants (held-out witnesses, for benchmark reproduction) must not occur in the
  transitive closure of the answer.
The answer runs in a temporary file through `lake env lean` in this package. That is not a
sandbox: run untrusted answers only in an isolated environment.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = [r'\bsorry\b', r'\badmit\b', r'native_decide', r'\baxiom\b', r'\bunsafe\b', r'implemented_by',
             r'\bextern\b', r'\bopaque\b', r'\bpartial\b', r'\bimport\b', r'\bset_option\b', r'\bmacro\b',
             r'\bsyntax\b', r'\belab\b', r'\bnotation\b', r'\binfix[lr]?\b', r'\bprefix\b', r'\bpostfix\b',
             r'#', r'"', r'\brun_(cmd|tac|elab|meta)\b', r'\bnamespace\s+Targets\b', r'\bdeclare_syntax_cat\b',
             r'\bend\s+Solution\b', r'\bdebug\.', r'\bLean\.(Elab|Meta|Environment)\b']


def lake():
    for c in (shutil.which('lake'), os.path.expanduser('~/.elan/bin/lake')):
        if c and os.path.exists(c):
            return c
    sys.exit('lake not found')


def target(tid):
    for t in json.loads((ROOT / 'registry/targets.json').read_text(encoding='utf-8'))['targets']:
        if t['id'] == tid:
            return t
    sys.exit(f'unknown target {tid}')


def lint(src):
    # Comments are stripped before the scan so that prose cannot hide or fake a token.
    code = re.sub(r'/-.*?-/', ' ', src, flags=re.S)
    code = re.sub(r'--[^\n]*', ' ', code)
    return [p for p in FORBIDDEN if re.search(p, code)]


BANNED_CHECK = '''
open Lean Meta in
{hash}eval show MetaM Unit from do
  let env ← getEnv
  let banned : List Name := [{banned}]
  let mut seen : NameSet := {{}}
  let mut todo : Array Name := #[`OMA_pinned]
  let mut bad : Array Name := #[]
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if banned.contains n then bad := bad.push n
    if let some ci := env.find? n then
      let core := match env.getModuleIdxFor? n with
        | some idx => [`Init, `Lean, `Std].contains (env.header.moduleNames[idx.toNat]!).getRoot
        | none => false
      unless core do
        for c in ci.getUsedConstantsAsSet.toList do
          todo := todo.push c
  IO.println (if bad.isEmpty then "BANNED-CHECK-OK" else s!"BANNED: {{bad.toList}}")
'''


def check(tid, src, timeout=600):
    t = target(tid)
    res = {'target': tid, 'ok': False, 'form': None, 'errors': [], 'axioms': None, 'banned_used': None}
    bad = lint(src)
    if bad:
        res['errors'].append(f'forbidden tokens: {bad}')
        return res
    m = re.findall(r'\btheorem\s+(solution|disproof)\b', src)
    if len(m) != 1:
        res['errors'].append('expected exactly one theorem named `solution` or `disproof`')
        return res
    form = m[0]
    res['form'] = form
    if form not in t['accepts']:
        res['errors'].append(f'target accepts {t["accepts"]}, not {form}')
        return res
    stmt = f'_root_.{t["statement"]}'
    pinned = stmt if form == 'solution' else f'¬ {stmt}'
    banned = ', '.join(f'`{b}' for b in t.get('banned_constants', []))
    harness = (f'import PhilosophyPilot\nimport Targets\nimport Lean\n\nnamespace Solution\n\n{src}\n\n'
               f'end Solution\n\ntheorem OMA_pinned : {pinned} := Solution.{form}\n\n'
               f'#print axioms OMA_pinned\n' + BANNED_CHECK.format(hash='#', banned=banned))
    (ROOT / '.lake').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / '.lake') as d:
        f = Path(d) / 'Answer.lean'
        f.write_text(harness, encoding='utf-8')
        try:
            proc = subprocess.run([lake(), 'env', 'lean', str(f)], cwd=ROOT, capture_output=True,
                                  text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            res['errors'].append(f'timeout after {timeout}s')
            return res
    out = proc.stdout + proc.stderr
    errs = [l for l in out.splitlines() if ': error' in l]
    if proc.returncode != 0 or errs:
        res['errors'] += (errs or [out[-2000:]])[:10]
        return res
    am = re.search(r"'OMA_pinned' depends on axioms: \[([^\]]*)\]", out)
    if not am and "'OMA_pinned' does not depend on any axioms" not in out:
        res['errors'].append('could not read #print axioms output')
        return res
    axs = {a.strip() for a in am.group(1).split(',')} if am else set()
    res['axioms'] = sorted(axs)
    if not axs <= STANDARD:
        res['errors'].append(f'nonstandard axioms: {sorted(axs - STANDARD)}')
    bm = re.search(r'BANNED: (.*)', out)
    res['banned_used'] = bm.group(1) if bm else []
    if bm:
        res['errors'].append(f'uses held-out constants: {bm.group(1)}')
    elif 'BANNED-CHECK-OK' not in out:
        res['errors'].append('banned-constant check did not run')
    res['ok'] = not res['errors']
    return res


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('target')
    ap.add_argument('answer')
    ap.add_argument('--json', action='store_true')
    a = ap.parse_args(argv)
    res = check(a.target, Path(a.answer).read_text(encoding='utf-8'))
    print(json.dumps(res, indent=1, ensure_ascii=False) if a.json else
          ('OK' if res['ok'] else 'REJECTED') + f" {a.target} ({res['form']}): " +
          ('; '.join(res['errors']) or f"axioms {res['axioms']}"))
    return 0 if res['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())
