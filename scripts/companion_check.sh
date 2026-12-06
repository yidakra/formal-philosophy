#!/usr/bin/env bash
# Build companion/ against the local companion package (arXiv:2609.36279v5) and, for each
# module, print the axioms of its theorems and run the package's own hybrid-witness detector
# (anc/OpenQuestions/audit/HybridAudit.lean, read from the local copy, not redistributed).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
AUDIT="$ROOT/upstream/arxiv-2609.36279v5/anc/OpenQuestions/audit/HybridAudit.lean"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT/companion"
lake build 2>&1 | tail -1
for f in Companion/*.lean; do
  m="$(basename "$f" .lean)"
  python3 -I - "$m" "$AUDIT" "$TMP/probe_$m.lean" <<'PY'
import sys, re
m, src, out = sys.argv[1:]
s = open(src, encoding='utf-8').read()
body = s[s.index('open Lean Meta Elab Command'):]
mod = open(f'Companion/{m}.lean', encoding='utf-8').read()
names = re.findall(r'^theorem (\S+)', mod, flags=re.M)
ax = ''.join(f'#print axioms Companion.{m}.{n}\n' for n in names)
open(out, 'w', encoding='utf-8').write(
    f'import Companion.{m}\nimport Lean\n{body}\n{ax}#hybrid_audit Companion.{m}\n#hybrid_all Companion.{m}\n')
PY
  echo "== $m"
  lake env lean "$TMP/probe_$m.lean" 2>&1 | perl -0pe 's/,\n\s*/, /g' | grep -E "depends on axioms|does not depend|^== |NOMINAL|HYBRID|sorryAx" | sed 's/^.*: info: //' || true
done
