#!/bin/sh
# Re-run the Stage 1 baseline, the Stage 2 results and the Stage 3 graph from a clean checkout.
# Needs elan (Lean 4.33.1 is installed from lean-toolchain) and Python 3.9+; network for the
# first fetch. Upstream sources go to upstream/ (gitignored); nothing upstream is committed.
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

echo "== fetch and verify upstream archives"
python3 scripts/fetch_upstream.py

echo "== lint upstream Lean sources (informational)"
python3 scripts/lint_lean.py upstream/arxiv-2609.26806v3/anc upstream/arxiv-2609.36279v5/anc >/dev/null

NOTES=upstream/arxiv-2609.26806v3/anc
echo "== upstream Notes package, as shipped"
(cd "$NOTES" && lake build 2>&1 | tail -1)
(cd "$NOTES" && for f in palomar/*.lean; do lake env lean "$f"; done)
(cd "$NOTES" && for f in tools/lean-check/*.lean; do out=$(lake env lean "$f" 2>&1); [ -z "$out" ] || { echo "lean-check differs: $f"; exit 1; }; done)
echo "lean-check: all silent"
(cd "$NOTES" && AFP_NOTES_DIR="$PWD/../../afp-2026-02-06/Notes_On_Goedels_Ontological_Argument" \
  python3 -I tools/compare_statements.py | sed -n '/proposition-by-proposition/,$p')

echo "== companion OpenQuestions package, as shipped"
(cd upstream/arxiv-2609.36279v5/anc/OpenQuestions/lean && lake build 2>&1 | tail -1)

echo "== declaration index and axioms-report comparison"
python3 scripts/index_upstream.py --no-build | grep -E '^==|comparison'

echo "== pilot package and registry"
lake build 2>&1 | tail -1
lake env lean Audit.lean
python3 scripts/check_registry.py --lean
python3 -m unittest discover -s tests

echo "== source-fidelity bridge"
(cd bridge && lake build 2>&1 | tail -1)

echo "== companion checks (axioms and v5 hybrid-witness detector)"
bash scripts/companion_check.sh

echo "== knowledge graph and briefs (Stage 3)"
python3 kg/build.py --check
python3 kg/brief.py --check
