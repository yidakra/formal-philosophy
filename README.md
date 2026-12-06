# Formal Philosophy Pilot

An experimental research infrastructure for source-grounded philosophical formalization, argument analysis and collaborative human-AI research. The initial pilot focuses on computational metaphysics and explores philosophy as a proposed additional discipline within Left to Solve. The project is currently independent, and the integration is a proposal.

- [Project proposal](PROPOSAL.md)
- [Long-term research roadmap](docs/long-term-roadmap.md)

The pilot includes reproductions of established results and preliminary machine-checked investigations whose novelty and philosophical significance remain unreviewed.

## Run locally

Requires elan and Python 3.9+ (standard library only). The toolchain is pinned to Lean 4.33.1, the version both upstream packages use.

```sh
lake build
lake env lean Audit.lean                  # axiom dependencies of the accepted results
python3 scripts/check_registry.py --lean  # registry structure + #print axioms per result
python3 -m unittest discover -s tests
```

Full baseline (fetch and verify upstream, build it as shipped, index it, check source fidelity):

```sh
./scripts/reproduce.sh
```

Results and versions are recorded in [reports/stage1-baseline.md](reports/stage1-baseline.md).

## Layout

- `PhilosophyPilot/HOML.lean`: parameterized embedding of higher-order modal logic. Frame, domains and frame conditions are hypotheses, never postulates.
- `PhilosophyPilot/Scott.lean`: Scott's variant. `T3` is proved on symmetric frames and refuted over S4 and K by a checked two-world witness.
- `PhilosophyPilot/ScottPoss.lean`: the possibilist version of Scott's variant, a separate theory version.
- `PhilosophyPilot/BaseTests.lean`: countermodels for the base-logic tests (Barcan formulas, existential import, B and 5 in S4, ...).
- `PhilosophyPilot/ScottAQ.lean`, `GoedelV2.lean`, `Evil.lean`: the mixed-quantifier Scott version, Gödel variant 2 (actualist, mixed, possibilist) and the Evil variant, each with a checked S5 countermodel to `UniqueEss2`.
- `PhilosophyPilot/GoedelV3Plain.lean`: variant 3′ under `Ax1GenBoxTwo`, a hypothesis bundle over arbitrary frames. It derives `G_ex` and modal collapse in K; the proof passes the companion paper's hybrid audit, but its hybrid-free status requires independent review. arXiv:2609.36279v5 states that `G_ex` there is open hybrid-free, and derives the collapse only with a nominal. The proof also shows that every model has a single world (`one_world`). It is a candidate nominal-free route to a known collapse, with limited philosophical significance. Independent review remains outstanding.
- `PhilosophyPilot/GoedelV3PlainNecessity.lean`: which hypotheses of `GoedelV3Plain.g_ex` are needed. `Ax2b` is not; the other four are, relative to the rest, by checked countermodels. Not reviewed.
- `companion/`: checks against the companion paper's Lean package (arXiv:2609.36279v5). It has proofs of its six `openproblem` examples, the upstream-setting copy of the `Ax1GenBoxTwo` result, and a fidelity bridge for `GoedelV3Plain`. Run `scripts/companion_check.sh`; it needs the local upstream copy.
- `bridge/`: a separate lake package that checks our statements are definitionally the upstream ones. Needs `upstream/`.
- `provenance/upstream.lock.json`: pinned upstream archives (URL, version, sha256, license status).
- `scripts/fetch_upstream.py`: downloads and verifies the archives into `upstream/` (gitignored, never committed).
- `scripts/lint_lean.py`: flags build-time code execution, `sorry`/kernel bypasses, postulates and custom syntax.
- `tools/DeclIndex.lean`, `scripts/index_upstream.py`: declaration index with `collectAxioms` closures. `index/*.json` holds the redistributable view: names, axiom sets, hashes, no upstream text.
- `registry/tasks.json`: results (schema v2) and unfrozen candidate targets.
- `kg/`: the knowledge graph (Stage 3). `kg/build.py` builds `kg/graph.json` from the index, the registry and the curated arguments in `kg/curated.json`. Every edge records its basis: machine-checked, textual, registry, heuristic or curated and unreviewed ([kg/schema.md](kg/schema.md)). `kg/query.py` and `kg/mcp_server.py` give agents read-only access; `kg/textsearch.py` is the BM25 baseline.
- `Targets/`, `registry/targets.json`: frozen research targets. Five ask whether a hypothesis of the `Ax1GenBoxTwo` result is needed (answered, `Targets/Answers.lean`); five reproduce known countermodels for the benchmark. `kg/brief.py` writes an agent brief per target to `briefs/`, and a local Left to Solve draft to `export/lts/` (not submitted). `scripts/check_solution.py TARGET FILE` checks an answer.
- `bench/`: the retrieval benchmark: development items (`items.json`), held-out items (`heldout.json`), the open necessity targets (`necessity.json`), runner, scorer and per-run scores in `bench/results/`. Raw answers stay in `upstream/bench-runs/`.
- `reports/`: [Stage 1 baseline](reports/stage1-baseline.md), [Stage 3 knowledge graph and benchmark](reports/stage3-knowledge-graph.md), [Left to Solve compatibility](reports/left-to-solve-compatibility.md) and the unreviewed [note on the `Ax1GenBoxTwo` result](reports/ax1genboxtwo-note.md).

`scripts/check_registry.py --lean` rejects `sorryAx` and nonstandard axioms for machine-checked results. Still missing from a production checker: freezing reviewed statement types against solver edits, sandboxed builds, and the hybrid-witness audit the companion paper uses for anything outside `companion/` (`scripts/companion_check.sh` runs it there).

## Sources

- Benzmüller, arXiv:2609.26806 v3 (Lean 4 port of the Notes): https://arxiv.org/abs/2609.26806. The ancillary code has no separate license; it is kept local pending clarification.
- Benzmüller, arXiv:2609.36279 v5 (companion; settles the Notes' ten open statements): https://arxiv.org/abs/2609.36279
- Original Isabelle dataset (BSD): https://www.isa-afp.org/entries/Notes_On_Goedels_Ontological_Argument.html, release 2026-02-06.
- Formal Papers and PaperLib: https://github.com/google-deepmind/formal-papers
- Left to Solve: https://github.com/lefttosolve2/open-math-agents and https://lefttosolve.com/physics/verify

See [AGENTS.md](AGENTS.md) for contributor and verification guidance. Claims of novelty and upstream research submissions require appropriate scholarly review.
