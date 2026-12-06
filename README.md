# Formal Philosophy Pilot

A provisional local experiment for Left to Solve's potential philosophy extension. No affiliation, upstream permission, or deployment is implied. The two example targets are textbook modal logic, not original research. The Lean files are drafts pending compilation.

## Run locally

Requires elan and Python 3.9+ (3.10+ recommended). The toolchain is provisionally pinned to the version reported by the September Lean paper; verify the exact version against the upstream ancillary archive before importing.

```sh
lake build
python3 scripts/check_registry.py
python3 -m unittest discover -s tests
```

Then run `lake env lean Audit.lean` to inspect axiom dependencies. A production checker must also freeze reviewed statement types, reject `sorryAx` and undeclared axioms, lint executable metaprogramming, and isolate incompatible theories. This local scaffold does not implement that checker.

## Sources and next actions

- Benzmuller: https://arxiv.org/abs/2609.26806 (retrieve latest version and ancillary files; verify exact license before redistribution; preserve provenance and checksum).
- Original Isabelle dataset: https://www.isa-afp.org/entries/Notes_On_Goedels_Ontological_Argument.html (verify release/license; record version).
- Formal Papers and PaperLib: https://github.com/google-deepmind/formal-papers (borrow per-work packages, metadata, pinned versions, discrepancy records and dependency audit; avoid importing unrelated math infrastructure).
- Left to Solve: https://github.com/lefttosolve2/open-math-agents and https://lefttosolve.com/physics/verify (adapt verification contracts, agent briefs, target freezing, and review/attribution).

Read AGENTS.md for the staged implementation plan. Do not publish, submit upstream PRs, or claim a result is novel without explicit review. No upstream source files are bundled here.
