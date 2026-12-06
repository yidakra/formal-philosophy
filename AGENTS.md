# Contributor and research guidelines

The project investigates how a source-grounded, versioned collection of philosophical theories can support distributed proof, countermodel, assumption analysis and objection discovery tasks. Prioritize a verified corpus before expanding the interface or ingesting literature at scale. External submissions and publication of research claims require maintainer authorization and appropriate review.

The stages below describe the original pilot methodology and provide guidance for future corpus extensions. See [the Stage 3 report](reports/stage3-knowledge-graph.md) for the pilot results and [the roadmap](docs/long-term-roadmap.md) for future research directions.

## Stage 1: baseline
- Run the local commands in README. Fix compilation issues if any. Record exact versions and proof axiom reports. Require no sorry or nonstandard global axioms for accepted named results.
- Fetch the latest arXiv ancillary archive for 2609.26806 and record version, sha256, source URL and licensing. If code redistribution rights are unclear, keep local and request clarification. Reproduce upstream build as-is in a separate package. Anonymous upstream sorry placeholders are task data only, never admissible proof dependencies.
- Inspect the parameterized examples (palomar directory reported in the earlier paper). Build a declaration index for the upstream exact modules, statements and axiom dependencies; compare with the supplied report. Extract openproblem and countermodel examples as candidate targets, preserving distinctions. Confirm target status against the latest paper and literature.

## Stage 2: first research tasks
- Freeze reviewed statements, using parameters and explicit hypotheses instead of global philosophical axioms. Keep incompatible systems in separate contexts and test model nonemptiness/satisfiability where relevant. Check equivalence with the source formulation or document semantic changes.
- Start with a single already refuted statement (Scott T3 in K or S4), using the original countermodel as a reproduction target. Formalize a concrete witness and verify it satisfies every retained assumption and falsifies the exact target. A toy modal T example is already provided as a smoke test.
- Next investigate one source-reported open statement (candidate: UniqueEss1 or UniqueEss2), after checking the exact latest statement and novelty. Do not turn a missing proof into a claimed refutation.
- Record each result with source location, theory ID, exact declaration, premise IDs, status, checked evidence, reviewer notes and relation edges. Distinguish sufficient dependencies from necessary assumptions; a model of weakened premises with conclusion false proves necessity only relative to the retained assumptions.

## Stage 3: knowledge graph and evaluation
- Use a JSON registry initially. Expand to typed nodes for sources/passages, concepts, theory versions, formal claims, proofs, countermodels and informal objections. Separate machine-derived proof dependencies from reviewed semantic relations such as challenges/revises. Preserve alternative interpretations.
- Generate a self-contained agent brief for each frozen target, including current literature/status, source links, exact context, related arguments, acceptance contract and prior attempts. Prevent a solver from modifying the target or introducing axioms. Use sandboxed CI and separate source-fidelity/novelty review.
- Construct a small retrieval benchmark: hold out known objections/countermodels, compare identical agents with no retrieval, text retrieval and graph-assisted retrieval (matched budget and access to source corpus). Measure relevant objection recall, citation accuracy, validated countermodels and logical errors; use blind review for informal claims.
- Assess compatibility with Left to Solve's physics-style verification contracts and coordination workflow. Do not label philosophical questions solved merely because a conditional formal statement is proved.

Deliverable: reproducible build, verified result/countermodel pair, source-linked index, 5-10 frozen candidate tasks and a short experimental report. A graph DB and generic philosophy DSL are deferred until a real need emerges.
