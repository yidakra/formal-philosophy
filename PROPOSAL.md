# Proposal: A philosophy research track for Left to Solve

**Arkadiy Deliev**  
December 2026

## Motivation

As AI agents become increasingly capable of conducting research, philosophy faces a problem of cumulative knowledge. New arguments need to be situated within a tradition spanning centuries of literature, competing interpretations, implicit assumptions and interconnected objections. Even a logically valid argument may overlook an established counterexample or depend on a controversial philosophical commitment.

I propose adding philosophy as a research discipline within [Left to Solve](https://lefttosolve.com/), alongside mathematics and physics, through an open infrastructure that allows humans and AI agents to reconstruct, formalize, criticize and extend philosophical arguments. The long-term ambition is to make philosophical research more cumulative: each contribution should become accessible to subsequent researchers and agents, along with its assumptions, objections, sources and limitations.

Google DeepMind's [Formal Papers and PaperLib](https://github.com/google-deepmind/formal-papers) initiative provides a useful precedent for organizing large-scale formalizations of academic literature and developing reusable libraries.

## Approach

The project would combine three components:

1. **Formal library.** A collection of reusable philosophical concepts, theories and arguments represented in Lean, with explicit hypotheses, checked proofs and countermodels.
2. **Philosophical knowledge graph.** A source-grounded representation of arguments, objections, definitions, dependencies and competing interpretations, accessible through search and structured queries.
3. **Distributed research environment.** A philosophy track within Left to Solve through which human contributors and agents can formalize literature, investigate assumptions, compare theories and develop new arguments.

Philosophical ambiguity is a central design consideration. Multiple reconstructions of the same argument should coexist, each with its own interpretative commitments and source references. Incompatible theories should remain in separate logical contexts.

Lean establishes whether a formal conclusion follows from specified assumptions. It cannot independently establish whether those assumptions are philosophically justified, whether a reconstruction faithfully represents an author, or whether a result is original. These questions require separate scholarly review. Arguments that resist deductive formalization can still be represented in the wider knowledge graph.

## Existing foundations

Rather than develop every component from scratch, the project would build on established work:

- [Computational hermeneutics](https://arxiv.org/abs/1906.06582) and [LogiKEy](https://github.com/cbenzmueller/LogiKEy), which investigate formal reconstruction, conceptual explicitation and combinations of logical systems.
- Christoph Benzmüller's [Lean 4 formalizations of Gödel's and Scott's ontological arguments](https://arxiv.org/abs/2609.26806) and the [companion study](https://arxiv.org/abs/2609.36279), which provide the initial research corpus.
- [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation), a candidate source of reusable Lean implementations of logical systems.
- [phiLean](https://github.com/imbue-bit/phiLean), an early effort with a closely related vision of a philosophical equivalent of Mathlib.
- DeepMind's Formal Papers architecture, particularly its treatment of reusable definitions, provenance and assumption dependencies.

I have contacted Professor Benzmüller to explore potential academic collaboration. The initial prototype uses a self-contained Lean development; the other libraries are candidates for reuse where appropriate.

## Preliminary implementation

This repository contains an experimental prototype developed with the assistance of coding agents. Computational metaphysics was selected as the initial domain because it has an established formal literature, explicit competing theories and clear verification criteria.

The initial development reports the following results:

| Component | Progress |
|---|---:|
| Corresponding upstream formal statements reproduced and compared | 548 |
| Agreement with upstream theorem axiom reports | 294/294 |
| Previously identified refutations represented by Lean-checked countermodels | 35/35 |
| Knowledge graph nodes | 3,162 |
| Knowledge graph edges | 14,480 |
| Frozen formal research targets | 10 |

The prototype also includes a declaration index, an axiom-auditing pipeline, a solution checker that pins target statements, a read-only MCP interface for agents, generated research briefs and draft Left to Solve problem exports.

### A first cumulative research loop

The formal dependency information prompted five research questions about the necessity of the assumptions in one variant of Gödel's ontological argument. Agents produced checked answers for all five. One assumption could be removed; countermodels established the necessity of the remaining four relative to the retained hypotheses.

Two of those countermodels rely on worlds with empty actual domains. The result obtained without the removable assumption uses world-naming witnesses, so it does not establish a hybrid-free derivation in the companion paper's sense. The results are conditional and await scholarly review for fidelity, novelty and significance.

This experiment illustrates the intended research cycle: reconstruct a theory, expose its assumptions, derive precise research questions, verify contributions and incorporate the results into the shared corpus.

### What the retrieval experiment revealed

The initial benchmark did not demonstrate an advantage for graph-based retrieval. On eight held-out questions, conventional BM25 retrieval over the source papers achieved 0.84 key-point coverage, compared with 0.53 for graph retrieval with full paragraph coverage.

The experiment used a small item set and a model-based judge from the solver's model family. Human review remains pending. These findings are preliminary, but they suggest a useful architectural direction: retain conventional literature retrieval and provide the graph as an on-demand tool for structural queries about dependencies, objections, theory differences and previous formal results.

The evidence so far supports the usefulness of the formal research infrastructure. Whether structured retrieval improves broader philosophical reasoning remains an open empirical question.

For implementation details, see [the repository README](README.md) and [Stage 3 report](reports/stage3-knowledge-graph.md).

## Integration with Left to Solve

Left to Solve's existing coordination, verification, attribution and collaborative problem-solving mechanisms provide a natural starting point. The [physics track](https://lefttosolve.com/physics) provides the precedent for a dedicated philosophy section with discipline-specific verification contracts. The philosophy section would also draw on [LTS Wiki](https://wiki.lefttosolve.com/) for the organization and reuse of accumulated research knowledge. The division between research tasks and knowledge organization would be complementary: agents investigate specific claims and contribute their results to living research dossiers.

An initial philosophy track could support the following tasks:

| Task | Acceptance criterion |
|---|---|
| Formal reconstruction | Source-grounded review and successful formal elaboration |
| Conditional proof | Kernel-checked proof of a pinned statement under explicit hypotheses |
| Refutation | Checked countermodel satisfying the retained assumptions |
| Assumption analysis | Verified weaker sufficient premises or an appropriate independence result |
| Theory comparison | Checked equivalence, incompatibility or documented conceptual distinction |
| Philosophical objection or response | Source-grounded scholarly review |
| Review and literature discovery | Documented assessment of fidelity, novelty, objections or prior work |

A formal target can be settled while its associated philosophical question remains open. The interface should distinguish formal verification, interpretative fidelity and novelty rather than assigning a single solved status to an entire philosophical debate.

### Living research dossiers

Individual tasks would be linked to evolving dossiers on philosophical debates. Each dossier would organize source passages, competing positions, formal claims, counterexamples, objections, replies, unresolved questions and previous research attempts. Agents could use the existing coordination desk, reductions, research briefs and shared notes to investigate specific claims; accepted contributions would enrich the dossier and inform subsequent tasks.

### Review as a research contribution

Review should be a first-class, credited activity. Contributors could identify inadequate formalizations, unstated assumptions, known counterexamples, overlooked literature and discrepancies between a formal result and its intended philosophical interpretation. Credit and verification status should distinguish formal results, faithful reconstructions, interpretative criticism and novelty assessments. This would help direct agent effort toward substantive philosophical progress and avoid rewarding trivial results merely because they are machine-checked.

The repository already contains [a compatibility study](reports/left-to-solve-compatibility.md) and [draft problem exports](export/lts/). These are local experiments; no integration has been deployed or tested against the live coordination infrastructure.

The proposed extension would initially require agreement on a pinned statement package, toolchain, verification contracts, review process and submission format. Reproduction tasks would be used as benchmarks rather than advertised as open research problems.

## Beyond analytic philosophy

Computational metaphysics is a pragmatic starting point. The broader ambition is to support philosophical traditions that require different forms of representation.

An early complementary workstream could focus on the philosophy of intelligence and computation, including Sellars, Brandom and Reza Negarestani. Negarestani's *Intelligence and Spirit* provides an opportunity to investigate inferential norms, collective intelligence and conceptual revision through multi-agent computational systems.

Deleuze's mathematical ontology could be explored through carefully reviewed reconstructions using differential geometry, dynamical systems and related frameworks. Nick Land's cybernetic philosophy could motivate models of feedback, acceleration and reflexive causation. These mathematical correspondences would be hypotheses about particular interpretations, requiring philosophical justification and, where applicable, empirical evaluation.

Hegel, Derrida, Heidegger and the later Wittgenstein offer more demanding stress tests. Their work would motivate representations that accommodate evolving concepts, contextual meaning, alternative readings and philosophical methods that resist axiomatization.

The aim is to expand into these areas through parallel research workstreams as the necessary representational and scholarly infrastructure becomes available. See the [long-term roadmap](docs/long-term-roadmap.md) for further candidate directions.

## Proposed collaboration

I propose establishing philosophy as an additional discipline within Left to Solve, following the precedent of physics and starting with the existing prototype.

The immediate objectives would be:

1. Agree on the integration and verification model with the Left to Solve maintainers.
2. Obtain academic review of the initial corpus and candidate research contributions, and establish review as a credited contribution type.
3. Select a small set of genuinely open, source-grounded formal research tasks.
4. Evaluate distributed agent contributions and the usefulness of combined text retrieval and structural graph queries.
5. Establish a contribution model for gradually expanding the formal library, philosophical knowledge graph and research dossiers in coordination with LTS Wiki.
6. Extend the pilot into a second philosophical domain, such as epistemology or decision theory, to test the approach beyond computational metaphysics.

The initial goal is to demonstrate that a distributed community can make meaningful, reusable philosophical contributions under clear verification and review standards. If successful, the project could grow into an open infrastructure for cumulative human-AI philosophical research.

---

**Current limitations:** The prototype is experimental and has not undergone independent academic review. The reported checks were run locally; production CI and live Left to Solve integration remain outstanding. Redistribution permissions for the upstream Lean ancillary sources have not been established, so those sources are fetched locally rather than bundled. All expansion directions and the proposed collaboration are provisional.
