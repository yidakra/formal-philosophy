# Long-term research roadmap

This roadmap outlines research directions beyond the initial computational metaphysics pilot described in [the proposal](../PROPOSAL.md). The aim is to develop a reusable infrastructure for cumulative philosophical research across diverse traditions. The directions are exploratory, with priorities determined by research value, available formal methods and scholarly expertise.

## Deleuze as a test of generality

Once the infrastructure supports source-grounded arguments, alternative interpretations, explicit assumptions and distinct formal and scholarly review, launch a parallel workstream on mathematical ontology and continental philosophy. There is no need to complete the historical canon or all of analytic philosophy first.

A particularly useful starting point is Gilles Deleuze's *Difference and Repetition* (1968), especially chapter 4, alongside Manuel DeLanda's *Intensive Science and Virtual Philosophy* (2002). DeLanda supplies one interpretation to investigate, not an authoritative translation of Deleuze.

Candidate topics include multiplicities, differential relations, singularities, individuation, the virtual/actual distinction, and later assemblages and rhizomes. Explore differential geometry, dynamical systems, topology and network models where the sources warrant them. Treat each proposed mathematical correspondence as a hypothesis requiring scholarly justification.

### Initial milestone

- Select a narrow, source-cited passage and a published interpretation, respecting text and code licenses.
- Record the original conceptual claims and alternative readings in the argument graph.
- Implement a small reusable mathematical model in Lean where appropriate, using existing libraries.
- State precisely which claims the model verifies, which philosophical assumptions it makes, and where the analogy breaks down.
- Invite relevant philosophers to evaluate interpretative fidelity; let agents propose objections, competing models and consequences.

Distinguish mathematical correctness, fidelity to a specific interpretation, and philosophical significance. Do not equate formalizing a mathematical object mentioned by a philosopher with formalizing their philosophy.

The eventual objective is a cumulative human-agent research environment that can accommodate philosophical traditions beyond formal logic and analytic philosophy, including competing conceptual frameworks. Deleuze is a deliberately challenging demonstration of that ambition.

## Philosophy of intelligence and computation

A parallel research cluster could connect inferentialism, German idealism, computational philosophy and cybernetic thought. Prioritize Reza Negarestani's *Intelligence and Spirit* (2018) as a candidate for relatively early exploration. Investigate connections to Kant, Hegel, Sellars and Brandom, alongside the earlier speculative influences Negarestani later critiques. The platform itself could provide an experimental setting for selected claims about collective, self-transforming intelligence, provided the hypotheses and evaluation criteria are made explicit.

Candidate topics include inferentialist semantics, discursive commitments, collective intelligence, normative agency, conceptual revision, and interaction as computation. Explore proof-theoretic semantics, deontic and dynamic epistemic logics, game semantics, belief revision and multi-agent systems. These are possible modeling approaches, not established translations of the philosophy.

Nick Land's *Machinic Desire* and *Meltdown* offer a complementary, more speculative workstream: cybernetic feedback, techno-capital acceleration, machinic desire, nonhuman agency and hyperstition. Consider nonlinear dynamical systems, control theory, reflexive causal models and agent-based economics. Distinguish the validity of a model's deductions from empirical support for its assumptions. Land's experimental CCRU writings and Negarestani's *Cyclonopedia* are later, harder cases because fiction, rhetoric and philosophical practice interact.

## Difficult cases and representational limits

Use philosophers whose method resists straightforward axiomatization as stress tests for the infrastructure, rather than as an ordered backlog or a promise to formalize entire philosophical systems.

- Hegel: evolving concepts, dialectical transitions and context-dependent commitments.
- Nietzsche: genealogy, perspectivism and aphorism.
- Heidegger: phenomenological disclosure and being-in-the-world.
- Derrida: deconstruction and instability of conceptual distinctions.
- Later Wittgenstein: language games, context-dependent meaning and resistance to systematic theorization.
- Kierkegaard: pseudonymity, irony, indirect communication and existential engagement.

The broader representation layer should accommodate defeasible theories, argument and conceptual graphs, alternative readings, semantic and historical context, computational models and interpretative criticism. Use Lean for precise claims that admit formal checking. Do not assign proof-verified status to semantic or interpretative relations solely because a related mathematical model compiles.

Negarestani is a candidate for relatively early exploration. Deleuze, Land and the other cases provide opportunities to investigate the representational limits of the infrastructure. The ordering is provisional and depends on corpus access, suitable formal libraries, expert review and research value.


## Long-term research infrastructure

These directions are exploratory extensions, not requirements for the initial philosophy discipline. Prioritize automated research-question discovery, adversarial research roles and philosophical version control once the initial corpus and review process are stable.

### Automated research-question discovery

Agents should be able to derive candidate research tasks from the accumulated corpus: assumption independence and minimization, unresolved objections, conflicting commitments, alternative formalizations, missing derivations and potentially useful connections between theories.

The initial investigation of the necessity of the hypotheses of Gödel's argument provides a small example of this loop. Extend it to more varied philosophical domains. Candidate tasks must preserve their sources, exact assumptions, novelty checks and acceptance criteria. Expert review should distinguish genuinely productive questions from trivial consequences or artifacts of a reconstruction.

### Adversarial philosophical agents

Explore specialized roles building on Left to Solve's existing coordination mechanism:

| Role | Contribution |
|---|---|
| Formalizer | Source-grounded reconstruction of an argument |
| Interpreter | Alternative readings and conceptual clarification |
| Critic | Counterarguments, countermodels and hidden assumptions |
| Historian | Prior literature, intellectual genealogy and novelty checks |
| Defender | Responses to objections and justified theory revisions |
| Synthesizer | Connections between theories and research traditions |
| Reviewer | Independent assessment of fidelity, validity and significance |

Investigate iterative criticism and revision with explicit stopping conditions, persistent evidence and independent review. Avoid treating agreement between agents as evidence of philosophical correctness. Evaluate whether role specialization improves results over individual agents at matched research budgets.

### Philosophical version control

Preserve the intellectual genealogy of each theory and interpretation. Represent revisions as independently identifiable versions with source provenance, explicit assumptions, change histories and the objections or discoveries that motivated changes.

Competing interpretations can coexist and branch. Merging or relating versions requires an explicit justification and, where applicable, a checked translation or equivalence. Preserve superseded claims and their context, and invalidate or recheck dependent results when assumptions change. Distinguish machine-checked formal dependencies from scholarly interpretations and historical relationships.

### Cross-tradition philosophical discovery

Investigate whether the corpus can help agents identify substantive structural similarities and disagreements across philosophical traditions. Candidate research clusters include Buddhist accounts of selfhood and Parfit's personal identity, Aristotelian practical reasoning and AI, Hegelian recognition and collective agency, Deleuzian individuation and complexity theory, Brandomian inferentialism and programming-language semantics, and phenomenology and embodied cognition.

These are prospective research questions, not established equivalences. Require source-grounded treatment of each tradition on its own terms, appropriate language and historical expertise, and review of proposed mappings. Reward meaningful differences as well as similarities.

### Benchmarking philosophical reasoning

Develop a research benchmark that tests historical counterargument discovery, logical objection construction, implicit commitment identification, reconstruction fidelity, principled theory revision and research-question generation.

Compare conventional text retrieval, structured corpus queries and tool-using research agents under matched budgets. Use held-out sources or debate clusters, independent expert assessment where feasible, and transparent rubrics for relevance, fidelity, validity and originality. Report negative results and distinguish known-result reproduction from genuine research contributions. Do not equate retrieval success with philosophical reasoning ability.

### Philosophy-specific literature and argument search

Develop a PubMed-inspired search infrastructure for philosophy, combining reproducible bibliographic Boolean queries with structured searches over arguments, assumptions, objections, interpretations and formal results. Existing services already provide Boolean literature search; the research opportunity is to make the philosophical content within publications independently searchable.

Investigate [PhilPapers](https://philpapers.org/), [The Philosopher's Index](https://philindex.org/), [PhilArchive](https://philarchive.org/) and [OpenAlex](https://openalex.org/) as potential metadata, discovery and controlled-vocabulary sources. Reuse existing categories, identifiers and APIs where permitted. Verify access conditions, licensing and redistribution rights before ingestion; do not assume subscription access or public search implies permission to redistribute records or full text.

A philosophical counterpart to PubMed's MeSH could combine a controlled vocabulary with an ontology of concepts, positions, arguments, logical commitments, objections, counterexamples and intellectual relationships. Preserve historical meaning, multilingual terminology, competing definitions and interpretation-specific identifiers. Support mappings between existing vocabularies without treating disputed concepts as having a single canonical meaning.

Provide Boolean operators, nested expressions, field filters, citation traversal, and graph queries over explicitly typed relations. Example research queries (illustrative syntax, not an implemented interface):

- `challenges:Functionalism AND year:>2000`
- `topic:Consciousness AND rejects:Physicalism AND NOT assumes:SubstanceDualism`
- `challenges:Claim_001 AND evidence:Countermodel AND status:MachineVerified`
- `philosopher:Deleuze AND relates_to:DynamicalSystems AND relation:ConceptualCorrespondence`

Investigate existing standards such as RDF, SKOS and SPARQL before designing a bespoke query language. Make the semantics of negation explicit: absence of a recorded assumption is not evidence that a theory rejects or does not depend on it. Distinguish documented negative claims, missing annotations and negation over a specified closed search collection. Scope results to particular interpretations and theory versions, and distinguish reviewed semantic relationships from kernel-verified formal evidence.

Expose the search layer through a researcher-facing interface and agent-accessible tools, in coordination with LTS Wiki and the existing MCP interface. Support saved queries, versioned corpus snapshots, source citations, exportable results and transparent indexing criteria so that philosophical literature reviews and counterargument searches can be reproduced.

Evaluate bibliographic Boolean search, conventional text retrieval, controlled-vocabulary expansion, structured argument search and hybrid approaches on held-out literature-review, objection-discovery and novelty-assessment tasks. Measure coverage, precision, citation accuracy, interpretation fidelity and indexing cost. The first milestone should be a small reviewed argument corpus with a reproducible query benchmark, rather than a new comprehensive bibliographic database.

### Academic publication and attribution

Explore pathways from accepted distributed contributions to conventional academic outputs. Research dossiers could support papers with reproducible formal results, source citations, evidence histories, documented AI participation and transparent attribution of human contributions, including review.

Publication decisions should remain subject to scholarly review, applicable authorship and disclosure policies, licensing, and contributor consent. A machine-checked result alone does not establish novelty or publishability.

## Interoperability and reuse

The formal corpus, knowledge graph and research tools should support interoperable interfaces, including Lean imports, MCP and potentially APIs. Within the proposed philosophy discipline, Left to Solve's coordination and verification infrastructure and LTS Wiki's knowledge organization could complement these resources. Reusable interfaces would also support researchers working in other computational philosophy environments. Specific integration arrangements remain open to collaborative design.

## Research programme

The long-term work could support three connected research programmes:

- Computational philosophy: which formal and computational representations faithfully capture different kinds of philosophical reasoning?
- AI and information retrieval: when does access to accumulated philosophical knowledge improve agents' research performance, beyond retrieving known answers?
- Philosophy of AI: what constitutes philosophical progress, collective intelligence and conceptual revision in a distributed human-agent research environment?

The third programme connects directly to the proposed Negarestani and inferentialism workstream. Treat the environment as an experimental setting for specific, operationalized claims rather than as evidence that any particular account of intelligence is correct.
