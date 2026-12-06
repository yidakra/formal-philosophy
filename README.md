# Formal Philosophy

A research project investigating how humans and AI agents can develop, challenge and extend philosophical knowledge through source-grounded argument reconstruction, formal verification and collaborative research.

Philosophical progress depends on understanding the assumptions of a theory, its historical context, competing interpretations and existing objections. Formal Philosophy aims to make that knowledge accessible to researchers and agents, with a record of what has been verified, what remains disputed and what new questions arise.

**[Proposal: a philosophy research discipline for Left to Solve](PROPOSAL.md)**

The project proposes philosophy as an additional discipline within [Left to Solve](https://lefttosolve.com/), alongside mathematics and physics. The repository is an independent experimental prototype; integration and scholarly collaboration remain proposals.

## Initial pilot: computational metaphysics

The initial corpus draws on formal studies of Gödel's and Scott's ontological arguments. This domain provides established formalizations, competing axiom systems and precise proof and countermodel targets.

| Component | Preliminary results |
|---|---:|
| Corresponding upstream formal statements reproduced and compared | 548 |
| Agreement with upstream theorem axiom reports | 294/294 |
| Previously reported refutations with checked countermodels | 35/35 |
| Knowledge graph nodes | 3,162 |
| Knowledge graph edges | 14,480 |
| Frozen formal research targets | 10 |

Five of the targets investigate the necessity of the assumptions in one variant of Gödel's ontological argument. Checked answers establish that one assumption can be removed and the remaining four are necessary relative to the retained assumptions. Two countermodels rely on empty actual domains at particular worlds. All candidate research contributions await independent review.

An exploratory retrieval experiment on eight held-out questions found that BM25 over the source papers outperformed graph retrieval (0.84 vs 0.53 key-point coverage with full paragraph coverage). The structured corpus nevertheless enabled dependency analysis, frozen research targets and a formal verification loop. Future experiments will test combining ordinary literature retrieval with on-demand graph queries.

See the [baseline report](reports/stage1-baseline.md), [knowledge graph and evaluation report](reports/stage3-knowledge-graph.md) and [preliminary technical report on variant 3′](reports/ax1genboxtwo-note.md). These are local experimental results, not independently reviewed findings.

## Architecture

```mermaid
flowchart TD
    A["Source literature and formal libraries"] --> B["Source-grounded reconstructions"]
    B --> C["Lean proofs and countermodels"]
    B --> D["Versioned philosophical knowledge graph"]
    C --> D
    D --> E["Research briefs and structural queries"]
    A --> F["Literature retrieval"]
    F --> G["Human and AI researchers"]
    E --> G
    G --> H["Formal verification and scholarly review"]
    H --> D
```

The formal library records conditional claims and explicit hypotheses. The graph links theory versions, formal dependencies, sources, objections and interpretations. Machine-derived relations are distinguished from heuristic and curated relations. Researchers can query the corpus through Python, CLI or a read-only MCP interface.

The [compatibility study](reports/left-to-solve-compatibility.md) describes how existing Left to Solve coordination and verification mechanisms might support this research workflow. [Draft problem exports](export/lts/) demonstrate a proposed format, not a deployed integration or a list of unsolved problems.

| Directory | Purpose |
|---|---|
| `PhilosophyPilot/` | Parameterized higher-order modal logic, theories and checked results |
| `Targets/` | Frozen statements and checked answers |
| `bridge/`, `companion/` | Fidelity checks and proof reproductions against locally fetched upstream libraries |
| `index/`, `registry/` | Declaration metadata, assumptions and result records |
| `kg/` | Graph generation, schema, query interface, MCP server and text search |
| `bench/` | Retrieval benchmark, scoring tools and quantitative results |
| `briefs/`, `export/lts/` | Generated research briefs and draft task exports |
| `provenance/`, `scripts/`, `tests/` | Source locks, reproduction, checking and tests |

## Reproduce the pilot

Requires elan and Python 3.9+ (standard library only). The Lean toolchain is pinned to 4.33.1.

```sh
lake build
lake env lean Audit.lean
python3 scripts/check_registry.py --lean
python3 -m unittest discover -s tests
```

The complete baseline fetches checksum-pinned upstream archives, reproduces their builds, indexes declarations and checks fidelity:

```sh
./scripts/reproduce.sh
```

Check the generated graph and research briefs:

```sh
python3 kg/build.py --check
python3 kg/brief.py --check
```

The benchmark additionally requires a configured model CLI, local source archives and potentially paid model calls. See the [experiment report](reports/stage3-knowledge-graph.md) for reproduction commands and evaluation limitations.

The current checker is a research prototype. It pins the submitted answer to the frozen statement and audits dependencies, but production isolation and a trusted, immutable target environment remain necessary for accepting arbitrary external submissions. Do not execute untrusted Lean code outside an appropriate sandbox.

## Long-term research directions

The [research roadmap](docs/long-term-roadmap.md) describes extensions into epistemology, decision theory, the philosophy of intelligence and computation, mathematical ontology and continental philosophy. It also explores automated research-question discovery, adversarial research roles, versioned theories and a PubMed-inspired search infrastructure for philosophical arguments and literature.

## Contribution and verification standards

Contributions should identify source passages, theory versions, explicit assumptions and the status of their claims. A machine-checked proof establishes a formal consequence; source fidelity, philosophical relevance and originality require separate assessment. Alternative interpretations can coexist, and countermodels establish limitations relative to their retained assumptions.

See [contributor guidelines](AGENTS.md), the [graph schema](kg/schema.md) and the [research proposal](PROPOSAL.md). The project welcomes scholarly feedback on the proposed methodology and candidate results.

## Sources and licensing

The repository includes an [Apache-2.0 license](LICENSE). Third-party works and derived material remain subject to their own licenses and attribution requirements. The primary sources for the pilot are:

- [Benzmüller, arXiv:2609.26806 v3](https://arxiv.org/abs/2609.26806), Lean 4 port of the Notes on Gödel's ontological argument.
- [Benzmüller, arXiv:2609.36279 v5](https://arxiv.org/abs/2609.36279), companion study.
- [Original Isabelle dataset](https://www.isa-afp.org/entries/Notes_On_Goedels_Ontological_Argument.html), Archive of Formal Proofs, release 2026-02-06 (BSD).
- [Lindheim, Zenodo 23795772](https://zenodo.org/records/23795772), nominal-free proof methods (CC BY 4.0 as recorded in the technical report); adaptations are identified in the relevant files and report.
- [Formal Papers and PaperLib](https://github.com/google-deepmind/formal-papers).
- [Left to Solve](https://github.com/lefttosolve2/open-math-agents).

The upstream source archives and full extracted statement indexes are fetched locally into the gitignored `upstream/` directory. Redistribution permissions for the ancillary Lean and Python sources remain unresolved. The committed index and graph contain declaration metadata, hashes, short factual source-status annotations and project-authored material; they omit full upstream source files, statement indexes and paper passages. The bridge and companion packages include formal statements and reconstructions referencing the upstream work. See the [source manifest](provenance/upstream.lock.json) and baseline report for details. The project's license does not override third-party rights.

