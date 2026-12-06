# Knowledge graph schema (v1)

`kg/build.py` builds the graph from three committed inputs:
- `index/*.json`: the declaration index of the two upstream Lean packages and of our `pilot`,
  `bridge` and `companion` packages, made by `tools/DeclIndex.lean`;
- `registry/tasks.json`: our results, theories and premises;
- `kg/curated.json`: concepts, informal arguments and dialectical relations, written by hand.

It writes `kg/graph.json` (committed; metadata and short source-status annotations, with full upstream statements and passages omitted) and, where the local upstream copy
exists, `upstream/kg/graph_full.json` (statement text, docstrings, cited passages, source of our
own declarations; never committed). `kg/citations.lock.json` holds the SHA-256 of every cited
line range, so that a changed source is noticed (`kg/build.py --check`).

## Nodes

| kind | id | from | key attributes |
|---|---|---|---|
| `source` | `src:<id>` | curated | title, url, license |
| `module` | `mod:<package>:<module>` | index | `logic` (machine, from the frame postulates in scope: K, KB, S4, S5, ...), `quantification_heuristic`, `variant_heuristic` |
| `declaration` | `decl:<package>:<qualified name>` | index | `decl_kind`, `role`, `line`, `statement_sha256`, `value_hash`, `nonstandard_axioms`, `doc` (ours only) |
| `example_claim` | `ex:<package>:<module>:<line>` | index | anonymous upstream `example` closed by `countermodel` or `openproblem`: `name`, `status_in_source` (`refuted_in_source`, `open_in_source`), `annotation`, `local_status` |
| `claim_family` | `fam:<name>` | heuristic | statements sharing a name across theories |
| `theory` | `theory:<id>` | registry | our theory versions |
| `premise` | `premise:<id>` | registry | a hypothesis of a theory version, with its Lean field and upstream postulate |
| `task` | `task:<id>` | registry | a result with `status`, `dependency_reading`, evidence, reviewer notes |
| `candidate_target` | `cand:<id>` | registry | |
| `concept` | `concept:<id>` | curated | label, summary |
| `argument` | `arg:<id>` | curated | `arg_kind` (objection, response, repair, diagnosis, result), summary, `review_status` |
| `passage` | `psg:<source>:<file>:<a>-<b>` | curated / registry | a cited line range |

Declaration roles: `primitive` (types and constants of the embedding signature), `embedding`
(connectives), `base_postulate` (nonempty domains), `frame_condition`, `theory_postulate`,
`definition`, `theorem`, `hypothesis_bundle` and `premise_field` (our `Axioms` structures and their
fields), `fidelity_check` (bridge and companion `_iff` checks), `structure`, `constructor`.
Auto-generated declarations (recursors, `casesOn`, notation) are left out.

## Edges and their basis

Every edge has `basis`, `verified` and, except registry edges, `review_status`.

| basis | meaning | types |
|---|---|---|
| `machine` | read off elaborated Lean terms | `statement_uses`, `proof_uses`, `definition_uses`, `depends_on_assumption` (collectAxioms), `uses_hypothesis` (our theorems: hypothesis fields projected in the proof term, transitively through our lemmas), `fidelity_checked` (our declaration is definitionally the upstream one, checked by a bridge `Iff.rfl`) |
| `textual` | mechanical, from text or hashes, not semantic | `in_module`, `imports`, `from_source`, `part_of`, `same_printed_statement` |
| `registry` | recorded by us in `registry/tasks.json`; carries the task's `status` | `realized_by`, `realized_in`, `in_theory`, `assumes`, `formalizes`, `reproduces`, `addresses`, `complements`, `follows_from` |
| `heuristic` | from names; may be wrong | `instance_of` (claim family), `concept_of` (name patterns) |
| `curated` | interpretative, by hand, unreviewed | `challenges`, `revises`, `responds_to`, `parody_of`, `supports`, `targets`, `about`, `cites`, `formally_supported_by` |

`verified: true` marks the four machine edge types the Lean kernel itself vouches for. A
`depends_on_assumption` or `uses_hypothesis` edge means the proof uses the assumption: the
assumptions are sufficient, not shown necessary. Necessity relative to retained assumptions needs
a countermodel task (`dependency_reading` in the registry).

Caveats recorded on edges:
- `same_printed_statement`: two modules can print the same text with names that denote
  different constants.
- `uses_hypothesis`: only fields of a hypothesis bundle are tracked; a hypothesis passed as a separate parameter (such as `Ax1GenBoxTwo`) shows under the statement's constants instead. A field used only through pattern matching on the bundle is not seen.
- `fidelity_checked` without an `_iff` name: the counterpart is matched by the constants of the
  check.

## Interfaces

- `kg/query.py`: CLI and Python API with `search`, `node`, `neighbors`, `claim_status`,
  `compare_theories`, `assumptions`, `countermodels`, `objections` and `context` (graph-assisted
  retrieval under a character budget).
- `kg/mcp_server.py`: the same functions as MCP tools over stdio.
- `kg/textsearch.py`: the BM25 baseline over the same corpus.
- `kg/brief.py`: agent briefs for the frozen targets, and a draft Left to Solve export.

`Holdout` (node-id regexes) hides nodes from all of them. A derived status such as
`local_status` is shown only if a task that grounds it is visible.
