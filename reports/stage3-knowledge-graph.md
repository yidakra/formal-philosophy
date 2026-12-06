# Stage 3: knowledge graph, retrieval benchmark and first research loop

Status: preliminary local experiment, pending independent review. The results have not been submitted for academic publication. Scores come from one solver model and a judge of the same family, on small item sets, and should be interpreted as exploratory evidence.

## Summary

- **The graph.** It covers the formal corpus: two upstream Lean packages, our pilot, bridge and
  companion packages, the registry and a small curated layer. It has 3,162 nodes and 14,480 edges.
  - Every edge records its basis. 8,434 edges are machine edges read off elaborated Lean terms;
    the four kernel-backed types among them are marked `verified`.
  - The rest are textual (4,301), registry (497), heuristic (1,147) and curated (101). Curated
    edges are interpretative and unreviewed.
  - Schema: [kg/schema.md](../kg/schema.md).
- **Graph retrieval did not beat plain text retrieval at answering questions.**
  - On 8 held-out questions written from the papers, BM25 over the papers alone scored 0.84 key-point
    coverage. The graph retrievers scored 0.11–0.12 when they hold paper text only for cited
    passages. They scored 0.53 once every paper paragraph was added.
  - On the 20 development items the revised graph retriever only tied text retrieval. It had been
    revised on those same items.
- **The accumulated records helped where the answer is a record.**
  - On development questions whose rubric comes from our index or registry, text retrieval over the
    papers alone scored 0.39–0.42. Retrieval that includes our records scored 0.67–1.0.
  - Those questions are answerable from the records by construction, so this shows the records
    hold the information. It does not show they help reasoning.
- **The research loop worked, but retrieval was not what made it work.**
  - The graph's dependency data gave five frozen targets: does `GoedelV3Plain.g_ex` need each of
    its hypotheses? The kernel checked an answer for all five within an hour.
  - `Ax2b` is not needed. `Ax2a`, `Ax3`, `Ax4` and `Ax1GenBoxTwo` are needed, relative to the
    retained hypotheses.
  - The solver decided four of the five with no retrieval, and all five with text or graph context.
  - What made the loop possible is the formal infrastructure: explicit hypotheses, frozen statements,
    a checker that pins the statement and bans axioms, and a registry that records the answers.

## What was built

| part | files | what it does |
|---|---|---|
| declaration index | `tools/DeclIndex.lean`, `scripts/index_upstream.py`, `index/*.json` | every named constant of the five packages with its kind, statement hash, direct constants of type and value, `collectAxioms` closure, imports; private names mapped back |
| graph | `kg/build.py`, `kg/graph.json`, `kg/curated.json`, `kg/citations.lock.json` | typed nodes and edges, each with a basis; curated arguments cite line ranges whose text is hash-locked |
| retrieval | `kg/query.py`, `kg/mcp_server.py`, `kg/textsearch.py` | search, neighbours, `claim_status`, `compare_theories`, `assumptions`, `countermodels`, `objections`, `context`; the same over MCP (stdio); a BM25 baseline |
| targets | `Targets/*.lean`, `registry/targets.json`, `scripts/check_solution.py` | ten frozen statements (five necessity questions, five reproductions); the checker pins the statement as Left to Solve does with `type_of%`, allows only standard axioms, and bans held-out constants transitively |
| briefs | `kg/brief.py`, `briefs/`, `export/lts/` | an agent brief per target from the graph: related results with their machine assumptions, the same claim across theories, curated objections, prior results, the contract |
| benchmark | `bench/` | items, runner, scorer, results; raw answers and diagnostic text stay in `upstream/bench-runs/` |

**Graph contents.**
- **Nodes:**
  - 2,827 declarations, 89 modules, 73 anonymous upstream examples (`countermodel` / `openproblem`);
  - 10 theory versions with 48 premises;
  - 35 registry tasks, 5 candidate targets, 17 claim families;
  - 13 concepts, 15 arguments, 24 cited passages and 6 sources.
- **Machine edges:**
  - `proof_uses` (3,816);
  - `depends_on_assumption` (`collectAxioms`);
  - `uses_hypothesis` (hypothesis-bundle fields projected in our proof terms);
  - `fidelity_checked` (96 bridge and companion `Iff.rfl` checks);
  - `statement_uses` and `definition_uses`.
- **Logic:** a module's logic (K, KB, S4, S5, ...) is computed from the frame postulates in its
  import closure.
- **Curated layer:** 15 arguments, for example the modal-collapse objection, the replies that collapse
  was intended or comes with maximality, the Evil parody, the nominals objection, and the
  requirements on a conjunction axiom. They are linked by 21 relations (`challenges`, `revises`,
  `responds_to`, `parody_of`, `supports`), all `unreviewed`.

**What the graph answers that text search cannot.** These answers are computed from the
elaborated terms, not retrieved:
- `kg_assumptions PhilosophyPilot.GoedelV3Plain.g_ex` lists the hypotheses the proof term actually
  uses: `Ax2a`, `Ax2b`, `Ax3`, `Ax4` from the bundle, `Ax1GenBoxTwo` as a parameter.
- `kg_compare_theories OpenQuestions.Ax1GenTwoVariant3Plain OpenQuestions.Ax1GenTwoVariant2` reports
  that of 71 shared declarations only the definition of `Ess` differs.
- `kg_claim_status UniqueEss2` lists the statement across theories, with its status in the source,
  its logic and our checked countermodels.

These are sufficient-dependency reports. Necessity needs a countermodel, and the schema says so on
every such edge.

## Benchmark

### Design

- **Items** (`bench/items.json`, 20):
  - 5 theory comparison, 6 assumption analysis and 4 informal counterargument questions with
    rubrics (key points and listed errors);
  - 5 Lean counterargument items: reproduce a known countermodel against a frozen target, with the
    existing witness held out of retrieval and banned by the checker.
  - 10 informal rubrics were written from the papers' own text. 5 come from our index, registry or
    Lean docs, so they favour any retriever that sees our records.
- **Held-out items** (`bench/heldout.json`, 8):
  - Written from paper passages that no curated argument cites and no earlier item uses.
  - Written after the revised retriever was frozen and before any retriever ran on them. Hashes
    at run time: items `bbd5c826…`, `kg/query.py` `e382351b…`, `bench/run.py` `fcbd0568…`.
- **Conditions:** the same prompt and an 8,000-character context budget. Only the context differs.

  | condition | context |
  |---|---|
  | `none` | no context |
  | `text_raw` | BM25 over the papers and upstream Lean |
  | `text` | BM25 over those plus our Lean, registry and curated records |
  | `graph` | run 1 graph retriever: depth-first expansion from search seeds |
  | `graph2` | breadth-first expansion plus structural module comparison, revised after run 1 on the same items |
  | `graph3` | graph2 over the graph with every paper paragraph added as a passage node, with heuristic `mentions` edges; frozen before the held-out runs |

  Held-out nodes are hidden from every retriever.
- **Solver and judge:**
  - The solver is Claude Sonnet through the `claude` CLI, with every tool and MCP server disabled,
    in an empty directory.
  - Lean answers go through `scripts/check_solution.py`, with one repair round.
  - A judge of the same family scores informal answers against the rubric, with citations stripped.
  - A blind review sheet for a human is in `upstream/bench-runs/<run>/blind_review.md`. It has
    not been graded.

### Results

**Development items, key-point coverage** (runs 1 and 2 pooled, n per cell 3–8; graph2 is run 2
only and was revised on these items):

| category, rubric source | none | text_raw | text | graph | graph2 |
|---|---|---|---|---|---|
| theory comparison, papers | 0.42 | 0.84 | 0.92 | 0.77 | 0.82 |
| theory comparison, our records | 0.50 | 0.42 | 1.00 | 0.17 | 0.67 |
| assumption analysis, papers | 0.29 | 0.92 | 0.92 | 0.61 | 1.00 |
| assumption analysis, our records | 0.17 | 0.39 | 0.83 | 0.78 | 0.93 |
| counterargument, papers | 0.38 | 0.96 | 0.92 | 0.85 | 0.92 |
| Lean counterargument, validated | 0.70 | 1.00 | 0.70 | 0.80 | 1.00 |

**Held-out items, key-point coverage** (2 runs × 8 items):

| category | none | text_raw | text | graph | graph2 | graph3 |
|---|---|---|---|---|---|---|
| theory comparison (n=4) | 0.05 | 1.00 | 0.80 | 0.00 | 0.10 | 0.42 |
| assumption analysis (n=6) | 0.04 | 0.75 | 0.62 | 0.17 | 0.17 | 0.58 |
| counterargument (n=6) | 0.00 | 0.83 | 0.75 | 0.14 | 0.08 | 0.56 |
| all (n=16) | 0.03 | **0.84** | 0.72 | 0.11 | 0.12 | 0.53 |
| errors per answer | 1.50 | 0.88 | 1.38 | 1.50 | 1.75 | 1.38 |
| gold passage retrieved | – | 0.94 | 0.62 | 0.00 | 0.00 | 0.69 |

Scores per run and per item are in `bench/results/` (run1, run2, heldout-a, heldout-b).

### Reading the results

1. **On questions about the papers, coverage decides.**
   - graph and graph2 hold paper text only for the 24 passages the curated arguments cite. On
     held-out questions they retrieved none of the gold passages and scored like no retrieval.
     This is a gap in coverage, not evidence about graph structure.
2. **With coverage matched, the graph still lost.**
   - graph3 has every paragraph, yet it scored 0.53 against 0.84 for BM25 over the same
     paragraphs.
   - Two causes are visible in the contexts: the graph's search ranks worse than BM25, and its
     expansion fills the budget with declarations and records that do not bear on the question.
   - Adding our records to BM25 (`text`) lowered held-out coverage from 0.84 to 0.72, for the same
     reason.
   - In a corpus of two papers, a fixed budget is better spent on source text.
3. **The development tie is not evidence.** graph2 was revised after run 1 on the same 20 items.
   Its 0.88 overall in run 2, against 0.90 for text, is a training score.
4. **Where the records help.**
   - On development rubrics written from our records, retrieval that sees the records scored
     0.67–1.0. Papers alone scored about 0.4.
   - On item A2, which turns on which definition differs between two theories, the structural
     comparison (`cmp:` blocks) gave graph2 the right declaration: 0.33, against 0 for graph. Text
     retrieval scored 1.0, because our own Lean docstrings state the difference in words.
   - These questions favour the records by construction. What they show is that the records hold
     information the papers do not, not that a graph is the best way to retrieve it.
5. **Lean items do not separate the conditions.** The five reproductions were solved in most
   conditions, including no retrieval: 7 of 10 with none, 10 of 10 with text_raw. They are too
   easy for this comparison.

## The research loop: necessity of the `g_ex` hypotheses

The registry records `GoedelV3Plain.g_ex` as `sufficient`: the proof uses `Ax2a`, `Ax2b`, `Ax3`,
`Ax4` and `Ax1GenBoxTwo`, as the graph's machine edges show. That raised the question whether each
is needed, which is the distinction AGENTS.md asks for. Five targets drop one hypothesis each
(`Targets/V3PlainGexWithout*.lean`).

The same solver attempted each under three conditions (`bench/necessity.json`, run
`necessity-r1`). Every accepted answer was re-checked with `scripts/check_solution.py`, then
recorded in `PhilosophyPilot/GoedelV3PlainNecessity.lean`. `Targets/Answers.lean` links each
answer to its frozen statement by `Iff.rfl`. The registry holds them as tasks
`goedel-v3plain-gex-without-*`, all `machine_checked`, all unreviewed.

| dropped | answer | none | text | graph2 | note |
|---|---|---|---|---|---|
| `Ax2a` | needed: one world, everything positive, nothing God-like | yes | yes | yes | no axioms at all |
| `Ax2b` | **not needed**: `G_ex` follows from the rest | yes | yes | yes | proof uses world-naming witnesses, so not hybrid-free |
| `Ax3` | needed | no | yes | yes | countermodel has a world where nothing actually exists |
| `Ax4` | needed | yes | yes | yes | countermodel is a dead end where nothing actually exists |
| `Ax1GenBoxTwo` | needed: one world, three individuals, majority positivity | yes | yes | yes | genuine model with every individual existing |

Limits:
- Each "needed" is relative to the retained hypotheses only.
- The `Ax3` and `Ax4` countermodels work through an empty actual domain at a world, which the
  targets allow because they assume only a nonempty type of individuals. Whether those hypotheses
  are needed when every world has an actual individual is open here, and would be the next
  targets.
- The `Ax2b` proof is not hybrid-free, so it says nothing about v5's hybrid-free question.
- None of this has been checked against the literature.
- See [ax1genboxtwo-note.md](ax1genboxtwo-note.md) for the result these refine and its limits.

## What this says about cumulative knowledge

In this pilot, accumulated knowledge paid off as **formal infrastructure**, not as retrieval
context:
- Hypotheses were made explicit parameters (Stage 2), so the necessity questions could be stated.
- Machine dependency edges showed which hypotheses a proof uses, so it was clear what to ask.
- Frozen statements and the checker made answers from a solver trustworthy without reading them first.
- The registry and graph absorbed the answers as new nodes for the next round.

As retrieval context, the graph's curated summaries and records did not beat BM25 over the
sources. They crowded out source text when the budget was tight.

A better design probably keeps BM25 over the sources for the context and calls the graph for
structural queries: dependencies, comparisons, claim status and prior results. That suggests
offering the graph as tools, via `kg/mcp_server.py`, rather than as static context. This was
not tested. It would need a tool-using solver and a matched budget of tool calls.

## Caveats

- **Sample sizes and judging.**
  - Item sets are small: 20 development and 8 held-out items, at most two runs.
  - Differences under about 0.15 are within run-to-run variation. For example, text on the
    development items scored 0.92 and 0.90 across the two runs.
  - The judge is of the same model family as the solver. The rubrics are ours. The blind human
    review has not been done.
- **Development items favour the retriever that sees our records** for the 5 rubrics written from
  them. The held-out items favour retrievers with full paper coverage. Neither set measures objection
  discovery beyond the papers' own objections.
- **graph3's paragraph layer** uses heuristic `mentions` edges and lives only in the local graph,
  because it carries full source passages. The committed graph retains metadata and short source-status annotations, with full upstream passages omitted.
- **Retrieval recall** counts gold line ranges present in the context. A passage cited through a
  curated argument summary does not count.
- **Cost.** The solver cost about $11 in total, plus judge calls.

## Reproduce

```sh
python3 kg/build.py && python3 kg/brief.py           # needs the local upstream copy for graph_full
python3 bench/run.py --run-id R --conditions none text_raw text graph graph2 graph3
python3 bench/run.py --items-file bench/heldout.json --run-id H --conditions none text_raw text graph graph2 graph3
python3 bench/score.py R && python3 bench/score.py H --items-file bench/heldout.json
python3 bench/run.py --items-file bench/necessity.json --run-id N --conditions none text graph2
```
