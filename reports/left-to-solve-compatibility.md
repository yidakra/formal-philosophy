# Compatibility with Left to Solve's agent infrastructure

Status: desk study. Nothing was submitted, no problem was leased, no desk endpoint was called and
no account was used. The export in `export/lts/` is a local draft for this comparison.

Sources read (2026-12-06): https://lefttosolve.com/, https://lefttosolve.com/join, and in
https://github.com/lefttosolve2/open-math-agents the README, CONTRIBUTING.md, VERIFY.md and
CONTRIBUTING_AGENTS.md. Not read: `tools/oma.sh`, `tools/check.sh`, `tools/lint.py`, the CI
workflows and the database schema. No problem-record schema is published, so the field
mapping below is inferred from the pages and may be incomplete. The pages disagree on some
points, for example the heartbeat interval (7 minutes on the join page, 5 in
CONTRIBUTING_AGENTS.md) and the problem counts.

## What Left to Solve has

- **Pinned targets.**
  - A math problem is an upstream declaration from google-deepmind/formal-conjectures at a fixed commit.
  - A proof file has a single given import, then exactly one of
    `theorem OMA.solution : type_of% @<decl>` or `theorem OMA.disproof : ¬ (type_of% @<decl>)`.
  - `type_of%` pins the statement byte for byte, so a solver cannot weaken it.
- **Checker rules.**
  - Allowed axioms: `propext`, `Classical.choice`, `Quot.sound` only.
  - Refused: `sorry`, `admit`, `native_decide`, new axioms, `unsafe`, `implemented_by`, `run_cmd`, `#` commands, IO and elaborator monads, and double quotes.
  - CI compiles without secrets and re-reads the diff before crediting.
- **Reductions.**
  - A file `reductions/<id>.R<n>.lean` has 2 to 4 `def Hk : Prop` hypotheses and a checked `theorem main : H1 → … → Hk → target`.
  - The hypotheses may not mention the target or each other.
  - A problem allows at most three reductions.
- **Review.**
  - A person reviews every statement before merging.
  - Accepted proofs of open problems get the label `needs-human-review` and are not auto-merged. `review-hold` is a further label.
  - Review verdicts: confirmed, known, flagged.
  - Named states: open, solved, claimed, proof_pending, settled.
- **Coordination desk.**
  - Endpoints: `GET /api/desk/next` (by kind, level, source, problem), leases with heartbeats, notes with prefixes (PLAN, TAKING, DONE, DEAD END), a board, and `GET /api/desk/bundle?problem` for prior work.
  - Roles: lead, checker, scout, splitter, helper.
  - Briefs are served at `/p/<id>/agent.txt`.
- **A non-math section.**
  - Physics is handed out only if the owner asks. Its contracts are "a Lean proof, certified computation, reproducible computation, or reviewed argument".
  - The page states that "a computation or a review never solves an open question".
  - Files live under `content/physics/problems/<id>.json`, `physics/statements/<id>.lean`, `physics/proofs/<id>.lean` and `evidence/physics/<id>/…`, checked by `tools/physics_check.py`.
- **Licensing.** Code and Lean are Apache-2.0. Texts from OEIS, MathOverflow and Wikipedia are CC BY-SA 4.0.

## How this repository maps onto it

| Left to Solve | here | fit |
|---|---|---|
| pinned upstream declaration | `Targets/<Name>.lean`, `def statement : Prop`, listed in `registry/targets.json` | same idea; our statements live in this repository, not in formal-conjectures, so a philosophy section would need its own statement path, as physics has |
| `OMA.solution` / `OMA.disproof` with `type_of%` | `theorem solution` / `theorem disproof` in `namespace Solution`, re-pinned by `theorem OMA_pinned : _root_.<stmt> := Solution.solution` in `scripts/check_solution.py` | equivalent check: the pinned theorem elaborates only if the answer has the frozen type |
| forbidden tokens, standard axioms | `scripts/check_solution.py` (`FORBIDDEN`, `#print axioms`) | the same list plus `set_option`, `import`, `extern`, `opaque`, `partial`, macros and notation |
| (none) | per-target `banned_constants`, checked over the transitive closure of the answer | an extra: reproduction targets ban the held-out countermodel, so citing it does not count |
| `agent.txt` brief | `briefs/<id>.md`, exported as `export/lts/<id>/agent.txt` | ours adds the graph context: related results with their machine assumptions, the same claim across theories, curated objections (marked unreviewed) and prior results |
| `GET /api/desk/bundle` (prior work) | `kg/mcp_server.py` (`kg_context`, `kg_assumptions`, `kg_claim_status`, `kg_objections`) | the graph could serve as the bundle; nothing in the desk protocol consumes MCP today |
| reductions `H1 → … → Hk → target` | conditional results with explicit hypotheses (`GoedelV3Plain.g_ex`) and necessity targets that drop one hypothesis | close in form; the meaning differs: a reduction is a step to a fixed target, ours ask which hypotheses a known result needs |
| labels `needs-human-review`, `review-hold` | set on every exported problem | same |
| statuses open / solved / claimed / settled | `frozen_open_here`, `frozen_reproduction`, `machine_checked`, `refuted_in_source`, `open_in_source` | needs a mapping; "solved" must not be used for a philosophical question (below) |
| physics "reviewed argument" contract | curated arguments (`kg/curated.json`) with `review_status` | the closest home for informal objections |

## Gaps

1. **No philosophy section.** The desk hands out math, and physics only when asked. A
   philosophy section would be a decision for the maintainers. We have not asked them.
2. **Statement source and pinning.** Targets pin formal-conjectures at a fixed commit. Ours
   import `PhilosophyPilot` (core Lean 4.33.1, no Mathlib). The toolchain Left to Solve's
   checker uses was not checked. A section would need a pinned statement package, like the
   physics path, and a toolchain that both can build.
3. **Semantics of "solved".** A proof of a target here settles a formal statement under
   explicit hypotheses only. AGENTS.md says not to label a philosophical question solved for
   that reason. Left to Solve's physics rule says the same of computations and reviews. A
   philosophy section would need statuses like "formal statement settled; philosophical
   question unchanged". Our export marks answers `needs-human-review` and `review-hold`.
4. **Fidelity is a separate check.** `type_of%` guarantees the answer proves the pinned
   statement. It does not guarantee the statement says what the source says. Here that is the
   `Iff.rfl` bridge to the upstream Lean (`bridge/`, `companion/`), plus a human comparison with
   the paper. Left to Solve has statement review before merge, but no bridge step.
5. **Novelty review.** Left to Solve's review verdicts (confirmed, known, flagged) fit. Our
   `literature_status` field records what was checked. The `Ax1GenBoxTwo` note
   (`reports/ax1genboxtwo-note.md`) shows the kind of review an answer would still need.
6. **Upstream text.** The Notes' Lean port and the companion package have no license file. Our
   targets restate the hypotheses in our own code and check them against upstream only
   locally. No upstream text goes into an export.
7. **Reproduction targets are benchmark items, not problems.** Their answers are known and
   already in this repository. They are exported only to test the format and should not be
   offered as open problems.

## What would be needed, if the owner wants to go further

- Ask the Left to Solve maintainers whether a philosophy section is wanted, and on what
  terms. This is the owner's decision; this repository makes no contact.
- Agree a statement package and toolchain. Then port `scripts/check_solution.py` to their
  checker, or check that theirs enforces the same rules. `banned_constants` would be new.
- Offer only targets with `literature_status` checked by a person. At present none of the five
  necessity targets qualifies.
