# Stage 1 baseline and first Stage 2 result

Date: 2026-12-06. Rerun everything with `./scripts/reproduce.sh` (about 2 minutes after the first
toolchain download).

## Environment

| | |
|---|---|
| OS | macOS 27.3, arm64 |
| elan | 4.5.0 (36ddaff58 2026-11-30) |
| Lean | 4.33.1 (commit 819816b2e0a3), pinned by `lean-toolchain`, same as both upstream packages |
| Lake | 5.0.0-src+819816b |
| Python | 3.15.2 (scripts use the standard library only) |

## Upstream sources (`provenance/upstream.lock.json`)

| id | version | sha256 | license | decision |
|---|---|---|---|---|
| arxiv-2609.26806v3 | v3, 2026-10-01 (latest on 2026-12-06) | `27bbcd73…0c2a86` | CC BY 4.0 on the arXiv record; no license file in `anc/` | keep local, ask |
| arxiv-2609.36279v5 | v5, 2026-11-01 (latest on 2026-12-06) | `5a552bb6…a1c6b3` | CC BY 4.0 on the arXiv record; no license file in `anc/` | keep local, ask |
| AFP Notes_On_Goedels_Ontological_Argument | release 2026-02-06 | `ca835ed3…a0b39` | BSD (AFP entry page) | redistributable, kept local for uniformity |

The AFP checksum equals the one recorded upstream in `anc/tools/afp-sources.sha256`. `scripts/fetch_upstream.py`
refuses an archive whose checksum differs, and refuses archive entries that are links or
that escape the target directory. Nothing under `upstream/` is committed. The committed
`index/*.json` files hold declaration names, kinds, line numbers, axiom sets and statement
hashes and short source-status annotations. Full upstream statements and source files are omitted.

**Licensing question:** whether arXiv's CC BY 4.0 grant covers the ancillary Lean and Python
code remains unresolved. Until redistribution permissions are clarified, these sources are fetched locally.

## Upstream build, as shipped

| check | result |
|---|---|
| `lake build`, Notes package (30 modules) | success; 45 `declaration uses sorry` warnings, one for each anonymous `countermodel`/`openproblem` example, none for a named declaration |
| `palomar/Goedel1970.lean`, `palomar/ScottT3.lean` | both depend only on `propext, Classical.choice, Quot.sound` |
| `tools/lean-check/*.lean` (25 parse-agreement files) | all silent (agree) |
| `tools/compare_statements.py` against the AFP release | 548 of 548 identical, exit 0, matching `VERIFICATION.md` |
| `lake build`, companion `OpenQuestions/lean` | success; 28 `sorry` warnings, all on anonymous examples |

**Lint** (`scripts/lint_lean.py`): there is no `#eval`, `initialize`, `unsafe`, `native_decide` or
`implemented_by` in either library. `IO.` occurs only in tools outside the library targets
(`tools/thf/thf_body.lean`, the THF exporter; `OpenQuestions/audit/HybridAudit.lean`).
`countermodel` and `openproblem` are macros that expand to `sorry`.

## Declaration index (`tools/DeclIndex.lean`, `scripts/index_upstream.py`)

The index is read from the compiled environment, one module per fresh environment, because the
modules reuse top-level names and cannot be imported together. Each declaration's axiom closure
comes from `Lean.collectAxioms`.

| package | modules | theorems | defs | postulates (`axiom`) | named decls using `sorry` | anonymous examples |
|---|---|---|---|---|---|---|
| notes-v3 | 30 | 294 | 269 | 159 | 0 | 45: 35 refuted, 10 open |
| openquestions-v5 | 26 | 613 | 1446 | 320 | 0 | 28: 22 refuted, 6 open |

Comparison with upstream `tools/axioms-report.txt`: the axiom sets agree for **294 of 294**
theorems, with no theorem missing on either side. The upstream tabulator finds theorems with a
regex over `theorem` lines; this index does not, so the agreement is an independent check.
These figures match the abstract of 2609.26806v3: 294 theorems, and 45 statements refuted or
left open, of which 10 are open.

Every named result of the upstream package depends on global postulates: the signature `i`, `e`,
`R`, `existsAt`, `P`, the theory axioms, and the frame axioms. As `palomar/README.md` says, they are therefore
inadmissible as accepted results under our rules. They serve as source statements, and are
re-proved in parameterized form where needed.

## Status of the targets named in AGENTS.md

The ten statements the Notes leave open are `Th3` in S4 for variants 2 and 3 (actualist and
possibilist), and `UniqueEss1`/`UniqueEss2` of variant 3 (actualist, possibilist, mixed). The companion
**arXiv:2609.36279v5** (Benzmüller, *Proofs Without Nominals*) settles all ten affirmatively and
hybrid-free. `UniqueEss1`/`UniqueEss2` hold already in K (its Theorem `thm:uniqueess-k`),
via `AllExist` and `MC_K`.

**UniqueEss1/2 are therefore not open.** They are recorded as reproduction-only candidates. Open questions
now come from the companion's section "What stays open" and its six `openproblem` examples. Its v5
comments say Björn Lindheim's harness already answered three parts of those questions; those
deposits are on Zenodo and have not been checked yet. No candidate is frozen, and none should be
called open until that check is done.

## Stage 2: first result/countermodel pair (Scott `T3`)

New modules: `PhilosophyPilot/HOML.lean` (parameterized embedding with no postulates) and
`PhilosophyPilot/Scott.lean`.

| declaration | statement | axioms |
|---|---|---|
| `Scott.T3_of_symm` | A1–A5 prove `T3` on every symmetric frame | propext, Classical.choice, Quot.sound |
| `Scott.S4_axioms_satisfiable` | A1–A5, nonemptiness, reflexivity and transitivity have a model | propext |
| `Scott.T3_not_derivable_S4` | `T3` does not follow from A1–A5 + nonempty + S4 | propext |
| `Scott.T3_not_derivable_K` | the same over K | propext |
| `Scott.MC_not_derivable_S4` / `_K` | the same for modal collapse | propext |

The witness `twoWorld` has worlds w₀ and w₁, with R the identity plus w₀→w₁ (reflexive,
transitive, not symmetric). It has one individual, actual at both worlds. A property is positive
iff the individual has it at w₁. Every retained assumption holds, and `T3` fails at w₀: the
individual is not God-like there, since it lacks "being at w₁". This matches the size Nitpick
reports (card e=1, card i=2). The witness was built by hand, not copied from Nitpick's output.

**Source fidelity** (`bridge/`, a separate lake package that requires both this package and the
upstream package): instantiated at the upstream constants, our `Axioms`, `T3`, `MC`, `Frame.S4`
and `Frame.Nonempty` are definitionally the upstream axioms and statements of
`Notes.ScottVariantHOMLinK` and `Notes.ScottVariantHOMLinS4`. Each check is `Iff.rfl` or uses the
upstream axioms directly. Three mutants (◇ for □, possibilist for actualist quantifier, □ dropped)
are all rejected.

**Reading.** Relative to the retained assumptions, S4 does not suffice for `T3`, while symmetry
does. This does not show that symmetry is the weakest sufficient condition. The step from
"the parameterized implication is false" to "`T3` has no proof in the upstream module" is
meta-level: a proof there would abstract over the module's postulates to a proof of the
parameterized implication. That step is not itself checked in Lean.

## Stage 2, second batch: 30 of the 35 refuted statements

The source records 35 statements as refuted by Nitpick. Each is an anonymous `example`
closed by `sorry`, with no checked witness. 30 of them now have a checked countermodel in Lean:

| upstream module(s) | statements | witness | module |
|---|---|---|---|
| ScottVariantHOMLinK, ...inS4 | T3, MC | `Scott.twoWorld` (S4, not symmetric) | `Scott` |
| ScottVariantHOMLpossInS4 | T3, MC | `Scott.twoWorld`, possibilist axioms | `ScottPoss` |
| ScottVariantHOML, ScottVariantHOMLposs | UniqueEss2 | `Scott.idWorlds` (two worlds, R the identity: S5) | `Scott`, `ScottPoss` |
| TestsHOML, TestsHOMLinS4 | BarcanAct, ConvBarcanAct, ExImActualist(1-3), EQBoolExt2, ModalCollapse, EmptyProperty4/5 | `univ2` (two worlds, universal R, varying domains) | `BaseTests` |
| TestsHOMLinS4 | axB, ax5 | `Scott.twoWorld` | `BaseTests` |

Possibilist Scott is its own theory version (`ScottPoss`), not a flag on the actualist one.
Every countermodel depends on at most `propext`, and most on no axiom at all. `bridge/` now
covers seven upstream modules, and further mutants (possibilist for actualist quantifier,
UniqueEss1 for UniqueEss2) are rejected. `ScottPoss.T3_of_symm`, instantiated, re-derives the
upstream S5 theorem `T3` (`Bridge.ScottPoss.upstream_T3`); the same holds for the actualist one.

**Notes on the witnesses.** For actualist UniqueEss2 the source's Nitpick model has one world. The
witness here has two: the two essences differ at a world outside w₀'s cluster. Both kinds of model
refute the statement; they are not the same model.

## Stage 2, third batch: all 35

The remaining five are all `UniqueEss2`. Each needed its theory written as a hypothesis bundle
first, as a separate theory version:

| upstream module | equality in `UniqueEss2` | theory (namespace) | Nitpick |
|---|---|---|---|
| GoedelVariantHOML2 | Leibniz `≡ᵐ` | `GoedelV2` (actualist) | card i=1 |
| GoedelVariantHOML2AndersonQuant | Leibniz `≡ᵐ` | `GoedelV2AQ` (possibilist `PInc`, actualist `E`) | card i=2 |
| GoedelVariantHOML2poss | Leibniz `≡ᵐ` | `GoedelV2Poss` | card i=2 |
| EvilDerivable | primitive `=ᵐ` | `Evil` | card i=2 |
| ScottVariantHOMLAndersonQuant | primitive `=ᵐ` | `ScottAQ` (possibilist `A2`/`Ess`, actualist `NE`) | card i=2 |

One witness serves all five: `Scott.idWorlds`, with "positive" read as "had by the individual
at this world". For `Evil`, it is read as "not had there". Each theory's axioms are checked on it,
which also shows each axiom set is satisfiable over S5 (`S5_axioms_satisfiable`). `HOML` gains
`mor`, `mconpred` and `mexclor` for `Ax1` and `Ax2a`.

The Gödel and Evil witnesses depend on `propext`, `Classical.choice` and `Quot.sound`, Lean's
three standard axioms. `Ax2a` states that `P φ` or `P ~φ` holds, exclusively, for every
proposition, and checking it on the witness needs excluded middle. The Evil `A4` needs it too.
The Scott witnesses still use no axiom. `bridge/` covers the five new modules: the axioms
and `UniqueEss2` hold by `Iff.rfl`. Mutants that swap `≡ᵐ` and `=ᵐ`, swap the order of `A3` and
`A4` in Evil, or give the mixed version the actualist axioms are all rejected.

As for actualist Scott, the source's Nitpick model for actualist `GoedelVariantHOML2` has one
world, while this witness has two. Both refute the statement; they are not the same model.

## Companion checks (arXiv:2609.36279v5)

`companion/` is a separate lake package. It builds against the companion paper's Lean package,
which stays local like the rest of `upstream/`. Its modules contain only our proofs.
`scripts/companion_check.sh` builds it, prints the axioms of every theorem, and runs v5's own
hybrid-witness detector (`anc/OpenQuestions/audit/HybridAudit.lean`, witness and whole-term
modes) on each module. A nominal-witness control (`CtrlOneV2`) is flagged as it should be.
Every other module has 0 flags. A detector pass is evidence, not a proof of hybrid-freeness.

**The six `openproblem` examples of v5.** Each is proved against its module's postulates. The
theorem statements repeat the `example` statements verbatim, in the same module.

| module | statement | file |
|---|---|---|
| Ax1GenOneVariant2 (×2) | `Ax1GenOne` gives `Ax1Gen`, and the `Ax1GenBox` premiss form | `OneV2` |
| Ax1GenTwoVariant2Poss | `Ax1GenTwo` gives `Ax1Gen` | `TwoV2Poss` |
| Ax1GenTwoVariant2AndersonQuant | `Ax1GenTwo` gives `Ax1Gen` | `TwoV2AQ` |
| Ax1GenTwoVariant3PlainPoss | `Ax1GenTwo` gives `Ax1Gen` | `TwoV3PlainPoss` |
| Ax1GenTwoVariant3PlainAndersonQuant | `Ax1GenTwo` gives `Ax1Gen` | `TwoV3PlainAQ` |

The proofs are short case splits on how many members `Φ` has at the world. Lindheim's deposits
prove the actualist variants 2 and 3′ (checks K1, K2), not these quantifier copies. v5 proves
`One_gives_S` for variant 3 only, through its nominal one-world route. These are results inside
the upstream postulates; they are not yet restated with explicit hypotheses or reviewed.

**`Ax1GenBoxTwo` in variant 3′.** v5 (main.tex, Sect. `sec:boxtwo`, line 1456) leaves open whether
`G_ex` follows hybrid-free under the combined reading, Nitpick finding no countermodel. It
derives the collapse there only with a nominal and reflexivity.
`PhilosophyPilot.GoedelV3Plain` proves both over arbitrary frames (logic K):

- **Hypotheses:** `Ax2a`, `Ax2b`, `Ax3`, `Ax4`, `Ax1GenBoxTwo` and a nonempty type of individuals.
- **Not used:** `Ax1`, `Ax1GenTwo` and any frame condition.
- **Results:** `g_ex` and `mc`. The key lemma `const` says every world-lifted proposition has one
  truth value at all worlds. Applied to "this is world w", it gives `one_world`: every model of
  the hypotheses has exactly one world.
- **Non-vacuity:** `axioms_satisfiable` gives such a model.
- **Fidelity:** `Companion.BoxTwoParam` checks that, at the upstream constants, the bundle,
  `Ax1GenBoxTwo` and the conclusion are the upstream ones (`Iff.rfl`). It derives the upstream
  statements, and their axioms show no `Ax1GenTwo` and no `Ax1`. Three mutants are rejected:
  `∃ᵐ` for `∃ᴱ`, the box premiss dropped, and `Ax4` with the clause.

**Framing.** `one_world` is what the result amounts to. Under this reading of the
conjunction axiom there is no real possibility, and `G_ex` and the collapse follow almost at
once. v5 already derives a single world for variant 3′, but only with a nominal and
reflexivity (`OneWorld_abs`). The only possible gain is that this proof needs neither: it is a
nominal-free route to a known collapse, not a substantive answer to the open question.

The proof is short. It combines v5's `L_BoxTwo`, `Serial` and `PTop` arguments with the `const`
lemma of Lindheim's checks K3 and K7 (Zenodo 23795772, for `Ax1GenBoxVariant3` and
`Ax1GenTwoVariant3`). None of Lindheim's four deposits mentions `Ax1GenBoxTwo`. The registry
records it as a candidate result (`goedel-v3plain-boxtwo-g-ex`, `goedel-v3plain-boxtwo-mc`).
Novelty, source fidelity and hybrid-freeness are still unreviewed, and v5 itself counts the
combined reading as a weaker reading that "answers less". The result is a statement about
those axioms, not a philosophical answer. The literature comparison, the proof sketch and the
limits are in [ax1genboxtwo-note.md](ax1genboxtwo-note.md).

## Registry

`registry/tasks.json` is now schema v2. It adds theory and premise ids, source locations,
dependency readings (sufficient vs. not sufficient relative to retained assumptions), evidence
and typed relations. `scripts/check_registry.py --lean` re-runs `#print axioms` on every
machine-checked result. It rejects `sorryAx` or nonstandard axioms, and requires the reported set
to match the recorded one. Five unfrozen candidate targets are listed with their literature
status (the countermodel candidates are now done).

## Not done yet

- The Isabelle sessions (`tools/isabelle`, the companion's sessions) and the prover runs:
  Isabelle2025-2 is not installed.
- The Lindheim Zenodo deposits and a literature check of the companion's remaining open questions.
- Freezing candidate tasks, agent briefs, and the retrieval benchmark (Stage 3).
