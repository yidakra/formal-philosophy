# Preliminary technical report: variant 3′ under `Ax1GenBoxTwo` has only one-world models

**Status:** Preliminary, machine-checked results awaiting independent scholarly review. This report documents a conditional formal derivation and its limitations. It makes no claim of novelty or of satisfaction of the companion article's hybrid-free criterion.

## The statement

`PhilosophyPilot/GoedelV3Plain.lean`, over an arbitrary frame (logic K: no condition on the
accessibility relation), with hypotheses as explicit parameters and no global axioms:

- **Hypotheses.** Variant 3′ of Gödel's argument (Gödel's essence with the non-emptiness clause,
  `PIncE`; `Ax4` with the plain inclusion of variant 2): `Ax2a`, `Ax2b`, `Ax3`, `Ax4` (the bundle
  `Axioms P`), the conjunction axiom in the combined reading `Ax1GenBoxTwo` (at least two distinct
  conjuncts, each necessarily positive), and a nonempty type of individuals.
- **Not assumed.** `Ax1`, `Ax1GenTwo`, reflexivity or any other frame condition.
- **Results.**
  - `const`: every world-lifted proposition has the same truth value at any two worlds.
  - `one_world`: any two worlds are equal.
  - `g_ex`: at every world an actual God-like being exists (`G_ex`).
  - `mc`: modal collapse.
  - `axioms_satisfiable`: a one-world model satisfies all hypotheses, so they are not
    inconsistent.
- **Kernel axioms.** `propext`, `Classical.choice`, `Quot.sound`. The registry records it as tasks
  `goedel-v3plain-boxtwo-g-ex` and `goedel-v3plain-boxtwo-mc`, status `machine_checked`,
  dependency reading `sufficient`.

`companion/Companion/BoxTwoParam.lean` instantiates the hypotheses at the constants of the upstream
module `OpenQuestions.Ax1GenTwoVariant3Plain` and checks by `Iff.rfl` that the bundle,
`Ax1GenBoxTwo` and the conclusions are the upstream statements. It then derives the upstream
`G_ex` and `MC`, and `#print axioms` shows neither `Ax1GenTwo` nor `Ax1`. Three mutants are
rejected: `∃ᵐ` for `∃ᴱ`, the box premiss dropped, and `Ax4` with the non-emptiness clause.

## Proof sketch

1. `l_BoxTwo` (v5's `L_BoxTwo`): being God-like is positive. If two distinct properties are
   positive at `w`, `Ax1GenBoxTwo` applies to the set of positive properties, whose box premiss is
   trivial. Otherwise every positive property is the universal one, and `Ax2a` gives a
   contradiction.
2. `diaG` (`Th4`): from `L` and `Ax4`, possibly an actual God-like being exists. Otherwise the
   empty property would be positive, against `Ax2a` and `pTop` (v5's `PTop`).
3. `reach`: a God-like being `g` at `u` sees, at some successor, an instance of every non-empty
   property `χ`. If not, `χ` is vacuously an essence of `g`, because the non-emptiness clause of
   `PIncE` is all that is left to check. Necessary existence (`Ax3`) then exemplifies `χ` at a
   successor, which exists by `serial` (v5's `Serial`, from `Ax2a`, `Ax3`, `Ax4`).
4. `const`: suppose `q` holds at `w` and fails at `v`. Then the constant properties `λ_. q` and
   `λ_. ¬q` are both non-empty. Take a God-like `g` at a successor `u` of `w` (step 2).
   - Whichever of `q`, `¬q` holds at `u` is positive there (`posOfGod`), and necessarily so
     (`Ax2b`).
   - By `reach`, `g` sees a successor where the other one has an instance. By `th2` a God-like
     being exists there too, and it has the positive property: a contradiction.
5. `g_ex` and `mc` are `const` applied to `∃ᴱ x. G x` and to the arbitrary proposition `φ`.
   `one_world` applies `const` to `λu. w = u`, which is a nominal. Only `one_world` uses that
   term; `g_ex` and `mc` do not go through it.

## Relation to the companion article (arXiv:2609.36279v5)

v5 is the latest version, checked on 2026-12-06 (v1 28 Sep 2026, v5 1 Nov 2026).

- Sect. `sec:boxtwo` (`main.tex` 1414–1457) introduces `Ax1GenBoxTwo` and shows it meets the
  article's three requirements on a conjunction axiom. For variant 3′ it proves `L` and `Th4`
  (`L_BoxTwo`, `Th4_BoxTwo`).
- It derives the collapse there "only with a nominal", using `NoNecExist`, `OneWorld_abs` and
  `MC_OneWorld`, with reflexivity. It states (line 1456): "Whether `G_ex` follows hybrid-free is
  open: Nitpick finds no countermodel and gives up (session L)."
- The assessment (lines 1585–1595) repeats that the combined reading leaves `G_ex` open in
  variant 3′.

Candidate technical contribution:
- `G_ex` and the collapse in variant 3′ under `Ax1GenBoxTwo` in K, without reflexivity.
- A proof term whose witnesses are `λ_. q` and `λ_. ¬q` for the proposition at hand. v5's own
  detector, run on the upstream-setting copy (`companion/Companion/BoxTwoV3Plain.lean`, both
  modes), flags nothing. A negative control with a nominal witness is flagged.

Relation to established results:
- v5 already shows that variant 3′ has a single world under this reading, with a nominal and
  reflexivity. `one_world` reaches the same single world.
- The derivation exploits the restriction to trivial models. Whether it meets the companion article's hybrid-free criterion remains unresolved.

## Relation to other work

- **Lindheim, Zenodo 23795772** (v1, 2026-10-30, CC-BY-4.0, "nominal-free proofs"). The `const`
  lemma is his, in checks K3 (`Ax1GenBoxVariant3`) and K7 (`TwoV3`). Our proof adapts it to
  variant 3′ and combines it with v5's `L_BoxTwo`, `Serial` and `PTop`. None of his four
  deposits (23795768, 23795772, 23795777, 23795779) mentions `Ax1GenBoxTwo`. We read his files
  and did not run them.
- **Lindheim, "A certified map of variants of Gödel's ontological argument"** (2026-10-19). It
  excludes the conjunction-axiom variants from its map.
- **alozanoroble/godel-ontological-lean** (GitHub, last pushed 2026-11-22, no license file). It
  covers Gödel 1970, Scott, Anderson, Fitting and Hájek, and does not mention `Ax1Gen` or
  `Ax1GenBoxTwo`. Its paper reads modal collapse as a frame condition: a disjoint heap of
  isolated one-world models. Our `one_world` is stronger: under these hypotheses there is one
  world in total, not one per component.
- **Not checked.** Literature after 2026-12-06; the Isabelle sessions of v5 (Isabelle is not
  installed here); private correspondence. A search limited to these sources cannot show that
  the result is unknown to the authors.

## Limits of its philosophical significance

- **Trivial models.** Every model of the hypotheses has exactly one world. Then `G_ex` says only
  that a God-like being exists at that world, and modal collapse holds for free. The result
  vindicates neither the argument nor the reading. If anything it counts against
  `Ax1GenBoxTwo` as a reading for variant 3′, for anyone who wants contingency. That fits v5's
  own judgement that this reading "answers less", and its diagnosis that the collapse comes with
  the maximality of the positive properties: the `const` proof turns on exactly that maximality
  (`Ax2a` with `posOfGod`).
- **Conditional.** It is a statement about one formal reading: the shallow HOML embedding, as
  parameterized here, with actualist quantifiers where the source has them. It says nothing
  about other variants, other readings of Gödel's footnote, or the informal argument.
- **The open-question criterion.** "Hybrid-free" is v5's notion. A detector pass is evidence, not
  a proof that the formula is a theorem of the modal logic. `one_world` itself uses a nominal;
  only `g_ex` and `mc` are candidates for the hybrid-free claim.
- **Size.** The proof is short and assembles known lemmas. Experts may consider it immediate.
  Its contribution beyond existing proofs remains to be assessed.
- **Necessity of the hypotheses.** Five frozen targets ask whether `Ax2a`, `Ax2b`, `Ax3`, `Ax4`
  or `Ax1GenBoxTwo` can be dropped (`registry/targets.json`). All five now have checked answers
  (`PhilosophyPilot/GoedelV3PlainNecessity.lean`, unreviewed).
  - `Ax2b` can be dropped, though by a proof with world-naming witnesses.
  - The other four are needed, relative to the retained hypotheses. The countermodels for `Ax3`
    and `Ax4` use a world with no actual individual.
  - Details: [stage3-knowledge-graph.md](stage3-knowledge-graph.md).

## Independent review requirements

1. A literature check by a person, including v5's Isabelle sessions L and F and anything after
   November 2026.
2. A source-fidelity review of `Ax1GenBoxTwo` against `main.tex` 1417–1424. The `Iff.rfl` bridge
   checks the upstream Lean, not the formula in the paper.
3. A decision whether the whole-term criterion of v5 (lines 1995–2040) is met, beyond the
   detector pass.
4. Expert assessment of the contribution in relation to existing results, including consultation with the relevant authors where appropriate.
