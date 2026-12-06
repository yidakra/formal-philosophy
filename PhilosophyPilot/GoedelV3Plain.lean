import PhilosophyPilot.GoedelV2

/-!
# Variant 3′ under `Ax1GenBoxTwo`: `G_ex` and modal collapse in K, without a nominal

Source: `OpenQuestions.Ax1GenTwoVariant3Plain` (arXiv:2609.36279v5, ancillary files), the
variant 3′ of Gödel's argument: Gödel's essence with the non-emptiness clause (`PIncE`), `Ax4`
with the plain inclusion of variant 2. Sect. `sec:boxtwo` of v5 takes the conjunction axiom in
the combined reading `Ax1GenBoxTwo` (at least two different conjuncts, necessarily positive),
derives `L` and `Th4` there, and states: "Whether `G_ex` follows hybrid-free is open: Nitpick
finds no countermodel and gives up (session L)." Its collapse in variant 3′ uses a nominal
(`NoNecExist`, `OneWorld_abs`) and reflexivity.

Here, over an arbitrary frame (logic K, no frame condition), from `Ax2a`, `Ax2b`, `Ax3`, `Ax4`,
`Ax1GenBoxTwo` and a nonempty type of individuals:

* `const`: every world-lifted proposition has the same truth value at every pair of worlds;
* `G_ex`: at every world an actual God-like being exists;
* `MC`: modal collapse;
* `one_world`: there is only one world.

`one_world` frames the result. Under these hypotheses every model has a single world, so
`G_ex` and the collapse say little beyond that. v5 already reaches a single world in variant
3′, but with a nominal and reflexivity (`NoNecExist`, `OneWorld_abs`). What is new here, if
anything, is getting there without a nominal and in K. That does not give the open question a
substantive answer: this reading of the conjunction axiom leaves no room for real possibility.

The witnesses are property and proposition terms with no world parameter fixed by a world
name: `fun _ => q` and `fun _ => ¬ q` for the proposition `q` at hand. `Ax1`, `Ax1GenTwo` and
reflexivity are not used. `axioms_satisfiable` gives a one-world model of the hypotheses.

Method: the `const` lemma of Lindheim's checks K3 and K7 (Zenodo 23795772, for
`Ax1GenBoxVariant3` and `Ax1GenTwoVariant3`), adapted to variant 3′. It is combined with v5's
`L_BoxTwo`, `Serial` and `PTop` arguments. `companion/` checks that, instantiated at the upstream
constants, the hypotheses and conclusion are the upstream statements.

Status: machine-checked here, not reviewed. Whether "hybrid-free" in v5's sense holds is
checked separately with v5's detector on the upstream-setting copy
(`companion/Companion/BoxTwoV3Plain.lean`). A detector pass is evidence, not a proof that
no nominal is used.
-/

namespace PhilosophyPilot.GoedelV3Plain

open PhilosophyPilot.HOML

variable {F : Frame} (P : F.Property → F.Prop')

/-- God-like. -/
def G (x : F.Entity) : F.Prop' := mallposs fun φ : F.Property => mimp (P φ) (φ x)

/-- Necessary inclusion with the non-emptiness clause (upstream `PIncE`, `⊃ᴱ`). -/
def PIncE (φ ψ : F.Property) : F.Prop' :=
  mbox (mand (mprimneg φ (fun _ => (mbot : F.Prop'))) (mallact fun y => mimp (φ y) (ψ y)))

/-- Gödel's essence (upstream `Ess φ x := ∀ᵐ ψ, ψ x →ᵐ (φ ⊃ᴱ ψ)`). -/
def Ess (φ : F.Property) (x : F.Entity) : F.Prop' :=
  mallposs fun ψ : F.Property => mimp (ψ x) (PIncE φ ψ)

/-- Necessary existence (upstream `E`). -/
def E (x : F.Entity) : F.Prop' :=
  mallposs fun φ : F.Property => mimp (Ess φ x) (mbox (mexiact fun x => φ x))

/-- `Φ` has two different members at the world of evaluation (upstream `TwoMembers`). -/
def TwoMembers (Φ : F.Property → F.Prop') : F.Prop' := fun w => ∃ ψ₁ ψ₂, Φ ψ₁ w ∧ Φ ψ₂ w ∧ ψ₁ ≠ ψ₂

/-- The axioms of variant 3′ used here, in source order. The module's `Ax1` and its global
`Ax1GenTwo` are not assumed. `Ax4` takes the plain inclusion (`GoedelV2.PInc`). -/
structure Axioms : Prop where
  Ax2a : ∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))
  Ax2b : ∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))
  Ax3 : valid (P E)
  Ax4 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (GoedelV2.PInc φ ψ)) (P ψ))

/-- The conjunction axiom in the combined reading (upstream `Ax1GenBoxTwo`). -/
def Ax1GenBoxTwo : Prop := ∀ (Φ : F.Property → F.Prop') (φ : F.Property),
  valid (mimp (mand (mand (mand (TwoMembers Φ) (GoedelV2.PosProps P Φ))
    (mbox (GoedelV2.PosProps P Φ))) (GoedelV2.ConjOfPropsFrom φ Φ)) (P φ))

/-- Target `G_ex : ⌊∃ᴱ x, G x⌋`. -/
def G_ex : Prop := valid (mexiact fun x => G P x)

section Derivations

variable {P} (ax : Axioms P)
include ax

theorem ax2a' {φ : F.Property} {w : F.World} (hn : ¬ P φ w) : P (mnegpred φ) w :=
  (ax.Ax2a φ w).1.resolve_left hn

theorem posOfGod {x : F.Entity} {ψ : F.Property} {w : F.World} (hG : G P x w) (h : ψ x w) :
    P ψ w :=
  Classical.byContradiction fun hn => hG (mnegpred ψ) (ax2a' ax hn) h

theorem th1 {x : F.Entity} {w : F.World} (hG : G P x w) : Ess (G P) x w := fun ψ hψ v hv =>
  ⟨fun heq => cast (congrFun (congrFun heq x) w) hG,
   fun _ _ hGy => hGy ψ (ax.Ax2b ψ w (posOfGod ax hG hψ) v hv)⟩

theorem th2 {x : F.Entity} {w : F.World} (hG : G P x w) :
    mbox (mexiact fun y => G P y) w :=
  hG E (ax.Ax3 w) (G P) (th1 ax hG)

/-- The universal property is positive (upstream `PTop`). -/
theorem pTop (w : F.World) : P (fun _ => mtop) w :=
  ax.Ax4 E _ w ⟨ax.Ax3 w, fun _ _ _ _ _ => trivial⟩

/-- Seriality from `Ax2a`, `Ax3` and `Ax4` (upstream `Serial`). -/
theorem serial (w : F.World) : ∃ v, F.R w v :=
  Classical.byContradiction fun dead =>
    have all : ∀ ψ : F.Property, P ψ w := fun ψ =>
      ax.Ax4 E ψ w ⟨ax.Ax3 w, fun v hv => absurd ⟨v, hv⟩ dead⟩
    (ax.Ax2a (fun _ => mtop) w).2 ⟨all _, all _⟩

/-- `L` under `Ax1GenBoxTwo` (upstream `L_BoxTwo`). -/
theorem l_BoxTwo [Nonempty F.Entity] (h : Ax1GenBoxTwo P) (w : F.World) : P (G P) w :=
  Classical.byCases (p := ∃ ψ₁ ψ₂ : F.Property, P ψ₁ w ∧ P ψ₂ w ∧ ψ₁ ≠ ψ₂)
    (fun ⟨ψ₁, ψ₂, h1, h2, hne⟩ =>
      h P (G P) w ⟨⟨⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, fun _ hp => hp⟩, fun _ _ _ hp => hp⟩,
        fun _ _ _ _ => Iff.rfl⟩)
    (fun hno =>
      have one : ∀ φ : F.Property, P φ w → φ = (fun _ => mtop) := fun φ hφ =>
        Classical.byContradiction fun hne => hno ⟨φ, _, hφ, pTop ax w, hne⟩
      have Gw : ∀ x, G P x w := fun _ φ hφ => (one φ hφ).symm ▸ trivial
      (ax.Ax2a (G P) w).1.elim id fun hnG =>
        let a : F.Entity := Classical.ofNonempty
        have hh : (¬ G P a w) = True := congrFun (congrFun (one _ hnG) a) w
        absurd (Gw a) (cast hh.symm trivial))

omit ax in
private theorem topNeg : mnegpred (fun _ => (mtop : F.Prop')) = fun _ => mbot := by
  funext x v; simp [mnegpred, mtop, mbot]

private theorem notPosBot (w : F.World) : ¬ P (fun _ => mbot) w := fun hb =>
  (ax.Ax2a (fun _ => mtop) w).2 ⟨pTop ax w, topNeg ▸ hb⟩

omit ax in
private theorem neBot {φ : F.Property} {x : F.Entity} {w : F.World} (h : φ x w) :
    φ ≠ fun _ => mbot :=
  fun h' => cast (congrFun (congrFun h' x) w) h

/-- `L` gives `Th4`: possibly an actual God-like being. -/
private theorem diaG {w : F.World} (PG : P (G P) w) : mdia (mexiact fun x => G P x) w :=
  Classical.byContradiction fun hn =>
    notPosBot ax w (ax.Ax4 (G P) _ w ⟨PG, fun v hv z hz hG => hn ⟨v, hv, z, hz, hG⟩⟩)

/-- A God-like being at `u` sees an instance of every non-empty property: otherwise the
property is an essence of it (vacuously, by the non-emptiness clause), and necessary existence
would exemplify it at a successor (`serial`). -/
private theorem reach {g : F.Entity} {u : F.World} (hG : G P g u) (χ : F.Property)
    (ne : χ ≠ fun _ => mbot) : ∃ u₁, F.R u u₁ ∧ ∃ y, χ y u₁ :=
  Classical.byContradiction fun hn =>
    have Eg : E g u := hG E (ax.Ax3 u)
    have ess : Ess χ g u := fun _ _ v hv => ⟨ne, fun y _ hχ => (hn ⟨v, hv, y, hχ⟩).elim⟩
    let ⟨v, hv⟩ := serial ax u
    let ⟨y, _, hχ⟩ := Eg χ ess v hv
    hn ⟨v, hv, y, hχ⟩

/-- Every world-lifted proposition is constant. Neither `Ax1GenTwo` nor reflexivity is used. -/
theorem const [Nonempty F.Entity] (h : Ax1GenBoxTwo P) (q : F.Prop') (w v : F.World) (hw : q w) :
    q v :=
  Classical.byContradiction fun hv =>
    let a : F.Entity := Classical.ofNonempty
    let χ : F.Property := fun _ => q
    let χn : F.Property := fun _ => mneg q
    have ne₁ : χ ≠ fun _ => mbot := neBot (x := a) hw
    have ne₂ : χn ≠ fun _ => mbot := neBot (x := a) (φ := χn) hv
    let ⟨u, _, _, _, hG⟩ := diaG ax (l_BoxTwo ax h w)
    let ⟨u₁, r₁, _, hq₁⟩ := reach ax hG χn ne₂
    let ⟨u₂, r₂, _, hq₂⟩ := reach ax hG χ ne₁
    let ⟨_, _, hz₁⟩ := th2 ax hG u₁ r₁
    let ⟨_, _, hz₂⟩ := th2 ax hG u₂ r₂
    (Classical.em (q u)).elim
      (fun hu => hq₁ (hz₁ χ (ax.Ax2b χ u (posOfGod ax hG hu) u₁ r₁)))
      (fun hu => hz₂ χn (ax.Ax2b χn u (posOfGod ax hG hu) u₂ r₂) hq₂)

/-- Hence there is only one world. (Its proof applies `const` to "this is world `w`", a
nominal; `g_ex` and `mc` do not go through it.) This is what the hypotheses amount to: v5
derives the same single world for variant 3′ with a nominal and reflexivity (`OneWorld_abs`),
and `G_ex` and the collapse then follow almost at once. -/
theorem one_world [Nonempty F.Entity] (h : Ax1GenBoxTwo P) (w v : F.World) : w = v :=
  const ax h (fun u => w = u) w v rfl

/-- `G_ex` under `Ax1GenBoxTwo`, in K. -/
theorem g_ex [Nonempty F.Entity] (h : Ax1GenBoxTwo P) : G_ex P := fun w =>
  let ⟨v, _, hex⟩ := diaG ax (l_BoxTwo ax h w)
  const ax h _ v w hex

/-- Modal collapse under `Ax1GenBoxTwo`, in K. -/
theorem mc [Nonempty F.Entity] (h : Ax1GenBoxTwo P) : Scott.MC F := fun φ w hφ v _ =>
  const ax h φ w v hφ

end Derivations

/-! ## Non-vacuity: a one-world model of the hypotheses -/

/-- One world seeing itself, one individual actual there. -/
def oneWorld : Frame where
  World := Unit
  Entity := Unit
  R := fun _ _ => True
  existsAt := fun _ _ => True

def oneWorldP : oneWorld.Property → oneWorld.Prop' := fun φ w => φ () w

theorem oneWorld_axioms : Axioms oneWorldP where
  Ax2a := fun φ w => ⟨Classical.em (φ () w), fun ⟨h, hn⟩ => hn h⟩
  Ax2b := fun _ _ hφ _ _ => hφ
  Ax3 := fun () _ hEss () _ =>
    ⟨(), trivial, Classical.byContradiction fun hn =>
      (hEss (fun _ => mtop) trivial () trivial).1
        (funext fun () => funext fun () => propext ⟨hn, False.elim⟩)⟩
  Ax4 := fun _ _ () ⟨hφ, hinc⟩ => hinc () trivial () trivial hφ

theorem oneWorld_boxTwo : Ax1GenBoxTwo oneWorldP := fun _ _ () ⟨⟨⟨_, pos⟩, _⟩, cj⟩ =>
  (cj () trivial () trivial).2 fun ψ hψ => pos ψ hψ

/-- The hypotheses of `g_ex` and `mc` are jointly satisfiable (and the frame is K: nothing
beyond what the model has is assumed). -/
theorem axioms_satisfiable :
    ∃ (F : Frame) (P : F.Property → F.Prop'), Nonempty F.Entity ∧ Axioms P ∧ Ax1GenBoxTwo P :=
  ⟨oneWorld, oneWorldP, ⟨()⟩, oneWorld_axioms, oneWorld_boxTwo⟩

end PhilosophyPilot.GoedelV3Plain
