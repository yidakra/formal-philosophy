import PhilosophyPilot.HOML

/-!
# Scott's variant: `T3` needs more than S4

Source: `Notes.ScottVariantHOMLinK` and `Notes.ScottVariantHOMLinS4` (arXiv:2609.26806v3,
ancillary files), after Figure 13 of Benzmüller and Scott, *Notes on Gödel's and Scott's
variants of the ontological argument*, Monatsh. Math. 208 (2025) 569-611. There Nitpick reports
a countermodel to `T3 : ⌊□(∃ᴱ x, G x)⌋` (and to modal collapse `MC`) with one individual and
two worlds, in K and in S4; the Lean port records both as anonymous `example`s closed by
`sorry` (its `countermodel` tactic), i.e. without a checked witness.

Here the theory is a hypothesis bundle over an arbitrary frame (`PhilosophyPilot.HOML`), and:

* `T3_of_symm`: the axioms prove `T3` on every symmetric frame (logic KB). This re-proves,
  in the parameterized setting, the upstream `palomar/ScottT3.lean` probe.
* `twoWorld`: an explicit reflexive, transitive, non-symmetric frame with one individual and
  two worlds, and a positivity predicate, satisfying every retained assumption (`A1`-`A5`,
  nonemptiness, reflexivity, transitivity), at which `T3` and `MC` are false.
* `T3_not_derivable_S4`, `T3_not_derivable_K`: hence `T3` does not follow from Scott's axioms
  over S4 frames, nor over arbitrary (K) frames.

What this does and does not show: relative to the retained assumptions (`A1`-`A5` with the
definitions of `G`, `Ess`, `NE`, over S4 frames), the frame condition cannot be dropped to
S4. It does not show that symmetry is the weakest sufficient condition.
-/

namespace PhilosophyPilot.Scott

open PhilosophyPilot.HOML

variable {F : Frame} (P : F.Property → F.Prop')

/-- God-like (upstream `G x := ∀ᵐ φ, P φ →ᵐ φ x`). -/
def G (x : F.Entity) : F.Prop' :=
  mallposs fun φ : F.Property => mimp (P φ) (φ x)

/-- `φ` is an essence of `x` (upstream `Ess φ x := φ x ∧ᵐ ∀ᵐ ψ, ψ x →ᵐ □(∀ᴱ y, φ y →ᵐ ψ y)`). -/
def Ess (φ : F.Property) (x : F.Entity) : F.Prop' :=
  mand (φ x) (mallposs fun ψ : F.Property => mimp (ψ x) (mbox (mallact fun y => mimp (φ y) (ψ y))))

/-- Necessary existence (upstream `NE x := ∀ᵐ φ, Ess φ x →ᵐ □(∃ᴱ x, φ x)`). -/
def NE (x : F.Entity) : F.Prop' :=
  mallposs fun φ : F.Property => mimp (Ess φ x) (mbox (mexiact fun x => φ x))

/-- Scott's axioms, as in `Notes.ScottVariantHOMLinK` (identical in `...inS4`). -/
structure Axioms : Prop where
  A1 : ∀ φ : F.Property, valid (mequiv (mneg (P φ)) (P (mnegpred φ)))
  A2 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (mbox (mallact fun y => mimp (φ y) (ψ y)))) (P ψ))
  A3 : valid (P (G P))
  A4 : ∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))
  A5 : valid (P NE)

/-- Target `T3 : ⌊□(∃ᴱ x, G x)⌋`: necessarily, a God-like being exists. -/
def T3 : Prop := valid (mbox (mexiact fun x => G P x))

/-- Modal collapse `MC : ⌊φ →ᵐ □φ⌋`, for every proposition `φ`. It mentions no positivity, so
it is a property of the frame; the theory's axioms are what would force it. -/
def MC (F : Frame) : Prop := ∀ φ : F.Prop', valid (mimp φ (mbox φ))

/-! ## Sufficiency: symmetric frames -/

/-- On a symmetric frame Scott's axioms prove `T3` (the argument of upstream
`palomar/ScottT3.lean`, restated over `Frame`). Neither reflexivity nor transitivity is used. -/
theorem T3_of_symm (h : Axioms P) (hs : F.Symm) : T3 P := by
  -- a property exemplified by a God-like being is positive (from A1)
  have pos : ∀ {x : F.Entity} {ψ : F.Property} {w}, G P x w → ψ x w → P ψ w :=
    fun {x ψ w} hx hψ => Classical.byContradiction fun hn =>
      hx (mnegpred ψ) ((h.A1 ψ w).1 hn) hψ
  -- T1: a positive property is possibly exemplified (from A1, A2)
  have T1 : ∀ (φ : F.Property) w, P φ w → ∃ v, F.R w v ∧ ∃ x, F.existsAt x v ∧ φ x v :=
    fun φ w hφ => Classical.byContradiction fun hn =>
      (h.A1 φ w).2 (h.A2 φ (mnegpred φ) w ⟨hφ, fun v hv y hy hφy _ =>
        hn ⟨v, hv, y, hy, hφy⟩⟩) hφ
  -- T2: being God-like is an essence of a God-like being (from A1, A4)
  have T2 : ∀ x w, G P x w → Ess (G P) x w := fun x w hx =>
    ⟨hx, fun ψ hψ v hv y _ hGy => hGy ψ (h.A4 ψ w (pos hx hψ) v hv)⟩
  -- if a God-like being exists at w, one exists at every successor of w (from A5)
  have step : ∀ w, (∃ x, F.existsAt x w ∧ G P x w) →
      ∀ v, F.R w v → ∃ y, F.existsAt y v ∧ G P y v := fun w ⟨x, _, hx⟩ =>
    hx NE (h.A5 w) (G P) (T2 x w hx)
  intro w v hv
  have ⟨u, hwu, hex⟩ := T1 (G P) w (h.A3 w)
  exact step w (step u hex w (hs w u hwu)) v hv

/-! ## The countermodel: one individual, two worlds, S4 -/

/-- Worlds `false` (call it w₀) and `true` (w₁); w₀ sees itself and w₁, w₁ sees only itself.
One individual, actual at both worlds. -/
def twoWorld : Frame where
  World := Bool
  Entity := Unit
  R := fun w v => w = v ∨ (w = false ∧ v = true)
  existsAt := fun _ _ => True

/-- A property is positive (at every world) iff the individual has it at w₁. -/
def twoWorldP : twoWorld.Property → twoWorld.Prop' := fun φ _ => φ () true

theorem twoWorld_nonempty : twoWorld.Nonempty := ⟨⟨false⟩, ⟨()⟩⟩

theorem twoWorld_S4 : twoWorld.S4 := by
  refine ⟨fun x => Or.inl rfl, ?_⟩
  intro x y z ⟨hxy, hyz⟩
  simp only [twoWorld] at *
  cases x <;> cases y <;> cases z <;> simp_all

theorem twoWorld_not_symm : ¬ twoWorld.Symm := by
  intro h
  have := h false true (Or.inr ⟨rfl, rfl⟩)
  simp [twoWorld] at this

/-- Every world sees w₁. -/
theorem twoWorld_sees_w₁ (w : twoWorld.World) : twoWorld.R w true := by
  cases w
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl rfl

theorem twoWorld_axioms : Axioms twoWorldP where
  A1 := fun _ _ => Iff.rfl
  A2 := fun φ ψ w ⟨hφ, hinc⟩ => hinc true (twoWorld_sees_w₁ w) () trivial hφ
  A3 := fun _ φ hφ => hφ
  A4 := fun _ _ hφ _ _ => hφ
  A5 := fun _ φ hEss v hv => by
    -- w₁ sees only itself, so `v = w₁`; and an essence of the individual holds of it at w₁
    have hv' : v = true := by
      rcases hv with h | ⟨h, _⟩
      · exact h.symm
      · exact absurd h (by decide)
    exact ⟨(), trivial, hv' ▸ hEss.1⟩

/-- `T3` fails at w₀: the individual lacks at w₀ the positive property "being at w₁". -/
theorem twoWorld_not_T3 : ¬ T3 twoWorldP := by
  intro h
  have ⟨x, _, hG⟩ := h false false (Or.inl rfl)
  have h₀ : (false : Bool) = true := hG (fun _ w => w = true) rfl
  exact Bool.false_ne_true h₀

/-- Modal collapse fails at w₀ for the proposition "this is w₀". -/
theorem twoWorld_not_MC : ¬ MC twoWorld := by
  intro h
  have h₁ : (true : Bool) = false := h (fun w => w = false) false rfl true (Or.inr ⟨rfl, rfl⟩)
  exact Bool.noConfusion h₁

/-! ## Headline results -/

/-- Scott's axioms with the S4 frame conditions and nonemptiness are jointly satisfiable
(the retained assumptions are not vacuous). -/
theorem S4_axioms_satisfiable :
    ∃ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty ∧ F.S4 ∧ Axioms P :=
  ⟨twoWorld, twoWorldP, twoWorld_nonempty, twoWorld_S4, twoWorld_axioms⟩

/-- `T3` is not a consequence of Scott's axioms over S4 frames. -/
theorem T3_not_derivable_S4 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S4 → Axioms P → T3 P :=
  fun h => twoWorld_not_T3 (h twoWorld twoWorldP twoWorld_nonempty twoWorld_S4 twoWorld_axioms)

/-- `T3` is not a consequence of Scott's axioms over arbitrary frames (logic K). -/
theorem T3_not_derivable_K :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → Axioms P → T3 P :=
  fun h => T3_not_derivable_S4 fun F P hn _ ha => h F P hn ha

/-- Modal collapse is not a consequence of Scott's axioms over S4 frames. -/
theorem MC_not_derivable_S4 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S4 → Axioms P → MC F :=
  fun h => twoWorld_not_MC (h twoWorld twoWorldP twoWorld_nonempty twoWorld_S4 twoWorld_axioms)

/-! ## `UniqueEss2` in S5

Upstream `Notes.ScottVariantHOML` (S5) proves `UniqueEss1` (essences of `x` are necessarily
coextensive on actual individuals) and records a Nitpick countermodel to the stronger
`UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋` (Leibniz identity of the two properties). -/

/-- `UniqueEss2`: two essences of the same individual are necessarily identical. It mentions
no positivity, so, like `MC`, it is stated of the frame. -/
def UniqueEss2 (F : Frame) : Prop :=
  ∀ (φ ψ : F.Property) (x : F.Entity), valid (mimp (mand (Ess φ x) (Ess ψ x)) (mbox (mleibeq φ ψ)))

/-- Two worlds, each accessible only from itself (an equivalence relation, so S5); one
individual, actual at both. -/
def idWorlds : Frame := Frame.unitOver (· = ·)

/-- A property is positive at a world iff the individual has it there. -/
def idWorldsP : idWorlds.Property → idWorlds.Prop' := fun φ w => φ () w

theorem idWorlds_nonempty : idWorlds.Nonempty := ⟨⟨false⟩, ⟨()⟩⟩

theorem idWorlds_S5 : idWorlds.S5 :=
  ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ ⟨h₁, h₂⟩ => h₁.trans h₂⟩

theorem idWorlds_axioms : Axioms idWorldsP where
  A1 := fun _ _ => Iff.rfl
  A2 := fun _ _ w ⟨hφ, hinc⟩ => hinc w rfl () trivial hφ
  A3 := fun _ _ hφ => hφ
  A4 := fun _ _ hφ _ hv => hv ▸ hφ
  A5 := fun _ _ hEss _ hv => ⟨(), trivial, hv ▸ hEss.1⟩

/-- At w₀, "being anything" and "being at w₀" are both essences of the individual (they agree
on every world w₀ sees), but they differ at w₁, so they are not identical. -/
theorem idWorlds_not_UniqueEss2 : ¬ UniqueEss2 idWorlds := by
  intro h
  let φ : idWorlds.Property := fun _ _ => True
  let ψ : idWorlds.Property := fun _ v => v = false
  have hφ : Ess φ () false := ⟨trivial, fun χ hχ v hv y _ _ => by cases y; exact hv ▸ hχ⟩
  have hψ : Ess ψ () false := ⟨rfl, fun χ hχ v hv y _ _ => by cases y; exact hv ▸ hχ⟩
  have heq : ψ = φ := h φ ψ () false ⟨hφ, hψ⟩ false rfl (fun χ _ => χ = φ) rfl
  have h₁ : (true = false) = True := congrFun (congrFun heq ()) true
  exact Bool.noConfusion (cast h₁.symm trivial)

/-- Scott's axioms with the S5 frame conditions and nonemptiness are jointly satisfiable. -/
theorem S5_axioms_satisfiable :
    ∃ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty ∧ F.S5 ∧ Axioms P :=
  ⟨idWorlds, idWorldsP, idWorlds_nonempty, idWorlds_S5, idWorlds_axioms⟩

/-- `UniqueEss2` is not a consequence of Scott's axioms over S5 frames. -/
theorem UniqueEss2_not_derivable_S5 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 → Axioms P → UniqueEss2 F :=
  fun h => idWorlds_not_UniqueEss2 (h idWorlds idWorldsP idWorlds_nonempty idWorlds_S5 idWorlds_axioms)

/-- Modal collapse is not a consequence of Scott's axioms over arbitrary frames (logic K). -/
theorem MC_not_derivable_K :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → Axioms P → MC F :=
  fun h => MC_not_derivable_S4 fun F P hn _ ha => h F P hn ha

end PhilosophyPilot.Scott
