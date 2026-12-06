import PhilosophyPilot.Scott

/-!
# Scott's variant with possibilist quantifiers

Source: `Notes.ScottVariantHOMLposs` (S5) and `Notes.ScottVariantHOMLpossInS4`
(arXiv:2609.26806v3, ancillary files). They differ from the actualist theory
(`PhilosophyPilot.Scott`) in quantifying over all individuals, actual or not, in `A2`, `Ess`,
`NE` and `T3`. This is a separate theory version, so it is kept in its own namespace; `G` and
modal collapse `MC` do not involve individual quantifiers and are shared.

Results, as for the actualist theory: `T3` on symmetric frames; a checked countermodel to `T3`
and `MC` over S4 (the frame `Scott.twoWorld`), and to `UniqueEss2` over S5 (`Scott.idWorlds`).
In both witnesses every individual is actual everywhere, which is why the actualist witnesses
serve here too; the axioms are re-checked in their possibilist form.
-/

namespace PhilosophyPilot.ScottPoss

open PhilosophyPilot.HOML
open PhilosophyPilot.Scott (G MC twoWorld twoWorldP twoWorld_nonempty twoWorld_S4 twoWorld_sees_w₁
  idWorlds idWorldsP idWorlds_nonempty idWorlds_S5)

variable {F : Frame} (P : F.Property → F.Prop')

/-- Essence, possibilist (upstream `Ess φ x := φ x ∧ᵐ ∀ᵐ ψ, ψ x →ᵐ □(∀ᵐ y, φ y →ᵐ ψ y)`). -/
def Ess (φ : F.Property) (x : F.Entity) : F.Prop' :=
  mand (φ x) (mallposs fun ψ : F.Property => mimp (ψ x) (mbox (mallposs fun y => mimp (φ y) (ψ y))))

/-- Necessary existence, possibilist (upstream `NE x := ∀ᵐ φ, Ess φ x →ᵐ □(∃ᵐ x, φ x)`). -/
def NE (x : F.Entity) : F.Prop' :=
  mallposs fun φ : F.Property => mimp (Ess φ x) (mbox (mexiposs fun x => φ x))

/-- Scott's axioms with a possibilist `A2`, as in `Notes.ScottVariantHOMLposs(InS4)`. -/
structure Axioms : Prop where
  A1 : ∀ φ : F.Property, valid (mequiv (mneg (P φ)) (P (mnegpred φ)))
  A2 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (mbox (mallposs fun y => mimp (φ y) (ψ y)))) (P ψ))
  A3 : valid (P (G P))
  A4 : ∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))
  A5 : valid (P NE)

/-- Target `T3 : ⌊□(∃ᵐ x, G x)⌋`. -/
def T3 : Prop := valid (mbox (mexiposs fun x => G P x))

/-- `UniqueEss2` with the possibilist essence. -/
def UniqueEss2 (F : Frame) : Prop :=
  ∀ (φ ψ : F.Property) (x : F.Entity), valid (mimp (mand (Ess φ x) (Ess ψ x)) (mbox (mleibeq φ ψ)))

/-- On a symmetric frame the possibilist axioms prove `T3`. -/
theorem T3_of_symm (h : Axioms P) (hs : F.Symm) : T3 P := by
  have pos : ∀ {x : F.Entity} {ψ : F.Property} {w}, G P x w → ψ x w → P ψ w :=
    fun {x ψ w} hx hψ => Classical.byContradiction fun hn =>
      hx (mnegpred ψ) ((h.A1 ψ w).1 hn) hψ
  have T1 : ∀ (φ : F.Property) w, P φ w → ∃ v, F.R w v ∧ ∃ x, φ x v :=
    fun φ w hφ => Classical.byContradiction fun hn =>
      (h.A1 φ w).2 (h.A2 φ (mnegpred φ) w ⟨hφ, fun v hv y hφy _ => hn ⟨v, hv, y, hφy⟩⟩) hφ
  have T2 : ∀ x w, G P x w → Ess (G P) x w := fun x w hx =>
    ⟨hx, fun ψ hψ v hv y hGy => hGy ψ (h.A4 ψ w (pos hx hψ) v hv)⟩
  have step : ∀ w, (∃ x, G P x w) → ∀ v, F.R w v → ∃ y, G P y v := fun w ⟨x, hx⟩ =>
    hx NE (h.A5 w) (G P) (T2 x w hx)
  intro w v hv
  have ⟨u, hwu, hex⟩ := T1 (G P) w (h.A3 w)
  exact step w (step u hex w (hs w u hwu)) v hv

/-! ## S4: `T3` and `MC` fail on `Scott.twoWorld` -/

theorem twoWorld_axioms : Axioms twoWorldP where
  A1 := fun _ _ => Iff.rfl
  A2 := fun _ _ w ⟨hφ, hinc⟩ => hinc true (twoWorld_sees_w₁ w) () hφ
  A3 := fun _ _ hφ => hφ
  A4 := fun _ _ hφ _ _ => hφ
  A5 := fun _ _ hEss v hv => by
    have hv' : v = true := by
      rcases hv with h | ⟨h, _⟩
      · exact h.symm
      · exact absurd h (by decide)
    exact ⟨(), hv' ▸ hEss.1⟩

theorem twoWorld_not_T3 : ¬ T3 twoWorldP := by
  intro h
  have ⟨_, hG⟩ := h false false (Or.inl rfl)
  have h₀ : (false : Bool) = true := hG (fun _ w => w = true) rfl
  exact Bool.false_ne_true h₀

theorem T3_not_derivable_S4 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S4 → Axioms P → T3 P :=
  fun h => twoWorld_not_T3 (h twoWorld twoWorldP twoWorld_nonempty twoWorld_S4 twoWorld_axioms)

theorem MC_not_derivable_S4 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S4 → Axioms P → MC F :=
  fun h => Scott.twoWorld_not_MC (h twoWorld twoWorldP twoWorld_nonempty twoWorld_S4 twoWorld_axioms)

/-! ## S5: `UniqueEss2` fails on `Scott.idWorlds` -/

theorem idWorlds_axioms : Axioms idWorldsP where
  A1 := fun _ _ => Iff.rfl
  A2 := fun _ _ w ⟨hφ, hinc⟩ => hinc w rfl () hφ
  A3 := fun _ _ hφ => hφ
  A4 := fun _ _ hφ _ hv => hv ▸ hφ
  A5 := fun _ _ hEss _ hv => ⟨(), hv ▸ hEss.1⟩

theorem idWorlds_not_UniqueEss2 : ¬ UniqueEss2 idWorlds := by
  intro h
  let φ : idWorlds.Property := fun _ _ => True
  let ψ : idWorlds.Property := fun _ v => v = false
  have hφ : Ess φ () false := ⟨trivial, fun χ hχ v hv y _ => by cases y; exact hv ▸ hχ⟩
  have hψ : Ess ψ () false := ⟨rfl, fun χ hχ v hv y _ => by cases y; exact hv ▸ hχ⟩
  have heq : ψ = φ := h φ ψ () false ⟨hφ, hψ⟩ false rfl (fun χ _ => χ = φ) rfl
  have h₁ : (true = false) = True := congrFun (congrFun heq ()) true
  exact Bool.noConfusion (cast h₁.symm trivial)

theorem UniqueEss2_not_derivable_S5 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 → Axioms P → UniqueEss2 F :=
  fun h => idWorlds_not_UniqueEss2 (h idWorlds idWorldsP idWorlds_nonempty idWorlds_S5 idWorlds_axioms)

end PhilosophyPilot.ScottPoss
