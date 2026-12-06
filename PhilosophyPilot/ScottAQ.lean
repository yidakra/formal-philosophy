import PhilosophyPilot.ScottPoss

/-!
# Scott's variant with mixed quantifiers: `UniqueEss2` (primitive equality) fails in S5

Source: `Notes.ScottVariantHOMLAndersonQuant` (Figure 15 of [J75]; arXiv:2609.26806v3,
ancillary files). `A2` and essence quantify over all individuals (as in the possibilist version
`PhilosophyPilot.ScottPoss`), necessary existence `NE` over actual ones (as in the actualist
version). The module proves `UniqueEss1` and records a Nitpick countermodel to
`UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ =ᵐ ψ)⌋`, stated with primitive equality, as an
anonymous `example` closed by `sorry`. Witness: `Scott.idWorlds`, as for the other two versions.
-/

namespace PhilosophyPilot.ScottAQ

open PhilosophyPilot.HOML
open PhilosophyPilot.Scott (G idWorlds idWorldsP idWorlds_nonempty idWorlds_S5)

variable {F : Frame} (P : F.Property → F.Prop')

/-- Essence, possibilist inside (upstream `Ess`; the same as `ScottPoss.Ess`). -/
abbrev Ess := @ScottPoss.Ess F

/-- Necessary existence with the actualist quantifier (upstream `NE`). -/
def NE (x : F.Entity) : F.Prop' :=
  mallposs fun φ : F.Property => mimp (Ess φ x) (mbox (mexiact fun x => φ x))

/-- The axioms of `Notes.ScottVariantHOMLAndersonQuant`. -/
structure Axioms : Prop where
  A1 : ∀ φ : F.Property, valid (mequiv (mneg (P φ)) (P (mnegpred φ)))
  A2 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (mbox (mallposs fun y => mimp (φ y) (ψ y)))) (P ψ))
  A3 : valid (P (G P))
  A4 : ∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))
  A5 : valid (P NE)

/-- `UniqueEss2` with primitive equality of the two properties. -/
def UniqueEss2 (F : Frame) : Prop :=
  ∀ (φ ψ : F.Property) (x : F.Entity), valid (mimp (mand (Ess φ x) (Ess ψ x)) (mbox (mprimeq φ ψ)))

theorem idWorlds_axioms : Axioms idWorldsP where
  A1 := fun _ _ => Iff.rfl
  A2 := fun _ _ w ⟨hφ, hinc⟩ => hinc w rfl () hφ
  A3 := fun _ _ hφ => hφ
  A4 := fun _ _ hφ _ hv => hv ▸ hφ
  A5 := fun _ _ hEss _ hv => ⟨(), trivial, hv ▸ hEss.1⟩

theorem idWorlds_not_UniqueEss2 : ¬ UniqueEss2 idWorlds := by
  intro h
  let φ : idWorlds.Property := fun _ _ => True
  let ψ : idWorlds.Property := fun _ v => v = false
  have hφ : Ess φ () false := ⟨trivial, fun χ hχ v hv y _ => by cases y; exact hv ▸ hχ⟩
  have hψ : Ess ψ () false := ⟨rfl, fun χ hχ v hv y _ => by cases y; exact hv ▸ hχ⟩
  have heq : φ = ψ := h φ ψ () false ⟨hφ, hψ⟩ false rfl
  have h₁ : True = (true = false) := congrFun (congrFun heq ()) true
  exact Bool.noConfusion (cast h₁ trivial)

theorem S5_axioms_satisfiable :
    ∃ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty ∧ F.S5 ∧ Axioms P :=
  ⟨idWorlds, idWorldsP, idWorlds_nonempty, idWorlds_S5, idWorlds_axioms⟩

/-- `UniqueEss2` is not a consequence of the mixed-quantifier Scott axioms over S5 frames. -/
theorem UniqueEss2_not_derivable_S5 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 → Axioms P → UniqueEss2 F :=
  fun h => idWorlds_not_UniqueEss2 (h idWorlds idWorldsP idWorlds_nonempty idWorlds_S5 idWorlds_axioms)

end PhilosophyPilot.ScottAQ
