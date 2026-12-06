import PhilosophyPilot.Scott

/-!
# The Evil variant: `UniqueEss2` (primitive equality) fails in S5

Source: `Notes.EvilDerivable` (Figure 20 of [J75]; arXiv:2609.26806v3, ancillary files). The
negated counterparts of Scott's axioms (`A1`-`A5` about non-positive properties) prove the
necessary existence of an Evil-like being. The module proves `UniqueEss1` and records a Nitpick
countermodel to `UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ =ᵐ ψ)⌋`, stated with primitive
equality, as an anonymous `example` closed by `sorry`.

Witness: the S5 frame `Scott.idWorlds` with "positive" read as "not had by the individual at
this world", so that the non-positive properties are those of `Scott.idWorlds_axioms`.
-/

namespace PhilosophyPilot.Evil

open PhilosophyPilot.HOML
open PhilosophyPilot.Scott (idWorlds idWorlds_nonempty idWorlds_S5)

variable {F : Frame} (P : F.Property → F.Prop')

/-- An entity with every non-positive property (upstream `Evil x := ∀ᵐ φ, ¬ᵐ(P φ) →ᵐ φ x`). -/
def Evil (x : F.Entity) : F.Prop' := mallposs fun φ : F.Property => mimp (mneg (P φ)) (φ x)

/-- Essence, as in Scott's actualist variant. -/
abbrev Ess := @Scott.Ess F

/-- Necessary existence, actualist (upstream `E`). -/
abbrev E := @Scott.NE F

/-- The axioms of `Notes.EvilDerivable`, in source order (`A4` precedes `A3` there). -/
structure Axioms : Prop where
  A1 : ∀ φ : F.Property, valid (mequiv (mneg (P φ)) (P (mnegpred φ)))
  A2 : ∀ φ ψ : F.Property,
    valid (mimp (mand (mneg (P φ)) (mbox (mallact fun y => mimp (φ y) (ψ y)))) (mneg (P ψ)))
  A4 : valid (mneg (P (Evil P)))
  A3 : ∀ φ : F.Property, valid (mimp (mneg (P φ)) (mbox (mneg (P φ))))
  A5 : valid (mneg (P E))

/-- `UniqueEss2` with primitive equality of the two properties. -/
def UniqueEss2 (F : Frame) : Prop :=
  ∀ (φ ψ : F.Property) (x : F.Entity), valid (mimp (mand (Ess φ x) (Ess ψ x)) (mbox (mprimeq φ ψ)))

/-- A property is positive at a world iff the individual lacks it there. -/
def idWorldsP : idWorlds.Property → idWorlds.Prop' := fun φ w => ¬ φ () w

theorem idWorlds_axioms : Axioms idWorldsP where
  A1 := fun _ _ => Iff.rfl
  A2 := fun _ _ w ⟨hφ, hinc⟩ hψ => hφ fun h => hψ (hinc w rfl () trivial h)
  A4 := fun _ hn => hn fun _ hφ => Classical.byContradiction hφ
  A3 := fun _ _ hφ _ hv => hv ▸ hφ
  A5 := fun _ hn => hn fun _ hEss _ hv => ⟨(), trivial, hv ▸ hEss.1⟩

theorem idWorlds_not_UniqueEss2 : ¬ UniqueEss2 idWorlds := by
  intro h
  let φ : idWorlds.Property := fun _ _ => True
  let ψ : idWorlds.Property := fun _ v => v = false
  have hφ : Ess φ () false := ⟨trivial, fun χ hχ v hv y _ _ => by cases y; exact hv ▸ hχ⟩
  have hψ : Ess ψ () false := ⟨rfl, fun χ hχ v hv y _ _ => by cases y; exact hv ▸ hχ⟩
  have heq : φ = ψ := h φ ψ () false ⟨hφ, hψ⟩ false rfl
  have h₁ : True = (true = false) := congrFun (congrFun heq ()) true
  exact Bool.noConfusion (cast h₁ trivial)

theorem S5_axioms_satisfiable :
    ∃ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty ∧ F.S5 ∧ Axioms P :=
  ⟨idWorlds, idWorldsP, idWorlds_nonempty, idWorlds_S5, idWorlds_axioms⟩

/-- `UniqueEss2` is not a consequence of the Evil axioms over S5 frames. -/
theorem UniqueEss2_not_derivable_S5 :
    ¬ ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 → Axioms P → UniqueEss2 F :=
  fun h => idWorlds_not_UniqueEss2 (h idWorlds idWorldsP idWorlds_nonempty idWorlds_S5 idWorlds_axioms)

end PhilosophyPilot.Evil
