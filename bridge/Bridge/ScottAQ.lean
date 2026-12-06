import Notes.ScottVariantHOMLAndersonQuant
import PhilosophyPilot.ScottAQ

/-! # Fidelity of `PhilosophyPilot.ScottAQ` to `Notes.ScottVariantHOMLAndersonQuant` (S5, mixed quantifiers) -/

namespace Bridge.ScottAQ

open PhilosophyPilot

def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }
def pos : frame.Property → frame.Prop' := P

theorem nonempty : frame.Nonempty := ⟨iNonempty, eNonempty⟩
theorem s5 : frame.S5 := ⟨Rrefl, Rsymm, Rtrans⟩
theorem axioms : ScottAQ.Axioms pos := ⟨A1, A2, A3, A4, A5⟩

theorem UniqueEss2_iff :
    ScottAQ.UniqueEss2 frame ↔ ∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ =ᵐ ψ)⌋ := Iff.rfl

end Bridge.ScottAQ
