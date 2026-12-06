import Notes.GoedelVariantHOML2
import PhilosophyPilot.GoedelV2

/-! # Fidelity of `PhilosophyPilot.GoedelV2` to `Notes.GoedelVariantHOML2` (S5, actualist) -/

namespace Bridge.GoedelV2

open PhilosophyPilot

def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }
def pos : frame.Property → frame.Prop' := P

theorem nonempty : frame.Nonempty := ⟨iNonempty, eNonempty⟩
theorem s5 : frame.S5 := ⟨Rrefl, Rsymm, Rtrans⟩
theorem axioms : GoedelV2.Axioms pos := ⟨Ax1, Ax2a, Ax2b, Ax3, Ax4, Ax1Gen⟩

theorem UniqueEss2_iff :
    GoedelV2.UniqueEss2 frame ↔ ∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋ := Iff.rfl

end Bridge.GoedelV2
