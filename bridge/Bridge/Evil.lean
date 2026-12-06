import Notes.EvilDerivable
import PhilosophyPilot.Evil

/-! # Fidelity of `PhilosophyPilot.Evil` to `Notes.EvilDerivable` (S5) -/

namespace Bridge.Evil

open PhilosophyPilot

def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }
def pos : frame.Property → frame.Prop' := P

theorem nonempty : frame.Nonempty := ⟨iNonempty, eNonempty⟩
theorem s5 : frame.S5 := ⟨Rrefl, Rsymm, Rtrans⟩
theorem axioms : Evil.Axioms pos := ⟨A1, A2, A4, A3, A5⟩

theorem UniqueEss2_iff :
    Evil.UniqueEss2 frame ↔ ∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ =ᵐ ψ)⌋ := Iff.rfl

end Bridge.Evil
