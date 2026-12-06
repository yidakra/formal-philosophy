import Notes.ScottVariantHOML
import PhilosophyPilot.Scott

/-! # Fidelity of `PhilosophyPilot.Scott` to `Notes.ScottVariantHOML` (S5, actualist) -/

namespace Bridge.ScottS5

open PhilosophyPilot

def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }
def pos : frame.Property → frame.Prop' := P

theorem nonempty : frame.Nonempty := ⟨iNonempty, eNonempty⟩
theorem s5 : frame.S5 := ⟨Rrefl, Rsymm, Rtrans⟩
theorem axioms : Scott.Axioms pos := ⟨A1, A2, A3, A4, A5⟩

theorem UniqueEss2_iff :
    Scott.UniqueEss2 frame ↔ ∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋ := Iff.rfl

/-- Our parameterized proof, instantiated, yields the upstream theorem `T3`. -/
theorem upstream_T3 : ⌊□(∃ᴱ x, G x)⌋ := Scott.T3_of_symm pos axioms Rsymm

end Bridge.ScottS5
