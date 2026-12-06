import Notes.ScottVariantHOMLposs
import PhilosophyPilot.ScottPoss

/-! # Fidelity of `PhilosophyPilot.ScottPoss` to `Notes.ScottVariantHOMLposs` (S5, possibilist) -/

namespace Bridge.ScottPoss

open PhilosophyPilot

def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }
def pos : frame.Property → frame.Prop' := P

theorem nonempty : frame.Nonempty := ⟨iNonempty, eNonempty⟩
theorem axioms : ScottPoss.Axioms pos := ⟨A1, A2, A3, A4, A5⟩
theorem s5 : frame.S5 := ⟨Rrefl, Rsymm, Rtrans⟩
/-- Our parameterized proof, instantiated, yields the upstream theorem `T3`. -/
theorem upstream_T3 : ⌊□(∃ᵐ x, G x)⌋ := ScottPoss.T3_of_symm pos axioms Rsymm

theorem G_eq (x : e) : Scott.G pos x = G x := rfl
theorem T3_iff : ScottPoss.T3 pos ↔ ⌊□(∃ᵐ x, G x)⌋ := Iff.rfl
theorem MC_iff : Scott.MC frame ↔ ∀ φ : σ, ⌊φ →ᵐ □φ⌋ := Iff.rfl
theorem UniqueEss2_iff :
    ScottPoss.UniqueEss2 frame ↔ ∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋ := Iff.rfl

end Bridge.ScottPoss
