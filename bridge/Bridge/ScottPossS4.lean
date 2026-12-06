import Notes.ScottVariantHOMLpossInS4
import PhilosophyPilot.ScottPoss

/-! # Fidelity of `PhilosophyPilot.ScottPoss` to `Notes.ScottVariantHOMLpossInS4` (S4, possibilist) -/

namespace Bridge.ScottPossS4

open PhilosophyPilot

def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }
def pos : frame.Property → frame.Prop' := P

theorem nonempty : frame.Nonempty := ⟨iNonempty, eNonempty⟩
theorem axioms : ScottPoss.Axioms pos := ⟨A1, A2, A3, A4, A5⟩
theorem s4 : frame.S4 := ⟨Rrefl, Rtrans⟩

theorem G_eq (x : e) : Scott.G pos x = G x := rfl
theorem T3_iff : ScottPoss.T3 pos ↔ ⌊□(∃ᵐ x, G x)⌋ := Iff.rfl
theorem MC_iff : Scott.MC frame ↔ ∀ φ : σ, ⌊φ →ᵐ □φ⌋ := Iff.rfl

end Bridge.ScottPossS4
