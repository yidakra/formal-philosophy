import Notes.ScottVariantHOMLinS4
import PhilosophyPilot.Scott

/-!
# Fidelity of `PhilosophyPilot.Scott` to `Notes.ScottVariantHOMLinS4`

Instantiating the parameterized frame with the upstream postulated constants, every retained
assumption and both targets are definitionally the upstream statements (each check below is
`Iff.rfl` or a direct use of the upstream axiom). Upstream modules `...inK` and `...inS4`
declare the same names and cannot be imported together, hence one bridge module per logic.
-/

namespace Bridge.ScottS4

open PhilosophyPilot

/-- The upstream signature (`i`, `e`, `R`, `existsAt` are global axioms there). -/
def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }

/-- Upstream's positivity predicate, as a parameter of the right type. -/
def pos : frame.Property → frame.Prop' := P

/-- Upstream's postulated nonemptiness is our hypothesis. -/
theorem nonempty : frame.Nonempty := ⟨iNonempty, eNonempty⟩

/-- Upstream's Scott axioms are exactly our hypothesis bundle. -/
theorem axioms : Scott.Axioms pos := ⟨A1, A2, A3, A4, A5⟩

/-- Our `G` is upstream's `G`. -/
theorem G_eq (x : e) : Scott.G pos x = G x := rfl

/-- Our target `T3` is upstream's `T3 : ⌊□(∃ᴱ x, G x)⌋` (anonymous `example`, line 44/45). -/
theorem T3_iff : Scott.T3 pos ↔ ⌊□(∃ᴱ x, G x)⌋ := Iff.rfl

/-- Our `MC` is upstream's `MC : ⌊φ →ᵐ □φ⌋` for all `φ`. -/
theorem MC_iff : Scott.MC frame ↔ ∀ φ : σ, ⌊φ →ᵐ □φ⌋ := Iff.rfl

/-- Upstream's postulated S4 frame conditions are our hypothesis `Frame.S4`. -/
theorem s4 : frame.S4 := ⟨Rrefl, Rtrans⟩

end Bridge.ScottS4
