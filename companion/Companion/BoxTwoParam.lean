import OpenQuestions.Ax1GenTwoVariant3Plain
import PhilosophyPilot.GoedelV3Plain

/-! # Fidelity of `PhilosophyPilot.GoedelV3Plain` to `OpenQuestions.Ax1GenTwoVariant3Plain`

Instantiated at the upstream constants, the hypothesis bundle is the module's `Ax2a`, `Ax2b`,
`Ax3`, `Ax4`, `Ax1GenBoxTwo` is the module's definition and `G_ex` is `⌊∃ᴱ x, G x⌋`, each by
`Iff.rfl`. `upstream_G_ex` and `upstream_MC` then derive the upstream statements from the
parameterized theorems; their axioms show that `Ax1GenTwo` and `Ax1` are not used. -/

namespace Companion.BoxTwoParam

open PhilosophyPilot

def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }
def pos : frame.Property → frame.Prop' := P

theorem axioms : GoedelV3Plain.Axioms pos := ⟨Ax2a, Ax2b, Ax3, Ax4⟩

theorem boxTwo_iff : GoedelV3Plain.Ax1GenBoxTwo pos ↔ Ax1GenBoxTwo := Iff.rfl

theorem G_ex_iff : GoedelV3Plain.G_ex pos ↔ ⌊∃ᴱ x, G x⌋ := Iff.rfl

theorem MC_iff : Scott.MC frame ↔ ∀ φ : σ, ⌊φ →ᵐ □φ⌋ := Iff.rfl

instance : Nonempty frame.Entity := eNonempty

theorem upstream_G_ex (h : Ax1GenBoxTwo) : ⌊∃ᴱ x, G x⌋ :=
  G_ex_iff.1 (GoedelV3Plain.g_ex axioms (boxTwo_iff.2 h))

theorem upstream_MC (h : Ax1GenBoxTwo) (φ : σ) : ⌊φ →ᵐ □φ⌋ :=
  MC_iff.1 (GoedelV3Plain.mc axioms (boxTwo_iff.2 h)) φ

end Companion.BoxTwoParam
