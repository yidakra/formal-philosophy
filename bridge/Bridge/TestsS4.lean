import Notes.TestsHOMLinS4
import PhilosophyPilot.BaseTests

/-! # Fidelity of `PhilosophyPilot.BaseTests` to `Notes.TestsHOMLinS4`

Each refuted `example` of the upstream module, with its implicit variables made explicit, is
definitionally the corresponding statement of `BaseTests` at the upstream frame. -/

namespace Bridge.TestsS4

open PhilosophyPilot

def frame : HOML.Frame := { World := i, Entity := e, R := R, existsAt := existsAt }

theorem nonempty : frame.Nonempty := ⟨iNonempty, eNonempty⟩
theorem s4 : frame.S4 := ⟨Rrefl, Rtrans⟩

theorem BarcanAct_iff : BaseTests.BarcanAct frame ↔ ∀ P : e → σ, ⌊(∀ᴱ x, □(P x)) →ᵐ □(∀ᴱ x, P x)⌋ := Iff.rfl
theorem ConvBarcanAct_iff : BaseTests.ConvBarcanAct frame ↔ ∀ P : e → σ, ⌊□(∀ᴱ x, P x) →ᵐ (∀ᴱ x, □(P x))⌋ := Iff.rfl
theorem ExImActualist1_iff : BaseTests.ExImActualist1 frame ↔ ⌊∃ᴱ (x : e), x =ᵐ x⌋ := Iff.rfl
theorem ExImActualist2_iff : BaseTests.ExImActualist2 frame ↔ ⌊∃ᴱ (x : e), x ≡ᵐ x⌋ := Iff.rfl
theorem ExImActualist3_iff : BaseTests.ExImActualist3 frame ↔ ∀ t : e, ⌊∃ᴱ (x : e), x =ᵐ t⌋ := Iff.rfl
theorem ExImActualist_iff : BaseTests.ExImActualist frame ↔ ⌊∃ᴱ (_ : e), ⊤ᵐ⌋ := Iff.rfl
theorem EQBoolExt2_iff : BaseTests.EQBoolExt2 frame ↔ ∀ φ ψ : σ, ⌊(φ ↔ᵐ ψ) →ᵐ (φ =ᵐ ψ)⌋ := Iff.rfl
theorem ModalCollapse_iff : BaseTests.ModalCollapse frame ↔ ⌊∀ᵐ (f : σ), f →ᵐ □f⌋ := Iff.rfl
theorem EmptyProperty4_iff :
    BaseTests.EmptyProperty4 frame ↔ ∀ P : e → σ, ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ → ⌊∃ᵐ x, P x⌋ := Iff.rfl
theorem EmptyProperty5_iff :
    BaseTests.EmptyProperty5 frame ↔ ∀ P : e → σ, ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ → ⌊∃ᴱ x, P x⌋ := Iff.rfl
theorem axB_iff : BaseTests.axB frame ↔ ∀ φ : σ, ⌊φ →ᵐ □◇φ⌋ := Iff.rfl
theorem ax5_iff : BaseTests.ax5 frame ↔ ∀ φ : σ, ⌊◇φ →ᵐ □◇φ⌋ := Iff.rfl

end Bridge.TestsS4
