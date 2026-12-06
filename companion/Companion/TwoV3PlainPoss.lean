import OpenQuestions.Ax1GenTwoVariant3PlainPoss

/-! Proof of the `openproblem` example of `OpenQuestions.Ax1GenTwoVariant3PlainPoss` (`Ax1GenTwo`
gives `Ax1Gen`), possibilist setting. -/

namespace Companion.TwoV3PlainPoss

/-- Membership in `Φ` at a successor implies membership at `w`: `MC_Two` at `¬ᵐ Φ ψ`. -/
theorem back {Φ : (e → σ) → σ} {w v : i} (hv : w 𝗿 v) (ψ : e → σ) (h : Φ ψ v) : Φ ψ w :=
  Classical.byContradiction fun hn => MC_Two (¬ᵐ Φ ψ) w hn v hv h

theorem Ax1Gen_of_Two_hf : ∀ (Φ : (e → σ) → σ) (φ : e → σ),
    ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋ := fun Φ φ w ⟨pos, cj⟩ =>
  if two : TwoMembers Φ w then Ax1GenTwo Φ φ w ⟨⟨two, pos⟩, cj⟩
  else if hex : ∃ ψ, Φ ψ w then
    match hex with
    | ⟨ψ0, h0⟩ =>
      Ax4 ψ0 φ w ⟨pos ψ0 h0, fun v hv y hy => (cj v hv y).2 fun ψ hψ =>
        have heq : ψ = ψ0 := Classical.byContradiction fun hne => two ⟨ψ, ψ0, back hv ψ hψ, h0, hne⟩
        by subst heq; exact hy⟩
  else
    Ax4 (fun _ : e => ⊤ᵐ) φ w ⟨PTop_Two w, fun v hv y _ => (cj v hv y).2 fun ψ hψ =>
      (hex ⟨ψ, back hv ψ hψ⟩).elim⟩

end Companion.TwoV3PlainPoss
