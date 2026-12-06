import OpenQuestions.Ax1GenTwoVariant3PlainAndersonQuant

/-! Proof of the `openproblem` example of `OpenQuestions.Ax1GenTwoVariant3PlainAndersonQuant`
(`Ax1GenTwo` gives `Ax1Gen`), mixed setting (possibilist inclusion, actualist conjunction). -/

namespace Companion.TwoV3PlainAQ

theorem back {Φ : (e → σ) → σ} {w v : i} (hv : w 𝗿 v) (ψ : e → σ) (h : Φ ψ v) : Φ ψ w :=
  Classical.byContradiction fun hn => MC_Two (¬ᵐ Φ ψ) w hn v hv h

/-- "being actual", written in L without the bare `existsAt`. -/
def Act : e → σ := fun z => ∃ᴱ u, u =ᵐ z

/-- Being actual is positive: else, by `Ax2b`, its complement is positive at a successor
(`Serial`), where `Th5_Two` puts an actual God-like being, who would have to be non-actual. -/
theorem P_Act : ⌊P Act⌋ := fun w =>
  ((Ax2a Act w).1).elim id fun hn =>
    match Serial w with
    | ⟨v, hv⟩ => match Th5_Two w v hv with
      | ⟨x, hx, hG⟩ => absurd (⟨x, hx, rfl⟩ : Act x v) (hG (~ᵐAct) (Ax2b (~ᵐAct) w hn v hv))

theorem Ax1Gen_of_Two_hf : ∀ (Φ : (e → σ) → σ) (φ : e → σ),
    ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋ := fun Φ φ w ⟨pos, cj⟩ =>
  if two : TwoMembers Φ w then Ax1GenTwo Φ φ w ⟨⟨two, pos⟩, cj⟩
  else if hex : ∃ ψ, Φ ψ w then
    match hex with
    | ⟨ψ0, h0⟩ =>
      Ax4 (ψ0 ⬝ᵐ Act) φ w ⟨Ax1_of_Two ψ0 Act w ⟨pos ψ0 h0, P_Act w⟩,
        fun v hv y ⟨hy, ⟨u, hu, hue⟩⟩ => (cj v hv y (hue ▸ hu)).2 fun ψ hψ =>
          have heq : ψ = ψ0 := Classical.byContradiction fun hne => two ⟨ψ, ψ0, back hv ψ hψ, h0, hne⟩
          by subst heq; exact hy⟩
  else
    Ax4 Act φ w ⟨P_Act w, fun v hv y ⟨u, hu, hue⟩ => (cj v hv y (hue ▸ hu)).2 fun ψ hψ =>
      (hex ⟨ψ, back hv ψ hψ⟩).elim⟩

end Companion.TwoV3PlainAQ
