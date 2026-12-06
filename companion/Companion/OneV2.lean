import OpenQuestions.Ax1GenOneVariant2

/-! Proofs of the two `openproblem` examples of `OpenQuestions.Ax1GenOneVariant2` (arXiv:2609.36279v5,
ancillary files): `Ax1GenOne` gives `Ax1Gen` and `Ax1GenBox`. -/

namespace Companion.OneV2

/-- `Ax1GenOne` gives the full `Ax1Gen` in variant 2: an empty `Φ` stays empty at every successor by
`MC_One` (instance `¬ᵐ(∃ᵐ ψ, Φ ψ)`, a term of L), so `φ` holds of every actual being there and
`Ax4` from `PTop_One` gives `P φ`. -/
theorem One_gives_S : ∀ (Φ : (e → σ) → σ) (φ : e → σ), ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋ :=
  fun Φ φ w ⟨pos, cj⟩ =>
    if hex : (∃ᵐ ψ, Φ ψ) w then Ax1GenOne Φ φ w ⟨⟨hex, pos⟩, cj⟩
    else
      Ax4 (fun _ : e => ⊤ᵐ) φ w ⟨PTop_One w, fun v hv y hy _ =>
        (cj v hv y hy).2 fun ψ hψ =>
          (MC_One (¬ᵐ(∃ᵐ ψ, Φ ψ)) w hex v hv ⟨ψ, hψ⟩).elim⟩

theorem One_gives_Box : ∀ (Φ : (e → σ) → σ) (φ : e → σ),
    ⌊(PosProps Φ ∧ᵐ □(PosProps Φ) ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋ :=
  fun Φ φ w ⟨⟨pos, _⟩, cj⟩ => One_gives_S Φ φ w ⟨pos, cj⟩

end Companion.OneV2
