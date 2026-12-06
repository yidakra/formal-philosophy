import OpenQuestions.Ax1GenTwoVariant3Plain

/-! `G_ex` and modal collapse in variant 3' (`OpenQuestions.Ax1GenTwoVariant3Plain`) under
`Ax1GenBoxTwo` alone, taken as a hypothesis, in K and without a nominal. The module postulates
`Ax1GenTwo` globally; these proofs do not use it (`#print axioms`). v5 states `G_ex` here open
(Sect. sec:boxtwo). The `const` lemma adapts the method of Lindheim's check K7 (Zenodo
23795772) for `Ax1GenTwoVariant3`. See `Companion.BoxTwoParam` for the parameterized statement. -/

namespace Companion.BoxTwoV3Plain

theorem topNeg : (~ᵐ(fun _ : e => ⊤ᵐ)) = (fun _ : e => ⊥ᵐ) := by funext x v; simp

theorem nb (w : i) : ¬ P (fun _ : e => ⊥ᵐ) w := fun hb =>
  (Ax2a (fun _ : e => ⊤ᵐ) w).2 ⟨PTop w, topNeg ▸ hb⟩

theorem neBot {φ : e → σ} {x : e} {w : i} (h : φ x w) : φ ≠ (fun _ : e => ⊥ᵐ) :=
  fun h' => (congrFun (congrFun h' x) w ▸ h : ⊥ᵐ w)

theorem dia_G {w : i} (PG : P G w) : (◇(∃ᴱ x, G x)) w :=
  Classical.byContradiction fun hn =>
    nb w (Ax4 G _ w ⟨PG, fun v hv z hz hG => hn ⟨v, hv, z, hz, hG⟩⟩)

theorem reach {g : e} {u : i} (hG : G g u) (χ : e → σ) (ne : χ ≠ (fun _ : e => ⊥ᵐ)) :
    ∃ u1, u 𝗿 u1 ∧ ∃ y, χ y u1 :=
  Classical.byContradiction fun hn =>
    have Eg : E g u := hG E (Ax3 u)
    have ess : Ess χ g u := fun _ _ v hv =>
      ⟨ne, fun y _ hχ => (hn ⟨v, hv, y, hχ⟩).elim⟩
    let ⟨v, hv⟩ := Serial u
    let ⟨y, _, hχ⟩ := Eg χ ess v hv
    hn ⟨v, hv, y, hχ⟩

/-- Every lifted proposition is constant, from `Ax1GenBoxTwo` (through `L_BoxTwo`). -/
theorem const (h : Ax1GenBoxTwo) (q : σ) (w v : i) (hw : q w) : q v :=
  Classical.byContradiction fun hv =>
    let a : e := Classical.ofNonempty
    let χ : e → σ := fun _ => q
    let χn : e → σ := fun _ => ¬ᵐ q
    have ne1 : χ ≠ (fun _ => ⊥ᵐ) := @neBot χ a w hw
    have ne2 : χn ≠ (fun _ => ⊥ᵐ) := @neBot χn a v hv
    let ⟨u, _, g, _, hG⟩ := dia_G (L_BoxTwo h w)
    let ⟨u1, r1, _, hq1⟩ := reach hG χn ne2
    let ⟨u2, r2, _, hq2⟩ := reach hG χ ne1
    let ⟨_, _, hz1⟩ := Th2 g u hG u1 r1
    let ⟨_, _, hz2⟩ := Th2 g u hG u2 r2
    (Classical.em (q u)).elim
      (fun hu => hq1 (hz1 χ (Ax2b χ u (PosOfGod hG hu) u1 r1)))
      (fun hu => hz2 χn (Ax2b χn u (PosOfGod hG hu) u2 r2) hq2)

theorem G_ex_BoxTwo (h : Ax1GenBoxTwo) : ⌊∃ᴱ x, G x⌋ := fun w =>
  let ⟨v, _, hex⟩ := dia_G (L_BoxTwo h w)
  const h _ v w hex

theorem MC_BoxTwo (h : Ax1GenBoxTwo) (φ : σ) : ⌊φ →ᵐ □φ⌋ := fun w hφ v _ => const h φ w v hφ

end Companion.BoxTwoV3Plain
