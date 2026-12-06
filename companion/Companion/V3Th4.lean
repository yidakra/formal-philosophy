import OpenQuestions.Ax1GenTwoVariant3Th4

/-! Re-proof, in `OpenQuestions.Ax1GenTwoVariant3Th4`, of Lindheim's check K8 (Zenodo 23795772):
every lifted proposition is constant, hence `G_ex` without the side condition (dagger). Uses the
module's postulate `Th4`. Reproduction, not a new result. -/

namespace Companion.V3Th4

theorem topEq : (~ᵐ(fun _ : e => ⊥ᵐ)) = (fun _ : e => ⊤ᵐ) := by funext x v; simp
theorem neBot {φ : e → σ} {x : e} {w : i} (h : φ x w) : φ ≠ (fun _ : e => ⊥ᵐ) :=
  fun h' => (congrFun (congrFun h' x) w ▸ h : ⊥ᵐ w)
theorem top_of {φ : e → σ} {w : i} (hφ : P φ w) (ne : φ ≠ (fun _ : e => ⊥ᵐ)) :
    P (fun _ : e => ⊤ᵐ) w :=
  Ax4 φ _ w ⟨hφ, fun _ _ => ⟨ne, fun _ _ _ => trivial⟩⟩
theorem dia_G {w : i} (PG : P G w) (nb : ¬ P (fun _ : e => ⊥ᵐ) w) : (◇(∃ᴱ x, G x)) w :=
  Classical.byContradiction fun hn =>
    have Gne : G ≠ (fun _ : e => ⊥ᵐ) := fun h => nb (h ▸ PG)
    nb (Ax4 G _ w ⟨PG, fun v hv => ⟨Gne, fun z hz hG => hn ⟨v, hv, z, hz, hG⟩⟩⟩)
theorem reach {g : e} {u : i} (hG : G g u) (χ : e → σ) (ne : χ ≠ (fun _ : e => ⊥ᵐ)) :
    ∃ u1, u 𝗿 u1 ∧ ∃ y, χ y u1 :=
  Classical.byContradiction fun hn =>
    have ess : Ess χ g u := fun _ _ v hv => ⟨ne, fun y _ hχ => (hn ⟨v, hv, y, hχ⟩).elim⟩
    let ⟨v, hv⟩ := Serial u
    let ⟨y, _, hχ⟩ := (hG E (Ax3 u)) χ ess v hv
    hn ⟨v, hv, y, hχ⟩
theorem const (q : σ) (w v : i) (hw : q w) : q v :=
  Classical.byContradiction fun hv =>
    let a : e := Classical.ofNonempty
    let χ : e → σ := fun _ => q
    let χn : e → σ := fun _ => ¬ᵐ q
    have ne1 : χ ≠ (fun _ => ⊥ᵐ) := @neBot χ a w hw
    have ne2 : χn ≠ (fun _ => ⊥ᵐ) := @neBot χn a v hv
    have top : P (fun _ : e => ⊤ᵐ) w :=
      ((Ax2a χ w).1).elim (fun h => top_of h ne1) (fun h => top_of h ne2)
    have nb : ¬ P (fun _ : e => ⊥ᵐ) w := fun hb => (Ax2a _ w).2 ⟨hb, topEq ▸ top⟩
    have PG : P G w := Classical.byCases (p := TwoMembers P w) (fun two => Ax1GenTwo P G w ⟨⟨two, fun _ h => h⟩, fun _ _ _ _ => Iff.rfl⟩) (fun two => ((Ax2a χ w).1).elim (fun h => (two ⟨_, χ, top, h, fun h' => hv (Eq.mp (congrFun (congrFun h' a) v) trivial)⟩).elim) (fun h => (two ⟨_, ~ᵐχ, top, h, fun h' => Eq.mp (congrFun (congrFun h' a) w) trivial hw⟩).elim))
    let ⟨u, _, g, _, hG⟩ := dia_G PG nb
    let ⟨u1, r1, _, hq1⟩ := reach hG χn ne2
    let ⟨u2, r2, _, hq2⟩ := reach hG χ ne1
    let ⟨_, _, hz1⟩ := Th2 g u hG u1 r1
    let ⟨_, _, hz2⟩ := Th2 g u hG u2 r2
    (Classical.em (q u)).elim
      (fun hu => hq1 (hz1 χ (Ax2b χ u (PosOfGod hG hu) u1 r1)))
      (fun hu => hz2 χn (Ax2b χn u (PosOfGod hG hu) u2 r2) hq2)

/-- The separating sentence of Example 21 (statement of `probe_atomicity`), with witness `⊤ᵐ`. -/
theorem separating :
    ⌊∃ᵐ (p : σ), (((p ≠ᵐ ⊥ᵐ) ∧ᵐ ¬ᵐ((p ∧ᵐ (∃ᵐ (q : σ), ¬ᵐq ∧ᵐ ((q ∧ᵐ p) ≠ᵐ ⊥ᵐ))) ≠ᵐ ⊥ᵐ)) ∧ᵐ p)⌋ :=
  fun w => ⟨⊤ᵐ, ⟨fun h => (congrFun h w ▸ trivial : ⊥ᵐ w),
    fun hne => hne (funext fun u => propext ⟨fun ⟨_, q, hq, hqne⟩ =>
      hqne (funext fun u' => propext ⟨fun ⟨hqu', _⟩ => hq (const q u' u hqu'), False.elim⟩),
      False.elim⟩)⟩, trivial⟩

/-- `G_ex_Two_hybrid`'s statement, without (dagger) and without nominals. -/
theorem G_ex_no_dagger : ⌊∃ᴱ x, G x⌋ := fun w =>
  let ⟨v, _, hex⟩ := Th4 w
  const _ v w hex
end Companion.V3Th4
