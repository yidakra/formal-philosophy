import PhilosophyPilot.GoedelV3Plain

/-!
# Which hypotheses of `GoedelV3Plain.g_ex` are needed

`PhilosophyPilot.GoedelV3Plain.g_ex` derives `G_ex` from `Ax2a`, `Ax2b`, `Ax3`, `Ax4` and
`Ax1GenBoxTwo`, with a nonempty type of individuals, over arbitrary frames. The five frozen
targets `Targets.V3PlainGexWithout*` drop one hypothesis each. The answers below were found by
the benchmark solver (bench/necessity.json, run `necessity-r1`) and accepted by
`scripts/check_solution.py`. Not reviewed.

- Without `Ax2b`: `G_ex` still follows (`WithoutAx2b.solution`). The proof uses world-naming
  witnesses (`fun z s => z = y ∧ s = t`), so it is not hybrid-free in v5's sense.
- Without `Ax2a`, `Ax3`, `Ax4` or `Ax1GenBoxTwo`: a countermodel (`Without*.disproof`). Each
  shows the hypothesis necessary relative to the retained hypotheses only. The countermodels for
  `Ax3` and `Ax4` have a world where no individual actually exists, so `G_ex` (actualist) fails
  there trivially. Whether those two are needed when every world has an actual individual is
  not settled here.
-/

namespace PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx2a

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain

/-- The proposition of `Targets.V3PlainGexWithoutAx2a.statement` (checked equal there by `Iff.rfl`). -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), _root_.Nonempty F.Entity →
    (∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))) →
    valid (P E) →
    (∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (P ψ))) →
    Ax1GenBoxTwo P →
    G_ex P

def Fr : PhilosophyPilot.HOML.Frame where
  World := Unit
  Entity := Unit
  R := fun _ _ => True
  existsAt := fun _ _ => True

theorem disproof : ¬ statement := by
  intro h
  have key := h Fr (fun _ _ => True) ⟨()⟩
    (by intro φ w _ v _; trivial)
    (by intro w; trivial)
    (by intro φ ψ w _; trivial)
    (by intro Φ φ w _; trivial)
  obtain ⟨x, _, hx⟩ := key ()
  exact hx (fun _ _ => False) trivial

end PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx2a

namespace PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx2b

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain

/-- The proposition of `Targets.V3PlainGexWithoutAx2b.statement` (checked equal there by `Iff.rfl`). -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), _root_.Nonempty F.Entity →
    (∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))) →
    valid (P E) →
    (∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (P ψ))) →
    Ax1GenBoxTwo P →
    G_ex P

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain in
theorem core {F : Frame} (P : F.Property → F.Prop')
    (h2a : ∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ))))
    (h3 : valid (P E))
    (h4 : ∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (P ψ)))
    (h1 : Ax1GenBoxTwo P) : G_ex P := by
  have nb : ∀ (φ : F.Property) (w : F.World), P φ w → P (mnegpred φ) w → False := by
    intro φ w a b
    have h : (P φ w ∨ P (mnegpred φ) w) ∧ ¬ (P φ w ∧ P (mnegpred φ) w) := h2a φ w
    exact h.2 (And.intro a b)
  have deg : ∀ (φ : F.Property) (w : F.World), P φ w →
      (∀ ψ : F.Property, ∀ s, F.R w s → ∀ y, F.existsAt y s → φ y s → ψ y s) → False := by
    intro φ w hp hinc
    have hP : ∀ ψ : F.Property, P ψ w := by
      intro ψ
      have h : P φ w ∧ PhilosophyPilot.GoedelV2.PInc φ ψ w → P ψ w := h4 φ ψ w
      have hi : PhilosophyPilot.GoedelV2.PInc φ ψ w := by
        intro s hs y hy hφ
        exact hinc ψ s hs y hy hφ
      exact h (And.intro hp hi)
    exact nb E w (hP E) (hP (mnegpred E))
  have wit : ∀ v : F.World, ∃ t, F.R v t ∧ ∃ y, F.existsAt y t ∧ E y t := by
    intro v
    apply Classical.byContradiction
    intro hn
    apply deg E v (h3 v)
    intro ψ s hs y hy hE
    exact (hn ⟨s, hs, y, hy, hE⟩).elim
  have ser : ∀ v : F.World, ∃ t, F.R v t := by
    intro v
    obtain ⟨t, hr, _⟩ := wit v
    exact ⟨t, hr⟩
  have one : ∀ (t : F.World) (y : F.Entity), E y t → ∀ (y' : F.Entity) (u : F.World),
      F.R t u ∧ F.existsAt y' u := by
    intro t y hE y' u
    apply Classical.byContradiction
    intro hn
    obtain ⟨φ, hφ⟩ : ∃ φ : F.Property, ∀ z s, φ z s ↔ (z = y' ∧ s = u) :=
      ⟨fun z s => z = y' ∧ s = u, fun _ _ => Iff.rfl⟩
    have hEss : Ess φ y t := by
      intro ψ hψ s hs
      refine And.intro ?_ ?_
      · intro h
        have := congrFun (congrFun h y') u
        exact (Eq.mp this ((hφ y' u).2 ⟨rfl, rfl⟩) : False)
      · intro z hz hφz
        show ψ z s
        obtain ⟨hz', hsu⟩ := (hφ z s).1 hφz
        rw [hz'] at hz
        rw [hsu] at hs hz
        exact (hn (And.intro hs hz)).elim
    have hb : ∀ s, F.R t s → ∃ x, F.existsAt x s ∧ φ x s := hE φ hEss
    obtain ⟨s, hs⟩ := ser t
    obtain ⟨x, hx, hφx⟩ := hb s hs
    obtain ⟨hxy, hsu⟩ := (hφ x s).1 hφx
    rw [hxy] at hx
    rw [hsu] at hs hx
    exact hn (And.intro hs hx)
  have two : ∀ (t : F.World) (y : F.Entity), E y t → ∀ u : F.World, u = t := by
    intro t y hE u
    have h1' := one t y hE y u
    obtain ⟨φ, hφ⟩ : ∃ φ : F.Property, ∀ z s, φ z s ↔ (z = y ∧ s = t) :=
      ⟨fun z s => z = y ∧ s = t, fun _ _ => Iff.rfl⟩
    have hEss : Ess φ y t := by
      intro ψ hψ s hs
      refine And.intro ?_ ?_
      · intro h
        have := congrFun (congrFun h y) t
        exact (Eq.mp this ((hφ y t).2 ⟨rfl, rfl⟩) : False)
      · intro z hz hφz
        show ψ z s
        obtain ⟨hz', hst⟩ := (hφ z s).1 hφz
        rw [hz', hst]
        exact hψ
    have hb : ∀ s, F.R t s → ∃ x, F.existsAt x s ∧ φ x s := hE φ hEss
    obtain ⟨x, _, hx⟩ := hb u h1'.1
    exact ((hφ x u).1 hx).2
  intro w
  show ∃ x, F.existsAt x w ∧ G P x w
  obtain ⟨t, _, y, _, hE⟩ := wit w
  have hsub : ∀ u : F.World, u = w := fun u => (two t y hE u).trans (two t y hE w).symm
  have hex : ∀ y' : F.Entity, F.existsAt y' w := fun y' => (one t y hE y' w).2
  obtain ⟨φ0, hφ0⟩ : ∃ φ0 : F.Property, ∀ z s, φ0 z s ↔ ∀ ψ : F.Property, P ψ s → ψ z s :=
    ⟨fun z s => ∀ ψ : F.Property, P ψ s → ψ z s, fun _ _ => Iff.rfl⟩
  have hP0 : P φ0 w := by
    by_cases hcase : ∃ a b : F.Property, P a w ∧ P b w ∧ a ≠ b
    · have hprem : (((∃ a b : F.Property, P a w ∧ P b w ∧ a ≠ b) ∧
          (∀ φ : F.Property, P φ w → P φ w)) ∧
          (∀ s, F.R w s → ∀ φ : F.Property, P φ s → P φ s)) ∧
          (∀ s, F.R w s → ∀ z, F.existsAt z s →
            (φ0 z s ↔ ∀ ψ : F.Property, P ψ s → ψ z s)) :=
        And.intro (And.intro (And.intro hcase (fun _ h => h)) (fun _ _ _ h => h))
          (fun s _ z _ => hφ0 z s)
      exact h1 P φ0 w hprem
    · have heq : φ0 = E := by
        apply funext
        intro z
        apply funext
        intro s
        rw [hsub s]
        apply propext
        constructor
        · intro h
          exact (hφ0 z w).1 h E (h3 w)
        · intro hEz
          apply (hφ0 z w).2
          intro ψ hψ
          have : ψ = E := Classical.byContradiction fun hne => hcase ⟨ψ, E, hψ, h3 w, hne⟩
          rw [this]
          exact hEz
      rw [heq]
      exact h3 w
  have hne : ∃ x, φ0 x w := by
    apply Classical.byContradiction
    intro hn
    apply deg φ0 w hP0
    intro ψ s hs y hy hφ
    have e := hsub s
    rw [e] at hφ
    exact (hn ⟨y, hφ⟩).elim
  obtain ⟨x, hx⟩ := hne
  have hG : G P x w := fun ψ hψ => (hφ0 x w).1 hx ψ hψ
  exact ⟨x, hex x, hG⟩

theorem solution : statement := by
  unfold statement
  intro F P _ h2a h3 h4 h1
  exact core P h2a h3 h4 h1

end PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx2b

namespace PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx3

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain

/-- The proposition of `Targets.V3PlainGexWithoutAx3.statement` (checked equal there by `Iff.rfl`). -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), _root_.Nonempty F.Entity →
    (∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))) →
    (∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))) →
    (∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (P ψ))) →
    Ax1GenBoxTwo P →
    G_ex P

open PhilosophyPilot.HOML in
def Fr : Frame where
  World := Bool
  Entity := Unit
  R := fun _ v => v = true
  existsAt := fun _ w => w = true

open PhilosophyPilot.HOML in
def PP : Fr.Property → Fr.Prop' := fun φ _ => φ () true

open PhilosophyPilot.HOML in
theorem hAx2a : ∀ φ : Fr.Property, valid (mexclor (PP φ) (PP (mnegpred φ))) := by
  intro φ w
  show (φ () true ∨ ¬ φ () true) ∧ ¬ (φ () true ∧ ¬ φ () true)
  exact ⟨Classical.em _, fun h => h.2 h.1⟩

open PhilosophyPilot.HOML in
theorem hAx2b : ∀ φ : Fr.Property, valid (mimp (PP φ) (mbox (PP φ))) := by
  intro φ w
  show φ () true → ∀ v : Bool, v = true → φ () true
  exact fun h _ _ => h

open PhilosophyPilot.HOML in
theorem hAx4 : ∀ φ ψ : Fr.Property,
    valid (mimp (mand (PP φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (PP ψ)) := by
  intro φ ψ w
  show (φ () true ∧ ∀ v : Bool, v = true → ∀ x : Unit, v = true → (φ x v → ψ x v)) → ψ () true
  exact fun h => h.2 true rfl () rfl h.1

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain in
theorem hAx1 : Ax1GenBoxTwo PP := by
  intro Φ φ w h
  have hB : ∀ v : Bool, v = true → ∀ ψ : Fr.Property, Φ ψ v → ψ () true := h.1.2
  have hC : ∀ v : Bool, v = true → ∀ z : Unit, v = true →
      (φ z v ↔ ∀ ψ : Fr.Property, Φ ψ v → ψ z v) := h.2
  show φ () true
  apply (hC true rfl () rfl).2
  intro ψ hψ
  exact hB true rfl ψ hψ

theorem disproof : ¬ statement := by
  intro h
  unfold statement at h
  have h' := h Fr PP ⟨()⟩ hAx2a hAx2b hAx4 hAx1
  have h2 : PhilosophyPilot.HOML.mexiact
      (fun x => PhilosophyPilot.GoedelV3Plain.G PP x) false := h' false
  obtain ⟨x, hx, _⟩ := h2
  have hx' : false = true := hx
  cases hx'

end PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx3

namespace PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx4

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain

/-- The proposition of `Targets.V3PlainGexWithoutAx4.statement` (checked equal there by `Iff.rfl`). -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), _root_.Nonempty F.Entity →
    (∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))) →
    (∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))) →
    valid (P E) →
    Ax1GenBoxTwo P →
    G_ex P

def F0 : PhilosophyPilot.HOML.Frame :=
  { World := Unit, Entity := Unit, R := fun _ _ => False, existsAt := fun _ _ => False }

def P0 : F0.Property → F0.Prop' := fun φ _ => φ () ()

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain in
theorem ax2a0 : ∀ φ : F0.Property, valid (mexclor (P0 φ) (P0 (mnegpred φ))) := by
  intro φ w
  show (φ () () ∨ ¬ φ () ()) ∧ ¬ (φ () () ∧ ¬ φ () ())
  exact ⟨Classical.em _, fun h => h.2 h.1⟩

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain in
theorem ax2b0 : ∀ φ : F0.Property, valid (mimp (P0 φ) (mbox (P0 φ))) := by
  intro φ w _ v hv
  exact False.elim hv

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain in
theorem ax3_0 : valid (P0 E) := by
  intro w φ _ v hv
  exact False.elim hv

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain in
theorem ax1_0 : Ax1GenBoxTwo P0 := by
  intro Φ φ w h
  exfalso
  obtain ⟨⟨⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, hpos⟩, _⟩, _⟩ := h
  have a : ψ₁ () () := hpos ψ₁ h1
  have b : ψ₂ () () := hpos ψ₂ h2
  apply hne
  funext x w'
  cases x
  cases w'
  exact propext ⟨fun _ => b, fun _ => a⟩

theorem disproof : ¬ statement := by
  intro h
  have key : PhilosophyPilot.GoedelV3Plain.G_ex P0 :=
    h F0 P0 ⟨()⟩ ax2a0 ax2b0 ax3_0 ax1_0
  have k : ∃ x, F0.existsAt x () ∧ PhilosophyPilot.GoedelV3Plain.G P0 x () := key ()
  obtain ⟨x, hx, _⟩ := k
  exact hx

end PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx4

namespace PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx1GenBoxTwo

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain

/-- The proposition of `Targets.V3PlainGexWithoutAx1GenBoxTwo.statement` (checked equal there by `Iff.rfl`). -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), _root_.Nonempty F.Entity →
    (∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))) →
    (∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))) →
    valid (P E) →
    (∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (P ψ))) →
    G_ex P

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain

abbrev Fr : Frame where
  World := Unit
  Entity := Fin 3
  R := fun _ _ => True
  existsAt := fun _ _ => True

def PP (φ : Fr.Property) : Fr.Prop' := fun w =>
  (φ (0 : Fin 3) w ∧ φ (1 : Fin 3) w) ∨ (φ (0 : Fin 3) w ∧ φ (2 : Fin 3) w) ∨
  (φ (1 : Fin 3) w ∧ φ (2 : Fin 3) w)

theorem E_all (x : Fr.Entity) (w : Fr.World) : E (F := Fr) x w := by
  intro φ hess
  have h := hess (fun y _ => y = x) rfl
  have h2 := h w True.intro
  obtain ⟨hne, _⟩ := h2
  intro v _
  refine Classical.byContradiction fun hc => ?_
  apply hne
  funext y u
  cases u
  cases v
  apply propext
  exact ⟨fun h => (hc ⟨y, True.intro, h⟩).elim, fun h => (h : False).elim⟩

theorem ax2a : ∀ φ : Fr.Property, valid (mexclor (PP φ) (PP (mnegpred φ))) := by
  intro φ w
  by_cases a : φ (0 : Fin 3) w <;> by_cases b : φ (1 : Fin 3) w <;>
    by_cases c : φ (2 : Fin 3) w <;>
    simp [mexclor, mand, mor, mneg, PP, mnegpred, a, b, c] <;> grind

theorem ax2b : ∀ φ : Fr.Property, valid (mimp (PP φ) (mbox (PP φ))) := by
  intro φ w h v _
  cases v
  cases w
  exact h

theorem ax3 : valid (PP (E (F := Fr))) := by
  intro w
  exact Or.inl ⟨E_all _ w, E_all _ w⟩

theorem ax4 : ∀ φ ψ : Fr.Property,
    valid (mimp (mand (PP φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (PP ψ)) := by
  intro φ ψ w h
  obtain ⟨hp, hi⟩ := h
  have hi' : ∀ y : Fr.Entity, φ y w → ψ y w := fun y => hi w True.intro y True.intro
  rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨hi' _ a, hi' _ b⟩
  · exact Or.inr (Or.inl ⟨hi' _ a, hi' _ b⟩)
  · exact Or.inr (Or.inr ⟨hi' _ a, hi' _ b⟩)

theorem disproof : ¬ statement := by
  intro h
  unfold statement at h
  have hg := h Fr PP ⟨(0 : Fin 3)⟩ ax2a ax2b ax3 ax4
  obtain ⟨x, _, hx⟩ := hg ()
  have hmaj : PP (fun (y : Fr.Entity) (_ : Fr.World) => y ≠ x) () :=
    (by decide : ∀ z : Fin 3, ((0 : Fin 3) ≠ z ∧ (1 : Fin 3) ≠ z) ∨
      ((0 : Fin 3) ≠ z ∧ (2 : Fin 3) ≠ z) ∨ ((1 : Fin 3) ≠ z ∧ (2 : Fin 3) ≠ z)) x
  have := hx (fun (y : Fr.Entity) (_ : Fr.World) => y ≠ x) hmaj
  exact this rfl

end PhilosophyPilot.GoedelV3PlainNecessity.WithoutAx1GenBoxTwo
