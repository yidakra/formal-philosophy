import PhilosophyPilot.Scott

/-!
# Countermodels for the base-logic tests

Source: `Notes.TestsHOML` (S5) and `Notes.TestsHOMLinS4` (arXiv:2609.26806v3, ancillary files),
after Figure 4 of the Notes. Each statement below is one the source closes with Nitpick's
"countermodel found" (an anonymous `example ... := by countermodel`, i.e. `sorry`). No theory
axioms are involved: each is a statement about the embedding over a class of frames, universal
in the module's variables (`P : e → σ`, `φ ψ : σ`, `t : e`).

Each refutation exhibits a nonempty S5 frame and values for the variables. Since every S5 frame
is an S4 frame, the S4 refutations follow (`not_S4_of_not_S5`); `axB` and `ax5`, valid in S5,
are refuted on the non-symmetric S4 frame `Scott.twoWorld`.
-/

namespace PhilosophyPilot.BaseTests

open PhilosophyPilot.HOML

/-! ## The statements (upstream names) -/

def BarcanAct (F : Frame) : Prop :=
  ∀ P : F.Property, valid (mimp (mallact fun x => mbox (P x)) (mbox (mallact fun x => P x)))
def ConvBarcanAct (F : Frame) : Prop :=
  ∀ P : F.Property, valid (mimp (mbox (mallact fun x => P x)) (mallact fun x => mbox (P x)))
def ExImActualist1 (F : Frame) : Prop := valid (mexiact fun x : F.Entity => mprimeq x x)
def ExImActualist2 (F : Frame) : Prop := valid (mexiact fun x : F.Entity => mleibeq x x)
def ExImActualist3 (F : Frame) : Prop := ∀ t : F.Entity, valid (mexiact fun x => mprimeq x t)
def ExImActualist (F : Frame) : Prop := valid (mexiact fun _ : F.Entity => mtop)
def EQBoolExt2 (F : Frame) : Prop :=
  ∀ φ ψ : F.Prop', valid (mimp (mequiv φ ψ) (mprimeq φ ψ))
def ModalCollapse (F : Frame) : Prop := valid (mallposs fun f : F.Prop' => mimp f (mbox f))
def EmptyProperty4 (F : Frame) : Prop :=
  ∀ P : F.Property, valid (F := F) (mprimneg P (fun _ => (mbot : F.Prop'))) → valid (mexiposs fun x => P x)
def EmptyProperty5 (F : Frame) : Prop :=
  ∀ P : F.Property, valid (F := F) (mprimneg P (fun _ => (mbot : F.Prop'))) → valid (mexiact fun x => P x)
def axB (F : Frame) : Prop := ∀ φ : F.Prop', valid (mimp φ (mbox (mdia φ)))
def ax5 (F : Frame) : Prop := ∀ φ : F.Prop', valid (mimp (mdia φ) (mbox (mdia φ)))

/-- Refuted over S5 frames, hence over S4 frames. -/
theorem not_S4_of_not_S5 {Q : Frame → Prop} (h : ¬ ∀ F : Frame, F.Nonempty → F.S5 → Q F) :
    ¬ ∀ F : Frame, F.Nonempty → F.S4 → Q F :=
  fun hS4 => h fun F hn ⟨hr, _, ht⟩ => hS4 F hn ⟨hr, ht⟩

/-! ## Witness frames -/

/-- Two worlds, each seeing both (S5); one individual, actual where `ex` holds. -/
def univ2 (ex : Bool → Prop) : Frame where
  World := Bool
  Entity := Unit
  R := fun _ _ => True
  existsAt := fun _ w => ex w

theorem univ2_S5 (ex : Bool → Prop) : (univ2 ex).S5 :=
  ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩

theorem univ2_nonempty (ex : Bool → Prop) : (univ2 ex).Nonempty := ⟨⟨false⟩, ⟨()⟩⟩

/-! ## Refutations over S5 -/

/-- The individual is actual only at w₁, where it lacks `P`; at w₀ the antecedent is vacuous. -/
theorem BarcanAct_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → BarcanAct F := by
  intro h
  let F := univ2 (fun w => w = true)
  have := h F (univ2_nonempty _) (univ2_S5 _) (fun _ _ => False) false
    (fun _ (hx : false = true) => Bool.noConfusion hx) true trivial () rfl
  exact this

/-- The individual is actual only at w₀ and has `P` only there. -/
theorem ConvBarcanAct_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → ConvBarcanAct F := by
  intro h
  let F := univ2 (fun w => w = false)
  have := h F (univ2_nonempty _) (univ2_S5 _) (fun _ w => w = false) false
    (fun _ _ x hx => hx) () rfl true trivial
  exact Bool.noConfusion this

/-- Empty actual domains (the type of individuals is nonempty, the domain at each world is not). -/
theorem ExImActualist1_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → ExImActualist1 F :=
  fun h => let ⟨_, hx, _⟩ := h (univ2 fun _ => False) (univ2_nonempty _) (univ2_S5 _) false; hx

theorem ExImActualist2_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → ExImActualist2 F :=
  fun h => let ⟨_, hx, _⟩ := h (univ2 fun _ => False) (univ2_nonempty _) (univ2_S5 _) false; hx

theorem ExImActualist3_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → ExImActualist3 F :=
  fun h => let ⟨_, hx, _⟩ := h (univ2 fun _ => False) (univ2_nonempty _) (univ2_S5 _) () false; hx

theorem ExImActualist_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → ExImActualist F :=
  fun h => let ⟨_, hx, _⟩ := h (univ2 fun _ => False) (univ2_nonempty _) (univ2_S5 _) false; hx

/-- "This is w₀" and "true" are equivalent at w₀ but are different propositions. -/
theorem EQBoolExt2_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → EQBoolExt2 F := by
  intro h
  let F := univ2 (fun _ => True)
  have heq : (fun w : Bool => w = false) = (fun _ => True) :=
    h F (univ2_nonempty _) (univ2_S5 _) (fun w => w = false) (fun _ => True) false
      ⟨fun _ => trivial, fun _ => rfl⟩
  have h₁ : (true = false) = True := congrFun heq true
  exact Bool.noConfusion (cast h₁.symm trivial)

/-- "This is w₀" is true at w₀ and not necessary there. -/
theorem ModalCollapse_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → ModalCollapse F := by
  intro h
  have := h (univ2 fun _ => True) (univ2_nonempty _) (univ2_S5 _) false
    (fun w : Bool => w = false) rfl true trivial
  exact Bool.noConfusion this

/-- `P` holds of the individual only at w₀: `P` is not the empty property, yet at w₁ nothing
has it. -/
theorem EmptyProperty4_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → EmptyProperty4 F := by
  intro h
  let F := univ2 (fun _ => True)
  let P : F.Property := fun _ w => w = false
  have hne : valid (F := F) (mprimneg P (fun _ => (mbot : F.Prop'))) := fun _ hP =>
    cast (congrFun (congrFun hP ()) false : (false = false) = False) rfl
  have ⟨_, hx⟩ := h F (univ2_nonempty _) (univ2_S5 _) P hne true
  exact Bool.noConfusion hx

theorem EmptyProperty5_fails_S5 : ¬ ∀ F : Frame, F.Nonempty → F.S5 → EmptyProperty5 F := by
  intro h
  let F := univ2 (fun _ => True)
  let P : F.Property := fun _ w => w = false
  have hne : valid (F := F) (mprimneg P (fun _ => (mbot : F.Prop'))) := fun _ hP =>
    cast (congrFun (congrFun hP ()) false : (false = false) = False) rfl
  have ⟨_, _, hx⟩ := h F (univ2_nonempty _) (univ2_S5 _) P hne true
  exact Bool.noConfusion hx

/-! ## Refutations over S4 -/

theorem BarcanAct_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → BarcanAct F :=
  not_S4_of_not_S5 BarcanAct_fails_S5
theorem ConvBarcanAct_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → ConvBarcanAct F :=
  not_S4_of_not_S5 ConvBarcanAct_fails_S5
theorem ExImActualist1_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → ExImActualist1 F :=
  not_S4_of_not_S5 ExImActualist1_fails_S5
theorem ExImActualist2_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → ExImActualist2 F :=
  not_S4_of_not_S5 ExImActualist2_fails_S5
theorem ExImActualist3_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → ExImActualist3 F :=
  not_S4_of_not_S5 ExImActualist3_fails_S5
theorem ExImActualist_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → ExImActualist F :=
  not_S4_of_not_S5 ExImActualist_fails_S5
theorem EQBoolExt2_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → EQBoolExt2 F :=
  not_S4_of_not_S5 EQBoolExt2_fails_S5
theorem ModalCollapse_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → ModalCollapse F :=
  not_S4_of_not_S5 ModalCollapse_fails_S5
theorem EmptyProperty4_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → EmptyProperty4 F :=
  not_S4_of_not_S5 EmptyProperty4_fails_S5
theorem EmptyProperty5_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → EmptyProperty5 F :=
  not_S4_of_not_S5 EmptyProperty5_fails_S5

/-- On `Scott.twoWorld`, w₁ cannot see w₀, so "this is w₀" is not possible at w₁. -/
theorem axB_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → axB F := by
  intro h
  have ⟨v, hv, hφ⟩ := h Scott.twoWorld Scott.twoWorld_nonempty Scott.twoWorld_S4
    (fun w => w = false) false rfl true (Or.inr ⟨rfl, rfl⟩)
  rcases hv with h₁ | ⟨h₁, _⟩
  · exact Bool.noConfusion (h₁.trans hφ)
  · exact Bool.noConfusion h₁

theorem ax5_fails_S4 : ¬ ∀ F : Frame, F.Nonempty → F.S4 → ax5 F := by
  intro h
  have ⟨v, hv, hφ⟩ := h Scott.twoWorld Scott.twoWorld_nonempty Scott.twoWorld_S4
    (fun w => w = false) false ⟨false, Or.inl rfl, rfl⟩ true (Or.inr ⟨rfl, rfl⟩)
  rcases hv with h₁ | ⟨h₁, _⟩
  · exact Bool.noConfusion (h₁.trans hφ)
  · exact Bool.noConfusion h₁

end PhilosophyPilot.BaseTests
