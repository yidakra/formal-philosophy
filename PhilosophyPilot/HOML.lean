/-!
# Parameterized shallow embedding of higher-order modal logic

A counterpart of the upstream base theories `Notes.HOMLinHOLonlyK` / `HOMLinHOLonlyS4`
(arXiv:2609.26806v3, ancillary files) in which nothing is postulated. The upstream modules
declare the worlds `i`, the entities `e`, the accessibility relation `R` and the actuality
predicate `existsAt` as global `axiom`s; here they are fields of a `Frame`, and every theory
built on top takes the frame (and its own axioms) as explicit parameters and hypotheses.

The definitions below mirror the upstream ones clause by clause (`Mbox`, `Mexiact`, ...), so
that, instantiated with the upstream constants, they unfold to the same terms; `bridge/`
checks this against the upstream package.
-/

namespace PhilosophyPilot.HOML

/-- A Kripke frame with varying (actualist) domains. Logic K: no frame condition. -/
structure Frame where
  /-- possible worlds (upstream `i`) -/
  World : Type
  /-- individuals (upstream `e`) -/
  Entity : Type
  /-- accessibility (upstream `R`) -/
  R : World → World → Prop
  /-- actuality of an individual at a world (upstream `existsAt`) -/
  existsAt : Entity → World → Prop

variable {F : Frame}

/-- World-lifted propositions (upstream `σ`). -/
abbrev Frame.Prop' (F : Frame) := F.World → Prop

/-- Modal properties of individuals (upstream `τ`). -/
abbrev Frame.Property (F : Frame) := F.Entity → F.World → Prop

def mbot : F.Prop' := fun _ => False
def mtop : F.Prop' := fun _ => True
def mneg (φ : F.Prop') : F.Prop' := fun w => ¬ φ w
/-- Primitive equality, lifted rigidly (upstream `Mprimeq`, `=ᵐ`; `Mprimneg`, `≠ᵐ`). -/
def mprimeq {α : Type} (x y : α) : F.Prop' := fun _ => x = y
def mprimneg {α : Type} (x y : α) : F.Prop' := fun _ => x ≠ y
def mand (φ ψ : F.Prop') : F.Prop' := fun w => φ w ∧ ψ w
def mor (φ ψ : F.Prop') : F.Prop' := fun w => φ w ∨ ψ w
def mimp (φ ψ : F.Prop') : F.Prop' := fun w => φ w → ψ w
def mequiv (φ ψ : F.Prop') : F.Prop' := fun w => φ w ↔ ψ w
def mbox (φ : F.Prop') : F.Prop' := fun w => ∀ v, F.R w v → φ v
def mdia (φ : F.Prop') : F.Prop' := fun w => ∃ v, F.R w v ∧ φ v
/-- Negation of a property (upstream `Mnegpred`, `~ᵐ`). -/
def mnegpred (Φ : F.Property) : F.Property := fun x w => ¬ Φ x w
/-- Conjunction of properties (upstream `Mconpred`, `⬝ᵐ`). -/
def mconpred (Φ Ψ : F.Property) : F.Property := fun x w => Φ x w ∧ Ψ x w
/-- Exclusive or (upstream `Mexclor`, `∨ᵉ`). -/
def mexclor (φ ψ : F.Prop') : F.Prop' := mand (mor φ ψ) (mneg (mand φ ψ))
/-- Possibilist universal quantifier (upstream `Mallposs`). -/
def mallposs {α : Type} (Φ : α → F.Prop') : F.Prop' := fun w => ∀ x, Φ x w
/-- Actualist quantifiers over individuals (upstream `Mallact`, `Mexiact`). -/
def mallact (Φ : F.Entity → F.Prop') : F.Prop' := fun w => ∀ x, F.existsAt x w → Φ x w
def mexiact (Φ : F.Entity → F.Prop') : F.Prop' := fun w => ∃ x, F.existsAt x w ∧ Φ x w
/-- Possibilist existential quantifier (upstream `Mexiposs`). -/
def mexiposs {α : Type} (Φ : α → F.Prop') : F.Prop' := fun w => ∃ x, Φ x w
/-- Leibniz equality, polymorphic (upstream `Mleibeq`, `≡ᵐ`). -/
def mleibeq {α : Type} (x y : α) : F.Prop' := mallposs fun Q : α → F.Prop' => mimp (Q x) (Q y)
/-- Global validity (upstream `Mvalid`, `⌊·⌋`). -/
def valid (φ : F.Prop') : Prop := ∀ w, φ w

/-! Frame conditions, as separate hypotheses (upstream `Rrefl`, `Rsymm`, `Rtrans`). -/
def Frame.Refl (F : Frame) : Prop := ∀ x, F.R x x
def Frame.Symm (F : Frame) : Prop := ∀ x y, F.R x y → F.R y x
def Frame.Trans (F : Frame) : Prop := ∀ x y z, F.R x y ∧ F.R y z → F.R x z

/-- Logic S4: reflexive and transitive frames. -/
def Frame.S4 (F : Frame) : Prop := F.Refl ∧ F.Trans

/-- Logic S5: equivalence relations (upstream `HOMLinHOL`: `Rrefl`, `Rsymm`, `Rtrans`). -/
def Frame.S5 (F : Frame) : Prop := F.Refl ∧ F.Symm ∧ F.Trans

/-- One individual, actual everywhere; worlds `Bool`; accessibility given. Building block for
countermodels in which actualist and possibilist quantifiers coincide. -/
def Frame.unitOver (R : Bool → Bool → Prop) : Frame where
  World := Bool
  Entity := Unit
  R := R
  existsAt := fun _ _ => True

/-- The upstream modules postulate `Nonempty i` and `Nonempty e`; kept as a hypothesis. -/
def Frame.Nonempty (F : Frame) : Prop := _root_.Nonempty F.World ∧ _root_.Nonempty F.Entity

end PhilosophyPilot.HOML
