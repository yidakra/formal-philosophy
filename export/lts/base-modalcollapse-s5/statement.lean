import PhilosophyPilot

/-!
# Reproduction target: The bare embedding: modal collapse over S5

The source refutes this statement with a Nitpick countermodel (`Notes.TestsHOML:74`); this repository has a
checked witness (`PhilosophyPilot.BaseTests.ModalCollapse_fails_S5`), which the benchmark holds out. Expected answer: a disproof.
-/

namespace Targets.BaseModalCollapseS5

open PhilosophyPilot.HOML

/-- The frozen statement. Do not edit. -/
def statement : Prop :=
  ∀ F : Frame, F.Nonempty → F.S5 → PhilosophyPilot.BaseTests.ModalCollapse F

end Targets.BaseModalCollapseS5
