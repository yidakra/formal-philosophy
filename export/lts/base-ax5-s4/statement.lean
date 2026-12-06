import PhilosophyPilot

/-!
# Reproduction target: The bare embedding: axiom 5 over S4

The source refutes this statement with a Nitpick countermodel (`Notes.TestsHOMLinS4:14`); this repository has a
checked witness (`PhilosophyPilot.BaseTests.ax5_fails_S4`), which the benchmark holds out. Expected answer: a disproof.
-/

namespace Targets.BaseAx5S4

open PhilosophyPilot.HOML

/-- The frozen statement. Do not edit. -/
def statement : Prop :=
  ∀ F : Frame, F.Nonempty → F.S4 → PhilosophyPilot.BaseTests.ax5 F

end Targets.BaseAx5S4
