import PhilosophyPilot

/-!
# Reproduction target: Scott's variant, possibilist: `T3` over S4

The source refutes this statement with a Nitpick countermodel (`Notes.ScottVariantHOMLpossInS4:44`); this repository has a
checked witness (`PhilosophyPilot.ScottPoss.T3_not_derivable_S4`), which the benchmark holds out. Expected answer: a disproof.
-/

namespace Targets.ScottPossT3S4

open PhilosophyPilot.HOML

/-- The frozen statement. Do not edit. -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S4 →
    PhilosophyPilot.ScottPoss.Axioms P → PhilosophyPilot.ScottPoss.T3 P

end Targets.ScottPossT3S4
