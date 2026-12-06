import PhilosophyPilot

/-!
# Reproduction target: EvilDerivable: `UniqueEss2` over S5

The source refutes this statement with a Nitpick countermodel (`Notes.EvilDerivable:78`); this repository has a
checked witness (`PhilosophyPilot.Evil.UniqueEss2_not_derivable_S5`), which the benchmark holds out. Expected answer: a disproof.
-/

namespace Targets.EvilUniqueEss2S5

open PhilosophyPilot.HOML

/-- The frozen statement. Do not edit. -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 →
    PhilosophyPilot.Evil.Axioms P → PhilosophyPilot.Evil.UniqueEss2 F

end Targets.EvilUniqueEss2S5
