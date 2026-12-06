import PhilosophyPilot

/-!
# Reproduction target: Gödel variant 2, mixed quantifiers: `UniqueEss2` over S5

The source refutes this statement with a Nitpick countermodel (`Notes.GoedelVariantHOML2AndersonQuant:102`); this repository has a
checked witness (`PhilosophyPilot.GoedelV2AQ.UniqueEss2_not_derivable_S5`), which the benchmark holds out. Expected answer: a disproof.
-/

namespace Targets.GoedelV2AQUniqueEss2S5

open PhilosophyPilot.HOML

/-- The frozen statement. Do not edit. -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), F.Nonempty → F.S5 →
    PhilosophyPilot.GoedelV2AQ.Axioms P → PhilosophyPilot.GoedelV2AQ.UniqueEss2 F

end Targets.GoedelV2AQUniqueEss2S5
