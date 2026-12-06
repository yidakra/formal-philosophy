import PhilosophyPilot.GoedelV3PlainNecessity
import Targets.V3PlainGexWithoutAx2a
import Targets.V3PlainGexWithoutAx2b
import Targets.V3PlainGexWithoutAx3
import Targets.V3PlainGexWithoutAx4
import Targets.V3PlainGexWithoutAx1GenBoxTwo

/-!
# Checked answers to frozen targets

Each recorded answer in `PhilosophyPilot` restates its target; `Iff.rfl` checks the restatement
is the frozen statement, and the answer is then applied to the frozen statement itself.
-/

namespace Targets.Answers

open PhilosophyPilot.GoedelV3PlainNecessity

theorem withoutAx2a_iff : Targets.V3PlainGexWithoutAx2a.statement ↔ WithoutAx2a.statement := Iff.rfl
theorem withoutAx2b_iff : Targets.V3PlainGexWithoutAx2b.statement ↔ WithoutAx2b.statement := Iff.rfl
theorem withoutAx3_iff : Targets.V3PlainGexWithoutAx3.statement ↔ WithoutAx3.statement := Iff.rfl
theorem withoutAx4_iff : Targets.V3PlainGexWithoutAx4.statement ↔ WithoutAx4.statement := Iff.rfl
theorem withoutAx1GenBoxTwo_iff :
    Targets.V3PlainGexWithoutAx1GenBoxTwo.statement ↔ WithoutAx1GenBoxTwo.statement := Iff.rfl

/-- `Ax2a` is needed, relative to the retained hypotheses. -/
theorem withoutAx2a : ¬ Targets.V3PlainGexWithoutAx2a.statement := WithoutAx2a.disproof
/-- `Ax2b` is not needed: `G_ex` follows from the others. -/
theorem withoutAx2b : Targets.V3PlainGexWithoutAx2b.statement := WithoutAx2b.solution
/-- `Ax3` is needed, relative to the retained hypotheses (countermodel with an empty world). -/
theorem withoutAx3 : ¬ Targets.V3PlainGexWithoutAx3.statement := WithoutAx3.disproof
/-- `Ax4` is needed, relative to the retained hypotheses (countermodel with an empty dead end). -/
theorem withoutAx4 : ¬ Targets.V3PlainGexWithoutAx4.statement := WithoutAx4.disproof
/-- `Ax1GenBoxTwo` is needed, relative to the retained hypotheses. -/
theorem withoutAx1GenBoxTwo : ¬ Targets.V3PlainGexWithoutAx1GenBoxTwo.statement :=
  WithoutAx1GenBoxTwo.disproof

end Targets.Answers
