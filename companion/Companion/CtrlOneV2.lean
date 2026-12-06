import OpenQuestions.Ax1GenOneVariant2

/-! Negative control for the hybrid-witness audit: a nominal witness, which the audit must flag. -/

namespace Companion.CtrlOneV2
/-- negative control: a nominal witness; must be flagged -/
theorem ctrl_nominal {w v : i} (h : w 𝗿 v) : v = w := MC_One (fun u => u = w) w rfl v h
end Companion.CtrlOneV2
