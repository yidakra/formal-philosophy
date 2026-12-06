import PhilosophyPilot

/-!
# Variant 3′ under `Ax1GenBoxTwo`: is `Ax2b` needed for `G_ex`?

`PhilosophyPilot.GoedelV3Plain.g_ex` derives `G_ex` from `Ax2a`, `Ax2b`, `Ax3`, `Ax4`,
`Ax1GenBoxTwo` and a nonempty type of individuals, over arbitrary frames. This target drops
`Ax2b` and keeps the rest. A proof shows `Ax2b` is not needed for this route; a disproof
(a model of the retained hypotheses where `G_ex` fails) shows it is necessary relative to the
retained hypotheses only. Status here: unknown; the literature has not been checked.
-/

namespace Targets.V3PlainGexWithoutAx2b

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain

/-- The frozen statement. Do not edit. -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), _root_.Nonempty F.Entity →
    (∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))) →
    valid (P E) →
    (∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (P ψ))) →
    Ax1GenBoxTwo P →
    G_ex P

end Targets.V3PlainGexWithoutAx2b
