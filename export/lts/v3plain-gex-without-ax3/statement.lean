import PhilosophyPilot

/-!
# Variant 3′ under `Ax1GenBoxTwo`: is `Ax3` needed for `G_ex`?

`PhilosophyPilot.GoedelV3Plain.g_ex` derives `G_ex` from `Ax2a`, `Ax2b`, `Ax3`, `Ax4`,
`Ax1GenBoxTwo` and a nonempty type of individuals, over arbitrary frames. This target drops
`Ax3` and keeps the rest. A proof shows `Ax3` is not needed for this route; a disproof
(a model of the retained hypotheses where `G_ex` fails) shows it is necessary relative to the
retained hypotheses only. Status here: unknown; the literature has not been checked.
-/

namespace Targets.V3PlainGexWithoutAx3

open PhilosophyPilot.HOML PhilosophyPilot.GoedelV3Plain

/-- The frozen statement. Do not edit. -/
def statement : Prop :=
  ∀ (F : Frame) (P : F.Property → F.Prop'), _root_.Nonempty F.Entity →
    (∀ φ : F.Property, valid (mexclor (P φ) (P (mnegpred φ)))) →
    (∀ φ : F.Property, valid (mimp (P φ) (mbox (P φ)))) →
    (∀ φ ψ : F.Property, valid (mimp (mand (P φ) (PhilosophyPilot.GoedelV2.PInc φ ψ)) (P ψ))) →
    Ax1GenBoxTwo P →
    G_ex P

end Targets.V3PlainGexWithoutAx3
