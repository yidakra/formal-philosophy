namespace PhilosophyPilot

-- A small original example of the proposed parameterized architecture.
-- This is a textbook modal-logic sanity check, not a novel result.
def Necessity {W : Type} (R : W → W → Prop) (p : W → Prop) (w : W) : Prop :=
  ∀ v, R w v → p v

def Reflexive {W : Type} (R : W → W → Prop) : Prop := ∀ w, R w w

-- Modal axiom T under an explicit frame assumption.
theorem modalT {W : Type} (R : W → W → Prop) (h : Reflexive R)
    (p : W → Prop) (w : W) : Necessity R p w → p w := by
  intro hn
  exact hn w (h w)

-- A finite countermodel to unrestricted T: a world with no successors.
def emptyRelation (_ _ : Unit) : Prop := False

def falseProp (_ : Unit) : Prop := False

theorem countermodelT :
    Necessity emptyRelation falseProp () ∧ ¬ falseProp () := by
  constructor
  · intro v hv
    exact False.elim hv
  · intro hp
    exact hp

-- Refutes the universal version of the same claim in logic K.
theorem unrestrictedTFalse :
    ¬ (∀ (W : Type) (R : W → W → Prop) (p : W → Prop) (w : W),
      Necessity R p w → p w) := by
  intro h
  exact countermodelT.2 (h Unit emptyRelation falseProp () countermodelT.1)

end PhilosophyPilot
