import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearSelectors

/-! # The effect of a block shear on a general rectangular factor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b t m F X : PTm n}

theorem blockShear_mul (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hx : Γ ⊢[PRAAx] lt X (size p b t)) (hf : Γ ⊢[PRAAx] lt F (size p N m)) :
    Γ ⊢[PRAAx] mul p N N m (blockShear p N b t X) F ≐ add p N m F
      (mul p N t m (mul p N b t (headIn p b t) X) (mul p t N m (tailOut p b t) F)) := by
  have u := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (blockShear_add hp h hx) (.eqRefl _)).eqTrans
    ((add_mul _ _ _ _ _ _ u).eqTrans (add_eq _ _ _ (unit_mul hp hf) (mul_assoc _ _ _ _ _ _ _ u)))

theorem mul_blockShear (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hf : Γ ⊢[PRAAx] lt F (size p m N)) (hx : Γ ⊢[PRAAx] lt X (size p b t)) :
    Γ ⊢[PRAAx] mul p m N N F (blockShear p N b t X) ≐ add p m N F
      (mul p m t N (mul p m b t (mul p m N b F (headIn p b t)) X) (tailOut p b t)) := by
  have u := le_trans Common.one_le_two hp
  refine (mul_eq _ _ _ _ (.eqRefl _) (blockShear_add hp h hx)).eqTrans
    ((mul_add _ _ _ _ _ _ u).eqTrans (add_eq _ _ _ (mul_unit hp hf) ?_))
  exact (mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
    (mul_eq _ _ _ _ (mul_assoc _ _ _ _ _ _ _ u).eqSymm (.eqRefl _))

variable {a s A B U : PTm n}

def through (p b a s t U X Y : PTm n) := mul p b a t U (mul p a s t X Y)

ipra_subst through [subst_mul]

theorem through_lt (b a s t U X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (through p b a s t U X Y) (size p b t) := mul_lt _ _ _ _ _ hp

theorem mul_through (s t X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] mul p m b a A U ≐ B) :
    Γ ⊢[PRAAx] mul p m b t A (through p b a s t U X Y) ≐ mul p m s t (mul p m a s B X) Y :=
  (mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans
    ((mul_eq _ _ _ _ h (.eqRefl _)).eqTrans (mul_assoc _ _ _ _ _ _ _ hp).eqSymm)

#print axioms blockShear_mul
#print axioms mul_blockShear
#print axioms mul_through

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
