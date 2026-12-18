import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalOps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSums

/-! # Intertwining a block upper triangular matrix

The lower component V must intertwine the lower diagonal block with B.
For fixed V the remaining condition on F has the form D F + X V = F B. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t d D X T B F V : PTm n}

def triangular (p N m t D X T : PTm n) :=
  horizontal p N m (vertical p m t m D zero) (vertical p m t t X T)

ipra_subst triangular [subst_horizontal,subst_vertical]

theorem triangular_mul (d D X T F V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] mul p N N d (triangular p N m t D X T) (vertical p m t d F V) ≐
      vertical p m t d (left p m t d X (mul p m m d D F) V) (mul p t t d T V) := by
  refine (mul_horizontal_vertical _ _ _ _ hp hn (vertical_lt _ _ _ hp hn)).eqTrans ?_
  refine (add_eq _ _ _ (vertical_mul_right _ _ _ _ _ hp hn)
    (vertical_mul_right _ _ _ _ _ hp hn)).eqTrans ((vertical_add _ _ _ _ _ hp hn).eqTrans ?_)
  exact vertical_eq _ _ _ _ (.eqRefl _) ((add_eq _ _ _ (zero_mul_matrix _ _ _ _ hp)
    (.eqRefl _)).eqTrans ((add_comm _ _ _ _ hp).eqTrans (add_zero hp (mul_lt _ _ _ _ _ hp))))

theorem triangular_components (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (e : Γ ⊢[PRAAx] mul p N N d (triangular p N m t D X T) (vertical p m t d F V) ≐
      mul p N d d (vertical p m t d F V) B) :
    Γ ⊢[PRAAx] (left p m t d X (mul p m m d D F) V ≐ mul p m d d F B) ⋏
      (mul p t t d T V ≐ mul p t d d V B) :=
  vertical_components hp (add_lt _ _ _ _ hp) (mul_lt _ _ _ _ _ hp)
    (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp)
    ((triangular_mul _ _ _ _ _ _ hp hn).eqSymm.eqTrans
      (e.eqTrans (vertical_mul_right _ _ _ _ _ hp hn)))

theorem triangular_intertwines (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (a : Γ ⊢[PRAAx] left p m t d X (mul p m m d D F) V ≐ mul p m d d F B)
    (b : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B) :
    Γ ⊢[PRAAx] mul p N N d (triangular p N m t D X T) (vertical p m t d F V) ≐
      mul p N d d (vertical p m t d F V) B :=
  (triangular_mul _ _ _ _ _ _ hp hn).eqTrans ((vertical_eq _ _ _ _ a b).eqTrans
    (vertical_mul_right _ _ _ _ _ hp hn).eqSymm)

#print axioms triangular_components
#print axioms triangular_intertwines

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
