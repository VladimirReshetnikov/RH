import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # The fixed-weight step of Abel summation

At a fixed weight, the change in the weighted difference cancels the
change in the weighted slack between the two unweighted sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbel

open_ipra
open RationalAlgebra (add_associative add_congr add_shuffle multiply_add multiply_congr
  multiply_negative negative_add swap_tail)
open RationalArgmin (rationalEq)
open RationalArithmetic (add multiply negative)
open RationalDivision (add_recode_left add_subtract_cancel add_zero_left multiply_recode_right
  rationalEq_add_zero_left rationalEq_add_zero_right rationalEq_of_eq rationalEq_trans
  subtract subtract_congr subtract_self subtract_zero_right)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def potential (a b p q H w : PTm n) :=
  add (subtract a b) (multiply w (subtract (add q H) p))

ipra_subst potential [RationalArithmetic.subst_add,RationalArithmetic.subst_multiply,
  RationalDivision.subst_subtract]

private theorem difference (a b u v : PTm n) :
    Γ ⊢[PRAAx] subtract (add a u) (add b v) ≐ add (subtract a b) (subtract u v) :=
  (add_congr (.eqRefl _) (negative_add b v)).eqTrans (add_shuffle _ _ _ _)

private theorem cancel (u v : PTm n) :
    Γ ⊢[PRAAx] add (subtract u v) (subtract v u) ≐ scalarZero :=
  (add_associative (subtract u v) v (negative u)).eqSymm.eqTrans
    ((add_congr (add_subtract_cancel u v) (.eqRefl _)).eqTrans
      ((add_recode_left u (negative u)).eqTrans (subtract_self u)))

theorem update (a b p q H w u v : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (potential (add a (multiply w u)) (add b (multiply w v)) (add p u) (add q v) H w)
      (potential a b p q H w) := by
  have slack : Γ ⊢[PRAAx] multiply w (subtract (add (add q v) H) (add p u)) ≐
      add (multiply w (subtract (add q H) p)) (subtract (multiply w v) (multiply w u)) := by
    refine (multiply_congr (.eqRefl w) ((subtract_congr (swap_tail q v H) (.eqRefl _)).eqTrans
      (difference _ _ _ _))).eqTrans ((multiply_add _ _ _).eqTrans (add_congr (.eqRefl _) ?_))
    exact (multiply_add w v (negative u)).eqTrans (add_congr (.eqRefl _) (multiply_negative w u))
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_add_zero_right _)
  exact (add_congr (difference a b (multiply w u) (multiply w v)) slack).eqTrans
    ((add_shuffle _ _ _ _).eqTrans (add_congr (.eqRefl _) (cancel _ _)))

theorem at_zero (H w : PTm n) :
    Γ ⊢[PRAAx] rationalEq (potential scalarZero scalarZero scalarZero scalarZero H w) (multiply w H) := by
  refine rationalEq_trans (rationalEq_of_eq (add_congr (subtract_self _) ?_)) (rationalEq_add_zero_left _)
  exact (multiply_congr (.eqRefl w) (subtract_zero_right _)).eqTrans
    ((multiply_recode_right _ _).eqTrans
      ((multiply_congr (.eqRefl w) (add_zero_left H)).eqTrans (multiply_recode_right _ _)))

#print axioms update
#print axioms at_zero

end LeanProofs.IPRA.Analysis.RationalAbel
