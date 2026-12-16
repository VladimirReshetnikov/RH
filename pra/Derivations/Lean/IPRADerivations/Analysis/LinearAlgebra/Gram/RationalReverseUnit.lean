import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReverseRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalDeterminant

/-! # Row reversal preserves absolute volume

The reversed identity acts by row reversal and squares to the identity.
Its determinant therefore has absolute value one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_of_eq
  rationalEq_multiply_congr multiply_one_left rationalEq_recode)
open RationalMatrixAlgebra
open RationalOrthogonalDeterminant (abs_of_square_one)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_congr {A B t : PTm n}
    (eq : Γ ⊢[PRAAx] matEq A B (succ t) (succ t)) :
    Γ ⊢[PRAAx] matEq (reverseRows A t) (reverseRows B t) (succ t) (succ t) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [eq] using [subst_rationalEq,subst_cell,subst_reverseRows,subst_matEq]
  exact rationalEq_congr (reverseRows_at _ _ _ _ hi hj).eqSymm
    (reverseRows_at _ _ _ _ hi hj).eqSymm (matEq_at eq (Order.lt_succ_of_le (Common.monus_le_self _ _)) hj)

theorem reverse_twice (A t : PTm n) :
    Γ ⊢[PRAAx] matEq (reverseRows (reverseRows A t) t) A (succ t) (succ t) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_reverseRows]
  apply rationalEq_of_eq
  refine (reverseRows_at _ _ _ _ hi hj).eqTrans ?_
  exact (reverseRows_at _ _ _ _ (Order.lt_succ_of_le (Common.monus_le_self _ _)) hj).eqTrans
    (cell_congr (.eqRefl _) (Common.monus_monus_of_le (Order.le_of_lt_succ hi)) (.eqRefl _))

theorem reverse_action (A t : PTm n) :
    let h := succ t
    Γ ⊢[PRAAx] matEq (matMul (reverseRows (identityMat h) t) A h h h) (reverseRows A t) h h :=
  matEq_trans (reverse_mul _ A t) (reverse_congr (matMul_id_left A _ _))

theorem reverse_unit (t : PTm n) :
    let h := succ t
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (reverseRows (identityMat h) t) h)) (natCode one) := by
  intro h
  let U := reverseRows (identityMat h) t
  have inv := matEq_trans (reverse_action (Γ := Γ) U t) (reverse_twice (identityMat h) t)
  exact abs_of_square_one (rationalEq_trans (rationalEq_symm (determinant_matMul U U h))
    (rationalEq_trans (determinant_congr_matEq _ _ _ inv) (determinant_identityMat h)))

theorem reverse_volume (A t : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (reverseRows A t) (succ t)))
      (scalarAbs (determinant A (succ t))) := by
  have action := determinant_congr_matEq _ _ (succ t) (reverse_action (Γ := Γ) A t)
  refine rationalEq_trans (abs_congr (rationalEq_trans (rationalEq_symm action)
    (determinant_matMul _ A (succ t)))) (rationalEq_trans (abs_mul _ _) ?_)
  exact rationalEq_trans (rationalEq_multiply_congr (reverse_unit t) (rationalEq_refl _))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))

#print axioms reverse_unit
#print axioms reverse_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph
