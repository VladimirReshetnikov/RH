import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIteration
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionDot
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductIdentity
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotient
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumn

/-! # Multiplication on ascending coefficient columns

Two reversals pack the first entries of arbitrary rows into singleton
rows. Their action agrees with the original action on the first column,
which determines every column in the monic quotient. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalPowerColumn

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalArgmin (subst_rationalEq)
open RationalColumnComposition (first equal join)
open RationalCyclicAction (commutes matEq_of_lift)
open RationalGaussianEmbedding (embed embed_congr rational_equal_of_embed)
open RationalMatrixAlgebra
open RationalMonicAction (action subst_action action_first)
open RationalMonicRepresentation (represented first_column)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalSquareComposition (lift same subst_lift subst_same trans symm compose lift_product)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol subst_colOfMat colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def operator (F G m : PTm n) := multiplicationMatrix F (ascending (ascending G m) m) m

ipra_subst operator [subst_multiplicationMatrix,subst_ascending]

private theorem action_column (F G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (action F G m) i zero ≐ embed (cell (ascending G m) i zero) :=
  (action_first F G m i hi).eqTrans (embed_congr (ascending_at G hi).eqSymm)

theorem operator_lift (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] same (lift (operator F G m) m) (action F G m) m := by
  have shape := RationalScalarRows.shaped (Γ := Γ)
    (RationalFirstColumnSolver.read (ascending G m) m) m
  refine trans (represented F (ascending (ascending G m) m) m hm hf shape) ?_
  apply RationalMonicQuotient.same_of_first _ _ _ _ hm
  refine join (first_column F (ascending G m) m) ?_
  unfold first equal
  ipra_enter [hi] with [hm] using [subst_cell,subst_lift,subst_ascending,subst_action]
  ipra_scope i _ _ shifting [F,G,m]
  exact (matrix_lookup (ascending G' m') m' m' i zero hi hm).eqTrans
    (action_column F' G' m' i hi).eqSymm

theorem operator_first (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] matEq (matMul (operator F G m) (stdCol m zero) m m one) (ascending G m) m one := by
  have h := operator_lift F G m hm hf
  refine matEq_trans (matMul_stdCol _ _ _ _ hm) ?_
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h,hm] using [subst_rationalEq,subst_cell,subst_colOfMat,
    subst_operator,subst_ascending,subst_same,subst_lift,subst_action]
  ipra_scope [i,_] _ _ shifting [F,G,m]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  have e := RationalSquareComposition.get h hi (j := zero) hm
  exact rational_equal_of_embed _ _ ((embed_congr (colOfMat_at _ _ _ _ hi)).eqTrans
    ((matrix_lookup (operator F' G' m') m' m' i zero hi hm).eqSymm.eqTrans
      (e.eqTrans (action_column F' G' m' i hi))))

theorem operator_product (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] matEq (operator F (productRemainder F G H m) m)
      (matMul (operator F G m) (operator F H m) m m m) m m := by
  have s := trans (operator_lift F (productRemainder F G H m) m hm hf)
    (RationalMonicAction.product F G H m hm len hf)
  have t := trans (lift_product (operator F G m) (operator F H m) m)
    (compose (operator_lift F G m hm hf) (operator_lift F H m hm hf))
  exact matEq_of_lift (trans s (symm t))

theorem operator_commute (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] commutes (operator F G m) (operator F H m) m := by
  have h := operator_product F G H m hm len hf
  ipra_rw [RationalMonicProductIdentity.swap F G H m hm len hf] at h using [subst_matEq,subst_operator]
  exact matEq_trans (matEq_symm h) (operator_product F H G m hm len hf)

theorem operator_mul (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] matEq (matMul (operator F G m) (ascending H m) m m one)
      (ascending (productRemainder F G H m) m) m one := by
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (operator_first F H m hm hf))) ?_
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_
  exact matEq_trans (matMul_congr_left (stdCol m zero) m m one
    (matEq_symm (operator_product F G H m hm len hf))) (operator_first F _ m hm hf)

#print axioms subst_operator
#print axioms operator_lift
#print axioms operator_first
#print axioms operator_product
#print axioms operator_commute
#print axioms operator_mul

end LeanProofs.IPRA.Analysis.RationalPowerColumn
