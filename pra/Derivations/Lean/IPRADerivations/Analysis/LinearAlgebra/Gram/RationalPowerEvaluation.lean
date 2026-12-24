import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDigitGap
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence

/-! # Reading a cyclic basis by powers of a natural number

The row of the first m powers of w evaluates the standard column
at j to w^j. Applying it to the cyclic vector after j steps gives
the same value for every j below the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.Table (table subst_table cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (power subst_power)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalDigitGap (integer_of_natCode)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_one)
open RationalMatrixAlgebra
open RationalMatrixValuation (nat_scale_congr)
open RationalSignedInteger (natCode natCode_multiply natCode_congr subst_natCode)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol subst_colOfMat colOfMat_at)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m i j : PTm n}

def evaluationRow (w m : PTm n) := table (natCode (pw (var 2) (var 1))) one m w
ipra_subst evaluationRow [subst_table]

theorem evaluationRow_at (w : PTm n) (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (evaluationRow w m) i j ≐ natCode (pw w j) := by
  ipra_table hi hj [subst_natCode,pw,subst_ap2]

theorem evaluationRow_integer (w m : PTm n) :
    Γ ⊢[PRAAx] integerRect (evaluationRow w m) one m := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_cell,subst_evaluationRow,subst_denominatorOf]
  exact integer_of_natCode (evaluationRow_at _ hi hj)

theorem scalar_identity_cell (u : PTm n) (hi : Γ ⊢[PRAAx] lt i one)
    (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (scaleMat (natCode u) (identityMat one) one one) i j ≐ natCode u := by
  have eq := (Order.eq_zero_of_lt_one hi).eqTrans (Order.eq_zero_of_lt_one hj).eqSymm
  refine (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans ?_
  exact (multiply_congr (.eqRefl _) (identityMat_diag _ _ _ hi hj eq)).eqTrans
    ((natCode_multiply u one).eqTrans (natCode_congr (Common.mul_one_right u)))

theorem evaluation_column (w : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (matMul (evaluationRow w m) (stdCol m j) one m one)
      (scaleMat (natCode (pw w j)) (identityMat one) one one) one one := by
  refine matEq_trans (matMul_stdCol _ _ _ _ hj) ?_
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [hj] using [subst_cell,subst_colOfMat,subst_evaluationRow,
    subst_identityMat,subst_rationalEq,subst_scaleMat,subst_natCode,pw,subst_ap2]
  ipra_rw [Order.eq_zero_of_lt_one hc] using [subst_cell,subst_rationalEq]
  exact rationalEq_of_eq ((colOfMat_at _ _ _ _ hr).eqTrans ((evaluationRow_at _ hr hj).eqTrans
    (scalar_identity_cell _ hr (le_refl one)).eqSymm))

theorem evaluation_unit (w : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] matEq (matMul (evaluationRow w m) (stdCol m zero) one m one)
      (identityMat one) one one :=
  matEq_trans (evaluation_column w (j := zero) hm)
    (matEq_trans (nat_scale_congr _ _ _ (pw_zero w)) (scaleMat_one _ _ _))

theorem evaluation_cyclic (w : PTm n) (cols : Γ ⊢[PRAAx] cyclicColumns U m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (matMul (evaluationRow w m)
      (matMul (power U m j) (stdCol m zero) m m one) one m one)
      (scaleMat (natCode (pw w j)) (identityMat one) one one) one one :=
  matEq_trans (matMul_congr_right _ _ _ _ (cyclic_at cols hj)) (evaluation_column w hj)

#print axioms subst_evaluationRow
#print axioms evaluationRow_at
#print axioms evaluationRow_integer
#print axioms scalar_identity_cell
#print axioms evaluation_column
#print axioms evaluation_unit
#print axioms evaluation_cyclic

end LeanProofs.IPRA.Analysis.RationalMetricGraph
