import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerCompanion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatchingRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct

/-! # Rows below the first row of a Horner companion

Each of these rows is a standard coordinate row. Left multiplication
by the companion therefore shifts the corresponding row of any
right factor down one place. -/

set_option autoImplicit false
set_option maxHeartbeats 975000
set_option maxRecDepth 17700

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at)
open RationalDivision (multiply_zero_right rationalEq_of_eq rationalEq_recode rationalEq_trans
  subtract_congr subtract_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_at)
open RationalMatrixTraceAndProjectors (matSub_at)
open RationalOrthogonalBasis (colVec colVec_at)
open RationalSignedInteger (natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j N : PTm n}

private theorem shift_cell (hi : Γ ⊢[PRAAx] lt (succ i) m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (condVal (eqb (succ j) m) (zeroMat m one)
      (colVec (identityMat m) m (succ j))) (succ i) zero ≐ cell (identityMat m) i j := by
  have h := le_of_lt hi
  ipra_cases (lt_or_le (succ j) m) as [low,last] with [hi,hj,h]
  · ipra_rw [condVal_zero (eqb_of_ne (Common.ne_of_lt low))] using [subst_cell]
    exact (colVec_at _ _ _ _ hi).eqTrans ((identityMat_eqb hi low).eqTrans
      ((natCode_congr (eqb_succ_succ i j)).eqTrans (identityMat_eqb h hj).eqSymm))
  ipra_rw [condVal_one (eqb_of_eq (le_antisymm hj last))] using [subst_cell]
  have ij := Order.le_of_lt_succ (le_trans hi last)
  exact (zeroMat_at _ _ _ _ hi (le_refl one)).eqTrans (identityMat_off _ _ _ h hj (Common.ne_of_lt ij)).eqSymm

theorem hornerCompanion_row (F : PTm 2) (y : PTm n)
    (hi : Γ ⊢[PRAAx] lt (succ i) m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (hornerCompanion F m y) (succ i) j) (cell (identityMat m) i j) := by
  have pos := le_trans (Common.one_le_succ i) (le_of_lt hi)
  have z := (colVec_at (identityMat m) m zero _ hi).eqTrans
    (identityMat_off _ _ _ hi pos (.impI (succ_ne_zero .hyp0)))
  have b (s : PTm n) := (scaleMat_at s _ _ _ _ _ hi (le_refl one)).eqTrans
    ((multiply_congr (.eqRefl _) z).eqTrans (multiply_zero_right s))
  refine rationalEq_trans (rationalEq_of_eq (colVec_at _ _ _ _ hi).eqSymm)
    (rationalEq_trans (matEq_at (hornerCompanion_column F y hj) hi (le_refl one)) ?_)
  refine rationalEq_trans (rationalEq_of_eq ((matSub_at _ _ _ _ _ _ hi (le_refl one)).eqTrans
    ((subtract_congr (shift_cell hi hj) (b _)).eqTrans (subtract_zero_right _)))) (rationalEq_recode _)

theorem hornerCompanion_mul (F : PTm 2) (y X : PTm n)
    (hi : Γ ⊢[PRAAx] lt (succ i) m) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (hornerCompanion F m y) X m m N) (succ i) j) (cell X i j) := by
  refine matMul_select_row X hi (le_of_lt hi) hj ?_
  ipra_enter [hk] with [hi] using [subst_cell,subst_rationalEq,subst_identityMat,subst_hornerCompanion]
  exact hornerCompanion_row F _ hi hk

#print axioms hornerCompanion_row
#print axioms hornerCompanion_mul

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
