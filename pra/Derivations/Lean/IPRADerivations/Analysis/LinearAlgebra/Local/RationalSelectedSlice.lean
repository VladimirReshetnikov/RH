import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # Recovering one row after selection -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq matEqRow cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d i : PTm n}

/-- Reading a whole row after selection agrees with reading the
corresponding source row, even for a noninjective selector. -/
theorem select_slice (f : PTm 2) (z G k : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (subMat (selectRows f d z G) i zero one k)
      (subMat G (inst2 f i z) zero one k) one k := by
  unfold matEq matEqRow
  ipra_enter [ha,hj] with [hi] using [subst_rationalEq,subst_cell,subst_subMat,
    subst_selectRows,subst_inst2]
  apply rationalEq_of_eq
  refine (subMat_at _ _ _ _ _ _ _ ha hj).eqTrans (Prf.eqTrans ?_
    (subMat_at _ _ _ _ _ _ _ ha hj).eqSymm)
  have ea := Order.eq_zero_of_lt_one ha
  refine (cell_congr (.eqRefl _) ((congrAdd (.eqRefl _) ea).eqTrans (add_zero _)) (.eqRefl _)).eqTrans ?_
  exact (select_at _ _ _ _ hi).eqTrans
    (cell_congr (.eqRefl _) ((congrAdd (.eqRefl _) ea).eqTrans (add_zero _)).eqSymm (.eqRefl _))

#print axioms select_slice

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
