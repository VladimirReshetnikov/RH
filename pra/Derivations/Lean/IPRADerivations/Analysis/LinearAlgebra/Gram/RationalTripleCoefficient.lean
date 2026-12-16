import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Symmetry of the coefficients of basis products -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg isCommRatAlg_comm_at isRatAlg_rightUnit_at
  colOfMat colOfMat_at matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h i j k t : PTm n}

private theorem unit_column (X : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (matMul X (entry E i) h h h) a h h one)
      (colOfMat X i h) h one :=
  matEq_trans (matMul_assoc X (entry E i) a h h h one)
    (matEq_trans (matMul_congr_right X h h one (isRatAlg_rightUnit_at alg.andE₁ hi))
      (matMul_stdCol X h h i hi))

private theorem read_product {X Y : PTm n} (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (eq : Γ ⊢[PRAAx] matEq (matMul X (entry E j) h h h) (matMul Y (entry E i) h h h) h h) :
    Γ ⊢[PRAAx] rationalEq (cell X t j) (cell Y t i) := by
  have cols := matEq_trans (matEq_symm (unit_column X alg hj))
    (matEq_trans (matMul_congr_left a h h one eq) (unit_column Y alg hi))
  exact rationalEq_trans (rationalEq_of_eq (colOfMat_at X j h t ht).eqSymm)
    (rationalEq_trans (matEq_at cols ht (le_refl one)) (rationalEq_of_eq (colOfMat_at Y i h t ht)))

theorem coefficient_swap (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (entry E i) t j) (cell (entry E j) t i) :=
  read_product alg ht hi hj (isCommRatAlg_comm_at alg hi hj)

theorem triple_swap (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (entry E i) (entry E k) h h h) t j)
      (cell (matMul (entry E j) (entry E k) h h h) t i) := by
  let X := entry E i
  let Y := entry E j
  let Z := entry E k
  have left := matEq_trans (matMul_congr_left Y h h h (isCommRatAlg_comm_at alg hi hk))
    (matMul_assoc Z X Y h h h h)
  have right := matEq_trans (matMul_congr_left X h h h (isCommRatAlg_comm_at alg hj hk))
    (matMul_assoc Z Y X h h h h)
  exact read_product alg ht hi hj (matEq_trans left
    (matEq_trans (matMul_congr_right Z h h h (isCommRatAlg_comm_at alg hi hj)) (matEq_symm right)))

#print axioms coefficient_swap
#print axioms triple_swap

end LeanProofs.IPRA.Analysis.RationalMetricGraph
