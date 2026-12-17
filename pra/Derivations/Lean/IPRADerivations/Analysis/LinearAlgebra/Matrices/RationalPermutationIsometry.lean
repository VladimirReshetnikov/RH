import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Permutation matrices preserve the identity metric

A row of the identity selected by the forward map is a column
selected by the inverse. The product with the transpose therefore
undoes the row permutation on every bounded index. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalPermutationSum (permutes subst_permutes)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq matEqRow matEq_trans identityMat identityMat_diag
  identityMat_off matMul matMul_congr_left matMul_id_right)
open RationalMetricTraceInequalities (isMetricIsometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q : PTm 2} {N z i j : PTm n}

theorem transpose_at (perm : Γ ⊢[PRAAx] permutes p q N z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (transpose (matrix p N z) N N) i j ≐ cell (matrix q N z) i j := by
  refine (transpose_lookup _ _ _ _ _ hi hj).eqTrans ((matrix_at p z hj hi).eqTrans
    (Prf.eqTrans ?_ (matrix_at q z hi hj).eqSymm))
  have hp := range_at p _ _ _ perm.andE₁ hj
  have hq := range_at q _ _ _ perm.andE₂.andE₁ hi
  have qp := inverse_at p q _ _ _ perm.andE₂.andE₂.andE₁ hj
  have pq := inverse_at q p _ _ _ perm.andE₂.andE₂.andE₂ hi
  ipra_rcases eq_or_ne (inst2 p j z) i as eq | ne with [hi,hj,hp,hq,qp,pq]
  · have other := (congrInst2 q eq.eqSymm (.eqRefl z)).eqTrans qp
    exact (identityMat_diag N _ _ hp hi eq).eqTrans (identityMat_diag N _ _ hq hj other).eqSymm
  · refine (identityMat_off N _ _ hp hi ne).eqTrans (identityMat_off N _ _ hq hj ?_).eqSymm
    exact .impI (ne.wk.impE ((congrInst2 p Prf.hyp0.eqSymm (.eqRefl z)).eqTrans pq.wk))

theorem transpose_inverse (perm : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] matEq (transpose (matrix p N z) N N) (matrix q N z) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [perm] using [subst_permutes,subst_rationalEq,subst_cell,
    subst_transpose,subst_matrix]
  exact rationalEq_of_eq (transpose_at perm hi hj)

theorem transpose_mul (perm : Γ ⊢[PRAAx] permutes p q N z) :
    let U := matrix p N z
    Γ ⊢[PRAAx] matEq (matMul (transpose U N N) U N N N) (identityMat N) N N :=
  matEq_trans (matMul_congr_left _ N N N (transpose_inverse perm))
    (mul_inverse perm.andE₂.andE₁ perm.andE₂.andE₂.andE₂)

theorem isometry (perm : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] isMetricIsometry (identityMat N) (matrix p N z) N :=
  matEq_trans (matMul_congr_left _ N N N (matMul_id_right _ N N)) (transpose_mul perm)

#print axioms transpose_inverse
#print axioms transpose_mul
#print axioms isometry

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
