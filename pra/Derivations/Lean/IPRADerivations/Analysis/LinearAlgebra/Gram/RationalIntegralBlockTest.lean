import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing

/-! # Evaluating a single column block of a family of tests -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (subMat)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalLocalDefect (matMul_subMat_rows matEq_subMat)
open RationalMatrixAlgebra
open private transpose_subMat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {H E X b e h p i : PTm n}

theorem value_block (H E X b e h p i : PTm n) (fit : Γ ⊢[PRAAx] le (i*h+h) e) :
    Γ ⊢[PRAAx] matEq (values H (subMat E zero (i*h) b h) X b h p)
      (subMat (values H E X b e p) (i*h) zero h p) h p := by
  have rows := matEq_trans (matMul_congr_left H h b b (matEq_symm (transpose_subMat E b e (i*h) h fit)))
    (matMul_subMat_rows (transpose E b e) H (i*h) h e b b fit)
  exact matEq_trans (matMul_congr_left X h b p rows)
    (matMul_subMat_rows (forms H E b e) X (i*h) h e b p fit)

theorem kills_block (fit : Γ ⊢[PRAAx] le (i*h+h) e)
    (orth : Γ ⊢[PRAAx] matEq (values H E X b e p) (zeroMat e p) e p) :
    Γ ⊢[PRAAx] matEq (values H (subMat E zero (i*h) b h) X b h p) (zeroMat h p) h p := by
  let V := values H E X b e p
  let L := subMat (identityMat e) (i*h) zero h e
  have cols := le_congr (zero_add p).eqSymm (.eqRefl p) (le_refl (Γ := Γ) p)
  have rows := matEq_trans (matMul_subMat_rows (identityMat e) V (i*h) h e e p fit)
    (matEq_subMat fit cols (matMul_id_left V e p))
  exact matEq_trans (value_block H E X b e h p i fit) (matEq_trans (matEq_symm rows)
    (matEq_trans (matMul_congr_right L h e p orth) (matMul_zero_right h e p L)))

#print axioms value_block
#print axioms kills_block

end LeanProofs.IPRA.Analysis.RationalSelectedTests
