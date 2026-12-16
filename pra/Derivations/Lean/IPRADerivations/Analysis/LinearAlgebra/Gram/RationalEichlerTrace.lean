import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Splitting a symmetric integral form by a trace-one endomorphism -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integer_mul)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_split {T S G b : PTm n}
    (sym : Γ ⊢[PRAAx] matEq (transpose G b b) G b b)
    (adj : Γ ⊢[PRAAx] matEq (matMul (transpose T b b) G b b b) (matMul G S b b b) b b)
    (tr : Γ ⊢[PRAAx] matEq (matAdd S T b b) (identityMat b) b b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (it : Γ ⊢[PRAAx] integerMatrix T b) :
    let H := matMul G T b b b
    Γ ⊢[PRAAx] integerMatrix H b ⋏ matEq (matAdd (transpose H b b) H b b) G b b := by
  intro H
  have flip := matEq_trans (transpose_matMul G T b b b)
    (matEq_trans (matMul_congr_right _ b b b sym) adj)
  refine .andI (integer_mul ig it) (matEq_trans (matAdd_congr_matEq flip (matEq_refl H b b)) ?_)
  exact matEq_trans (matEq_symm (matMul_add_right G S T b b b))
    (matEq_trans (matMul_congr_right G b b b tr) (matMul_id_right G b b))

#print axioms trace_split

end LeanProofs.IPRA.Analysis.RationalSplitColumn
