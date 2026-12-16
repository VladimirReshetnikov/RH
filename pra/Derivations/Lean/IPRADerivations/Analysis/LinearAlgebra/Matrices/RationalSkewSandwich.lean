import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSolution

/-! # Pullback of a skew cross product

Both cross products acquire the same outer factors, so their sum
remains zero for any rectangular change of columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left matMul_zero_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X p r : PTm n}

theorem cross_mul (P X A p r k : PTm n) :
    Γ ⊢[PRAAx] matEq (cross (matMul P A p r k) (matMul X A p r k) p k)
      (metricGram (cross P X p r) A r k) k k := by
  let T := transpose A r k
  refine matEq_trans (matMul_congr_left _ k p k (transpose_matMul P A p r k)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ X A k p r k))
    (matMul_congr_left A k r k (matMul_assoc T _ X k r p r))

theorem sandwich (A : PTm n) (h : Γ ⊢[PRAAx] skew (cross P X p r) r) :
    Γ ⊢[PRAAx] skew (cross (matMul P A p r p) (matMul X A p r p) p p) p := by
  let T := transpose A r p
  have zero := matEq_trans (matAdd_congr_matEq (matEq_symm (flip P X p r))
    (matEq_refl (cross P X p r) r r)) h
  refine matEq_trans (matAdd_congr_matEq (matEq_trans (flip _ _ p p) (cross_mul X P A p r p))
    (cross_mul P X A p r p)) ?_
  refine matEq_trans (matEq_symm (matMul_add_left _ _ A p r p)) ?_
  have inner := matEq_trans (matEq_symm (matMul_add_right T _ _ p r r))
    (matEq_trans (matMul_congr_right T p r r zero) (matMul_zero_right p r r T))
  exact matEq_trans (matMul_congr_left A p r p inner) (matMul_zero_left p r p A)

#print axioms sandwich

end LeanProofs.IPRA.Analysis.RationalSkew
