import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # A regular scalar and its adjoint for a trace form -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockRank (reg_commute)
open RationalBlockTriangular (transpose_identityMat matAdd)
open RationalKroneckerProduct (transpose_matKron matKron_congr_matEq matMul_matKron matKron_id matKron_add_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram basisTraceGram_adjoint_regRep
  regRep regRep_add regRep_congr_matEq isRatAlg_leftUnit inRegAlg_regRep algStar blockMetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h v Z x : PTm n}

theorem block_adjoint (v : PTm n) {T S G h : PTm n}
    (adj : Γ ⊢[PRAAx] matEq (matMul (transpose T h h) G h h h) (matMul G S h h h) h h) :
    let b := v*h
    Γ ⊢[PRAAx] matEq (matMul (transpose (blockMetric T v h) b b) (blockMetric G v h) b b b)
      (matMul (blockMetric G v h) (blockMetric S v h) b b b) b b := by
  intro b
  let I := identityMat v
  have tr := matEq_trans (transpose_matKron (Γ := Γ) I T v v h h)
    (matKron_congr_matEq (transpose_identityMat v) (matEq_refl _ h h))
  refine matEq_trans (matMul_congr_left _ b b b tr)
    (matEq_trans (matMul_matKron I _ I G v v v h h h) ?_)
  exact matEq_trans (matKron_congr_matEq (matEq_refl _ v v) adj)
    (matEq_symm (matMul_matKron I G I S v v v h h h))

theorem trace_adjoint (x : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hz : Γ ⊢[PRAAx] isBlockAlgMat E a v v h Z) :
    let b := v*h
    let T := blockMetric (regRep E h x) v h
    let S := blockMetric (regRep E h (algStar C h x)) v h
    let G := traceForm (basisTraceGram E C h) Z v h
    Γ ⊢[PRAAx] matEq (matMul (transpose T b b) G b b b) (matMul G S b b b) b b := by
  intro b T S G
  let D := blockMetric (basisTraceGram E C h) v h
  have adj := block_adjoint v (basisTraceGram_adjoint_regRep E a C h x star)
  have comm := reg_commute star.andE₁
    (inRegAlg_regRep E a h (algStar C h x) star.andE₁.andE₁) hz
  refine matEq_trans (matEq_symm (matMul_assoc _ D Z b b b b))
    (matEq_trans (matMul_congr_left Z b b b adj) ?_)
  exact matEq_trans (matMul_assoc D S Z b b b b)
    (matEq_trans (matMul_congr_right D b b b comm) (matEq_symm (matMul_assoc D Z S b b b b)))

theorem trace_one (v : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (tr : Γ ⊢[PRAAx] matEq (matAdd (algStar C h x) x h one) a h one) :
    let T := blockMetric (regRep E h x) v h
    let S := blockMetric (regRep E h (algStar C h x)) v h
    Γ ⊢[PRAAx] matEq (matAdd S T (v*h) (v*h)) (identityMat (v*h)) (v*h) (v*h) := by
  intro T S
  have sum := matEq_trans (matEq_symm (regRep_add E h (algStar C h x) x))
    (matEq_trans (regRep_congr_matEq tr) (isRatAlg_leftUnit star.andE₁.andE₁))
  exact matEq_trans (matEq_symm (matKron_add_right (identityMat v) _ _ v v h h))
    (matEq_trans (matKron_congr_matEq (matEq_refl _ v v) sum) (matKron_id v h))

#print axioms trace_adjoint
#print axioms trace_one

end LeanProofs.IPRA.Analysis.RationalSplitColumn
