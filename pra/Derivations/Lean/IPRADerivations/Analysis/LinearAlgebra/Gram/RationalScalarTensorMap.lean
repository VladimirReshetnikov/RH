import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarRegularMaps

/-! # Extending a scalar-compatible coordinate map along arbitrary columns -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq subst_matKron)

theorem tensor_commutes (V W u v h : PTm n) :
    let T := matKron V (identityMat h) u v h h
    Γ ⊢[PRAAx] matEq (matMul T (blockMetric W v h) (u*h) (v*h) (v*h))
      (matMul (blockMetric W u h) T (u*h) (u*h) (v*h)) (u*h) (v*h) := by
  refine matEq_trans (matMul_matKron V _ _ W u v v h h h) (matEq_trans ?_
    (matEq_symm (matMul_matKron _ W V _ u u v h h h)))
  exact matKron_congr_matEq
    (matEq_trans (matMul_id_right V u v) (matEq_symm (matMul_id_left V u v)))
    (matEq_trans (matMul_id_left W h h) (matEq_symm (matMul_id_right W h h)))

theorem respects_tensor (E V u v h : PTm n) :
    Γ ⊢[PRAAx] respectsRect (evaluator E u h) (evaluator E v h)
      (matKron V (identityMat h) u v h h) (u*h) (v*h) h := by
  apply respectsRect_of_basis
  unfold respectsBasis
  ipra_enter [hj] using [subst_respectsAt,subst_stdCol,subst_evaluator,subst_matKron,subst_identityMat]
  exact respectsAt_evaluator hj (tensor_commutes _ _ _ _ _)

theorem respects_extend {b : PTm n} (V v : PTm n)
    (src : Γ ⊢[PRAAx] respectsRect K (evaluator E u h) L b (u*h) h) :
    Γ ⊢[PRAAx] respectsRect K (evaluator E v h) (extend L V b u v h) b (v*h) h :=
  respectsRect_mul src (respects_tensor E V u v h)

#print axioms respects_tensor
#print axioms respects_extend

end LeanProofs.IPRA.Analysis.RationalSplitColumn
