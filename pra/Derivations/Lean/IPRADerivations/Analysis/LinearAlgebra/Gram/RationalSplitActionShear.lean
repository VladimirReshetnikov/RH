import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitActionStack

/-! # An upper triangular shear preserves the action of scalars -/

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

variable {K H I F p b h M D C B : PTm n}

theorem respects_shear
    (act : Γ ⊢[PRAAx] projectedAction K H I F p b h)
    (row : Γ ⊢[PRAAx] respectsRect H I D p b h)
    (corner : Γ ⊢[PRAAx] respectsRect H F C p p h)
    (col : Γ ⊢[PRAAx] respectsRect I F B b p h) :
    Γ ⊢[PRAAx] respects K K (shear D C B p b) (p+(b+p)) h := by
  let q := p+(b+p)
  let S := shear D C B p b
  have hd := act.andE₁
  have md := act.andE₂.andE₁
  have ft := act.andE₂.andE₂
  have stacked := respectsRect_stack act
    (respectsRect_add hd (respectsRect_sub (respectsRect_mul row md) (respectsRect_mul corner ft)))
    (respectsRect_sub md (respectsRect_mul col ft)) ft
  refine respectsRect_congr stacked (matEq_symm ?_)
  exact matEq_trans (matEq_symm (matMul_id_right S q q))
    (matEq_trans (matMul_congr_right S q q q (row_identity p b))
      (action D C B (headOut p b) (midOut p b) (footOut p b) p b q))

#print axioms respects_shear

end LeanProofs.IPRA.Analysis.RationalSplitColumn
