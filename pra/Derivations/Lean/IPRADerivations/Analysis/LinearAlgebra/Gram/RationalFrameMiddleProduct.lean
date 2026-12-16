import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMiddleAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameGram

/-! # A left inverse on the middle summand -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B U G H p b : PTm n}

theorem middle_inverse
    (iso : Γ ⊢[PRAAx] matEq (metricGram (metric G p b) U (p+(b+p)) (p+(b+p)))
      (metric H p b) (p+(b+p)) (p+(b+p)))
    (fu : Γ ⊢[PRAAx] matEq (matMul U (headIn p b) (p+(b+p)) (p+(b+p)) p)
      (headIn p b) (p+(b+p)) p)
    (fb : Γ ⊢[PRAAx] matEq (matMul B (headIn p b) (p+(b+p)) (p+(b+p)) p)
      (headIn p b) (p+(b+p)) p)
    (inv : Γ ⊢[PRAAx] matEq (matMul B U (p+(b+p)) (p+(b+p)) (p+(b+p)))
      (identityMat (p+(b+p))) (p+(b+p)) (p+(b+p))) :
    Γ ⊢[PRAAx] matEq (matMul (midBlock B p b) (midBlock U p b) b b b) (identityMat b) b b := by
  let q := p+(b+p)
  let X := bodyIn p b
  have body := fixed_image (zeroMat p b) (identityMat b) (zeroMat p b) b iso fu
  have back := matEq_trans (matEq_symm (matMul_assoc B U X q q q b))
    (matEq_trans (matMul_congr_left X q q b inv) (matMul_id_left X q b))
  refine matEq_trans (matEq_symm (middle_image (firstBlock U X p b b) (midBlock U p b) b fb)) ?_
  exact matEq_trans (matMul_congr_right (midOut p b) b q b
    (matEq_trans (matMul_congr_right B q q b (matEq_symm body)) back))
    (mid_project _ _ _ p b b)

#print axioms middle_inverse

end LeanProofs.IPRA.Analysis.RationalSplitColumn
