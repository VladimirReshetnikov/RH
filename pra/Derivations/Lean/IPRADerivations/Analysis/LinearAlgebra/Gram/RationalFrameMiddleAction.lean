import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameZeroTail

/-! # Action on the middle coordinates of a vector with zero last block -/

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

open RationalBlockTriangular (matMul_zero_left matAdd_zero_left matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_right)

variable {B p b J K r : PTm n}

theorem middle_image (J K r : PTm n)
    (fix : Γ ⊢[PRAAx] matEq (matMul B (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (midOut p b)
      (matMul B (stack J K (zeroMat p r) p b r) q q r) b q r)
      (matMul (midBlock B p b) K b b r) b r := by
  intro q
  let L := matMul (midOut p b) B b q q
  have zero := matEq_trans (matMul_assoc (midOut p b) B (headIn p b) b q q p)
    (matEq_trans (matMul_congr_right _ b q p fix) (mid_project _ _ _ p b p))
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ b q q r))
    (matEq_trans (matMul_congr_right L b q r (stack_zero_tail J K p b r)) ?_)
  refine matEq_trans (matMul_add_right L _ _ b q r)
    (matEq_trans (matAdd_congr_matEq ?_ ?_) (matAdd_zero_left _ b r))
  · exact matEq_trans (matEq_symm (matMul_assoc L _ J b q p r))
      (matEq_trans (matMul_congr_left J b p r zero) (matMul_zero_left b p r J))
  exact matEq_trans (matEq_symm (matMul_assoc L _ K b q b r))
    (matMul_congr_left K b b r (matMul_assoc _ _ _ b q q b))

theorem middle_fixed
    (fix : Γ ⊢[PRAAx] matEq (matMul B (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p)
    (ref : Γ ⊢[PRAAx] matEq (matMul B (stack J K (zeroMat p r) p b r) (p+(b+p)) (p+(b+p)) r)
      (stack J K (zeroMat p r) p b r) (p+(b+p)) r) :
    Γ ⊢[PRAAx] matEq (matMul (midBlock B p b) K b b r) K b r :=
  matEq_trans (matEq_symm (middle_image J K r fix))
    (matEq_trans (matMul_congr_right _ b (p+(b+p)) r ref) (mid_project J K _ p b r))

#print axioms middle_image
#print axioms middle_fixed

end LeanProofs.IPRA.Analysis.RationalSplitColumn
