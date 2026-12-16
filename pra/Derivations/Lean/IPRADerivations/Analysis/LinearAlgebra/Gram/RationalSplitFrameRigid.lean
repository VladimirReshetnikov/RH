import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelFreeness
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameExt
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameActions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameGram

/-! # The principal stabilizer of a split frame consists of shears -/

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

open RationalBlockPartitions (upper lower subst_upper subst_lower bot split_rows)
open RationalBlockTriangular (matEq_vcatMat matAdd_congr_matEq)
open RationalIntegralBlocks (integerRect integer_mul integer_identity integer_zero integer_hcat integer_vcat)

variable {G H U A M p b : PTm n}

open RationalBlockTriangular (matNeg subst_matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLatticeBox (level_free)
open RationalSymmetricFactorization (symmetric positivePivots)

def frameShear (U p b : PTm n) :=
  let q := p+(b+p)
  shear (firstBlock U (bodyIn p b) p b b) (matNeg (firstBlock U (footIn p b) p b p) p p)
    (matNeg (matMul (midOut p b) (matMul U (footIn p b) q q p) b q p) b p) p b

ipra_subst frameShear [subst_shear,subst_firstBlock,subst_bodyIn,subst_matNeg,
  subst_footIn,subst_matMul,subst_midOut]

theorem shear_of_mid_identity
    (iso : Γ ⊢[PRAAx] matEq (metricGram (metric G p b) U (p+(b+p)) (p+(b+p)))
      (metric H p b) (p+(b+p)) (p+(b+p)))
    (fix : Γ ⊢[PRAAx] matEq (matMul U (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p)
    (mid : Γ ⊢[PRAAx] matEq (midBlock U p b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq U (frameShear U p b) (p+(b+p)) (p+(b+p)) := by
  refine frame_ext (p := p) (b := b) (matEq_trans fix (matEq_symm (shear_head _ _ _ p b))) ?_ ?_
  · refine matEq_trans (fixed_image (zeroMat p b) (identityMat b) (zeroMat p b) b iso fix)
      (matEq_trans ?_ (matEq_symm (shear_body _ _ _ p b)))
    exact matEq_vcatMat (matEq_refl _ p b) (matEq_vcatMat mid (matEq_refl _ p b))
  exact matEq_trans (fixed_image (zeroMat p p) (zeroMat b p) (identityMat p) p iso fix)
    (matEq_symm (shear_foot _ _ _ p b))

theorem fixed_level_shear
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (hm : Γ ⊢[PRAAx] lt two M)
    (iso : Γ ⊢[PRAAx] matEq (metricGram (metric G p b) U (p+(b+p)) (p+(b+p)))
      (metric G p b) (p+(b+p)) (p+(b+p)))
    (fix : Γ ⊢[PRAAx] matEq (matMul U (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p)
    (inc : Γ ⊢[PRAAx] integerMatrix A (p+(b+p)))
    (lev : Γ ⊢[PRAAx] matEq U (matAdd (identityMat (p+(b+p)))
      (scaleMat (natCode M) A (p+(b+p)) (p+(b+p))) (p+(b+p)) (p+(b+p))) (p+(b+p)) (p+(b+p))) :
    Γ ⊢[PRAAx] matEq U (frameShear U p b) (p+(b+p)) (p+(b+p)) := by
  apply shear_of_mid_identity iso fix
  exact level_free (A := midBlock A p b) sg pg ig hm
    ((midBlock_integral (p := p) (b := b) inc).andI ((midBlock_level lev).andI
      (midBlock_gram iso fix)))

#print axioms shear_of_mid_identity
#print axioms fixed_level_shear

end LeanProofs.IPRA.Analysis.RationalSplitColumn
