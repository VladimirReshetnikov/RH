import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameRows

/-! # Restriction of a scalar congruence to a direct summand -/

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

open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalInversion (scaleMat_mul_left scaleMat_mul_right)

theorem restrict_level {L R m t s : PTm n}
    (split : Γ ⊢[PRAAx] matEq (matMul L R t m t) (identityMat t) t t)
    (h : Γ ⊢[PRAAx] matEq U (matAdd (identityMat m) (scaleMat s A m m) m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul L (matMul U R m m t) t m t)
      (matAdd (identityMat t) (scaleMat s (matMul L (matMul A R m m t) t m t) t t) t t) t t := by
  have right := matEq_trans (matMul_congr_left R m m t h)
    (matEq_trans (matMul_add_left _ _ R m m t)
      (matAdd_congr_matEq (matMul_id_left R m t) (scaleMat_mul_right s A R m m t)))
  exact matEq_trans (matMul_congr_right L t m t right)
    (matEq_trans (matMul_add_right L _ _ t m t)
      (matAdd_congr_matEq split (scaleMat_mul_left s L _ t m t)))

theorem midBlock_level {s : PTm n}
    (h : Γ ⊢[PRAAx] matEq U
      (matAdd (identityMat (p+(b+p))) (scaleMat s A (p+(b+p)) (p+(b+p)))
        (p+(b+p)) (p+(b+p))) (p+(b+p)) (p+(b+p))) :
    Γ ⊢[PRAAx] matEq (midBlock U p b)
      (matAdd (identityMat b) (scaleMat s (midBlock A p b) b b) b b) b b :=
  restrict_level (mid_project _ _ _ p b b) h

#print axioms midBlock_level

end LeanProofs.IPRA.Analysis.RationalSplitColumn
