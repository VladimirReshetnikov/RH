import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairIsometry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # A change of coordinates between families with the same scaled Gram matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalLevelBasis (cancel_scale)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_scale_metric)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing pairing_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H Z W T U N b h : PTm n}

theorem pair_proportional (hn : Γ ⊢[PRAAx] le one N)
    (xx : Γ ⊢[PRAAx] matEq (pairing H Z Z b h) (matMul T (border N h) h h h) h h)
    (yy : Γ ⊢[PRAAx] matEq (pairing H W W b h) (matMul T (border N h) h h h) h h)
    (prop : Γ ⊢[PRAAx] matEq W (matMul Z U b h h) b h) :
    Γ ⊢[PRAAx] matEq (metricGram T U h h) T h h := by
  have scale := matEq_trans (scaleMat_mul_left (Γ := Γ) (natCode N) T (identityMat h) h h h)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right T h h))
  have change := pairing_isometry H (scaleMat (natCode N) T h h) Z U U b h h (matEq_trans xx scale)
  apply cancel_scale hn
  exact matEq_trans (matEq_symm (metricGram_scale_metric _ T U h h))
    (matEq_trans change (matEq_trans (metricGram_congr_matEq (matEq_refl H b b) (matEq_symm prop))
      (matEq_trans yy scale)))

#print axioms pair_proportional

end LeanProofs.IPRA.Analysis.RationalSelectedTests
