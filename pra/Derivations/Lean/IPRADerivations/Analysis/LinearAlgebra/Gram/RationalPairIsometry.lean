import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Pairing blocks for two isometric families

A single coordinate map determines the first diagonal and the mixed
block. The isometry transports the diagonal to the second family. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBorderScale (border)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing pairing_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H F W Z T L U N b h : PTm n}

theorem pair_coord
    (row : Γ ⊢[PRAAx] matEq (forms H Z b h)
      (matMul (scaleMat (natCode N) T h h) L h h b) h b)
    (coord : Γ ⊢[PRAAx] matEq (matMul L W h b h) U h h) :
    Γ ⊢[PRAAx] matEq (pairing H Z W b h)
      (matMul T (scaleMat (natCode N) U h h) h h h) h h := by
  let S := scaleMat (natCode N) T h h
  refine matEq_trans (matMul_congr_left W h b h row) (matEq_trans (matMul_assoc S L W h h b h) ?_)
  exact matEq_trans (matMul_congr_right S h h h coord)
    (matEq_trans (scaleMat_mul_right _ _ _ h h h) (matEq_symm (scaleMat_mul_left _ _ _ h h h)))

theorem pair_isometry
    (iso : Γ ⊢[PRAAx] matEq (metricGram H F b b) H b b)
    (image : Γ ⊢[PRAAx] matEq (matMul F W b b h) Z b h)
    (row : Γ ⊢[PRAAx] matEq (forms H Z b h)
      (matMul (scaleMat (natCode N) T h h) L h h b) h b)
    (unit : Γ ⊢[PRAAx] matEq (matMul L Z h b h) (identityMat h) h h)
    (coord : Γ ⊢[PRAAx] matEq (matMul L W h b h) U h h) :
    Γ ⊢[PRAAx] matEq (pairing H Z Z b h) (matMul T (border N h) h h h) h h ⋏
      matEq (pairing H Z W b h) (matMul T (scaleMat (natCode N) U h h) h h h) h h ⋏
      matEq (pairing H W W b h) (matMul T (border N h) h h h) h h := by
  have diag := pair_coord row unit
  have move := matEq_trans (pairing_isometry H H F W W b b h iso)
    (metricGram_congr_matEq (matEq_refl H b b) image)
  exact .andI diag (.andI (pair_coord row coord) (matEq_trans move diag))

#print axioms pair_coord
#print axioms pair_isometry

end LeanProofs.IPRA.Analysis.RationalSelectedTests
