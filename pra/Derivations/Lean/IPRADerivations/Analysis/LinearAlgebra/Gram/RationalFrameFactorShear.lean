import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorSource

/-! # Read a level shear from its matrix and its integral increment -/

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

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_mul integer_neg integer_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {W G H L X Y D A B M q p b : PTm n}

open RationalBlockTriangular (matNeg)
open RationalDivision (rationalEq_trans)
open RationalSymmetricFactorization (symmetric positivePivots)

namespace OrbitMap

def readShear (B A p b : PTm n) : OrbitMap n :=
  let q := p+(b+p)
  ⟨B, A, firstBlock B (bodyIn p b) p b b, matNeg (firstBlock B (footIn p b) p b p) p p,
    matNeg (matMul (midOut p b) (matMul B (footIn p b) q q p) b q p) b p⟩

theorem readShear_allowed {R T s : PTm n}
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (hm : Γ ⊢[PRAAx] lt two M)
    (h : Γ ⊢[PRAAx] atLevel (metric G p b) (metric G p b) B A M (p+(b+p)))
    (fix : Γ ⊢[PRAAx] matEq (matMul B (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p)
    (ref : Γ ⊢[PRAAx] matEq (matMul B (stack R T (zeroMat p s) p b s) (p+(b+p)) (p+(b+p)) s)
      (stack R T (zeroMat p s) p b s) (p+(b+p)) s) :
    Γ ⊢[PRAAx] (readShear B A p b).allowed G M R T p b s := by
  have form := fixed_level_shear sg pg ig hm h.andE₂.andE₂ fix h.andE₁ h.andE₂.andE₁
  have det := rationalEq_trans (determinant_congr_matEq _ _ _ form) (det_shear _ _ _ p b)
  exact .andI (.andI h.andE₁ (.andI h.andE₂.andE₁ (.andI det h.andE₂.andE₂))) (.andI ref form)

#print axioms readShear_allowed

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
