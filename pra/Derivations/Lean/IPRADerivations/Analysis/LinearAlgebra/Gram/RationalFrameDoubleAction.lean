import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorAllowed

/-! # Two explicit admissible factors for congruent representatives in one class -/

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

open RationalSymmetricFactorization (symmetric positivePivots)

namespace OrbitMap

variable {U V : OrbitMap n} {R T s Z t J K r : PTm n}

def rightMap (U V : OrbitMap n) (X Y A p b : PTm n) :=
  readShear (rightFactor U.matrix V.matrix X Y (p+(b+p))) (U.rightStep V X A p b) p b

def doubleAction (L B : OrbitMap n) (W G M R T s J K r p b X Y : PTm n) :=
  let q := p+(b+p)
  L.allowed W M R T p b s ⋏ B.allowed G M J K p b r ⋏
    matEq (matMul (matMul L.matrix X q q q) B.matrix q q q) Y q q

theorem double_of_factored {C : PTm n}
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (hm : Γ ⊢[PRAAx] lt two M)
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric G p b) X Y A M (p+(b+p)))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t)
    (fix : Γ ⊢[PRAAx] matEq (matMul (rightFactor U.matrix V.matrix X Y (p+(b+p)))
      (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p)
    (ref : Γ ⊢[PRAAx] matEq (matMul Z C (p+(b+p)) t r)
      (stack J K (zeroMat p r) p b r) (p+(b+p)) r) :
    Γ ⊢[PRAAx] (V.quotient U p b).doubleAction (U.rightMap V X Y A p b) W G M R T s J K r p b X Y :=
  .andI f.andE₁ (.andI (readShear_allowed sg pg ig hm (right_atLevel pair f)
    fix (factor_fixed f.andE₂.andE₁ ref)) f.andE₂.andE₂)

#print axioms double_of_factored

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
