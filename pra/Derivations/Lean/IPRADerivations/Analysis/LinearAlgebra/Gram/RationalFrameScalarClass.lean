import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarSpan

/-! # Compare the middle forms of two padded lifts before identifying the classes -/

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

variable {S E F P O C h d : PTm n}

theorem padded_middle
    (u : Γ ⊢[PRAAx] U.allowed W M R T p b s) (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (lu : Γ ⊢[PRAAx] respects S S U.matrix (p+(b+p)) h)
    (lv : Γ ⊢[PRAAx] respects S S V.matrix (p+(b+p)) h)
    (x : Γ ⊢[PRAAx] padded S E X Z P O C D p b t d h)
    (y : Γ ⊢[PRAAx] padded S F Y Z P O C D p b t d h)
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric H p b) X Y A M (p+(b+p)))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t) :
    let B := rightFactor U.matrix V.matrix X Y (p+(b+p))
    Γ ⊢[PRAAx] atLevel G H (midBlock B p b) (midBlock (U.rightStep V X A p b) p b) M b :=
  induced_middle pair f (fixed_head_of_padded u v lu lv x y pair.andE₁ f.andE₂.andE₁)

#print axioms padded_middle

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
