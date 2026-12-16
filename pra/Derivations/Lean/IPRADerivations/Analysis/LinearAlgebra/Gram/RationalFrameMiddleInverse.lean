import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMiddleProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameReverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameReverseLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMiddleMarked

/-! # Reverse the factorization and invert the induced middle map -/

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

variable {Q I N : PTm n}

open RationalBlockTriangular (matNeg subst_matNeg)

theorem reverse_factors
    (u : Γ ⊢[PRAAx] U.allowed W M R T p b s) (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (p+(b+p))))
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (p+(b+p))))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t) :
    Γ ⊢[PRAAx] V.factored U W M R T p b s Y X Z t := by
  have a := special_nonzero u.andE₁
  have b' := special_nonzero v.andE₁
  exact .andI (quotient_allowed u v)
    (.andI (right_reverse_fixed a b' nx ny f.andE₂.andE₁) (transition_factor X b' a ny))

def middleChange (U V : OrbitMap n) (X Y p b : PTm n) :=
  midBlock (rightFactor U.matrix V.matrix X Y (p+(b+p))) p b

theorem padded_inverse
    (u : Γ ⊢[PRAAx] U.allowed W M R T p b s) (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (lu : Γ ⊢[PRAAx] respects S S U.matrix (p+(b+p)) h)
    (lv : Γ ⊢[PRAAx] respects S S V.matrix (p+(b+p)) h)
    (x : Γ ⊢[PRAAx] padded S E X Z P O C D p b t d h)
    (y : Γ ⊢[PRAAx] padded S F Y Z P O C D p b t d h)
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric H p b) X Y A M (p+(b+p)))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t)
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (p+(b+p))))
    (iy : Γ ⊢[PRAAx] integerMatrix Y (p+(b+p)))
    (inv : Γ ⊢[PRAAx] integerMatrix (ratInv Y (p+(b+p))) (p+(b+p))) :
    Γ ⊢[PRAAx] matEq (matMul (U.middleChange V X Y p b) (V.middleChange U Y X p b) b b b)
      (identityMat b) b b := by
  have g := reverse_factors u v pair.andE₁ ny f
  have iso := right_atLevel (reverse_lift pair ny iy inv) g
  have fix := fixed_head_of_padded u v lu lv x y pair.andE₁ f.andE₂.andE₁
  have back := fixed_head_of_padded v u lv lu y x ny g.andE₂.andE₁
  exact middle_inverse iso.andE₂.andE₂ back fix
    (right_inverse (special_nonzero u.andE₁) (special_nonzero v.andE₁) pair.andE₁ ny)

#print axioms reverse_factors
#print axioms padded_inverse

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
