import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedRight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedTruncation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedFactor

/-! # Removing an auxiliary scalar and the padding from a difference

The relation D Y = I ⊗ δ can be supplied by an adjugate. No
commutation assumption on D or Y is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq matKron_id)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric regRep subst_regRep regRep_algMul
  isRatAlg isCommRatAlg subst_isRatAlg inRegAlg subst_inRegAlg algCoords regRep_congr_matEq stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a W D A B V X Y v N h j m r z : PTm n}
variable {G M T p δ J : PTm n}
open RationalIntegralBlocks (integerRect integerBasis integer_mul)
open RationalMatrixTraceAndProjectors (matSub)
open RationalLocalInversion (scaleMat)
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

theorem reduce_difference (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (reg : Γ ⊢[PRAAx] inRegAlg E a h W)
    (hd : Γ ⊢[PRAAx] matEq (matMul D Y (N*h) (N*h) (N*h)) (blockMetric δ N h) (N*h) (N*h))
    (hw : Γ ⊢[PRAAx] matEq W (scaleMat (natCode M) δ h h) h h)
    (basis : Γ ⊢[PRAAx] integerBasis E h)
    (iv : Γ ⊢[PRAAx] integerRect V (v*h) N) (id' : Γ ⊢[PRAAx] integerRect D (N*h) (N*h))
    (sg : Γ ⊢[PRAAx] symmetric G (v*h)) (pg : Γ ⊢[PRAAx] positivePivots G (v*h))
    (ig : Γ ⊢[PRAAx] integerMatrix G (v*h)) (small : Γ ⊢[PRAAx] lt (num 4*T) (M*M))
    (nz : Γ ⊢[PRAAx] nonzero (determinant Y (N*h)))
    (ha : Γ ⊢[PRAAx] tailShort G (matMul (linear E A v N h) (ratInv Y (N*h)) (v*h) (N*h) (N*h))
      (v*h) (N*h) p T)
    (hb : Γ ⊢[PRAAx] tailShort G (matMul (linear E B v N h) (ratInv Y (N*h)) (v*h) (N*h) (N*h))
      (v*h) (N*h) p T)
    (top : Γ ⊢[PRAAx] agreeTop Y (linear E J N N h) p (N*h))
    (eq : Γ ⊢[PRAAx] matEq (matSub A B (v*h) N)
      (matMul (blockMetric W v h) V (v*h) (v*h) N) (v*h) N) :
    let Z := paddedFactor E V D v N h
    Γ ⊢[PRAAx] integerRect Z (v*h) (N*h) ⋏ matEq (matSub A B (v*h) N)
      (matMul Z (scaleMat (natCode M) J (N*h) N) (v*h) (N*h) N) (v*h) N := by
  have iz := factor_integer basis iv id'
  have product := factor_difference alg reg hd hw eq
  exact .andI iz (restrict_product alg.andE₁ (truncate_short sg pg ig iz small nz ha hb top product))

#print axioms reduce_difference

end LeanProofs.IPRA.Analysis.RationalSplitColumn
