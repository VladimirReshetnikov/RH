import IPRADerivations.Analysis.LinearAlgebra.Local.RationalJointImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFactors

/-! # The discriminant of a joint image lattice is a nonzero integer

The joint construction produces integral columns with a rational
left inverse. An integral positive definite form has nonsingular
integral Gram matrix on any such family. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDualRetraction (integer_transpose)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J L a p : PTm n}

theorem RationalGramFactors.integral_disc {B : PTm n}
    (ij : Γ ⊢[PRAAx] integerMatrix J a)
    (sj : Γ ⊢[PRAAx] symmetric J a) (pj : Γ ⊢[PRAAx] positivePivots J a)
    (ib : Γ ⊢[PRAAx] integerRect B a p)
    (left : Γ ⊢[PRAAx] matEq (matMul L B p a p) (identityMat p) p p) :
    Γ ⊢[PRAAx] le one (magnitude (disc J B a p)) ⋏ denominatorOf (disc J B a p) ≐ one := by
  have pos := positivePivots_metricGram_of_leftInv J L B a p sj pj left
  have gram := integer_mul (integer_mul (integer_transpose ib) ij) ib
  exact .andI (symmetric_positive_nonzero _ p (metricGram_symmetric J B a p sj) pos)
    (determinant_denominator_one (metricGram J B a p) p gram)

namespace RationalImageIntersection

variable {V G H P Q Y Z b c m k M : PTm n}

theorem joint_integral
    (ij : Γ ⊢[PRAAx] integerMatrix J a)
    (sj : Γ ⊢[PRAAx] symmetric J a) (pj : Γ ⊢[PRAAx] positivePivots J a)
    (left : Γ ⊢[PRAAx] matEq (matMul L V p a p) (identityMat p) p p)
    (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] matEq (matMul G V b a p) (scaleMat (natCode M) (matMul P Y b m p) b p) b p)
    (second : Γ ⊢[PRAAx] matEq (matMul H V c a p) (scaleMat (natCode M) (matMul Q Z c k p) c p) c p) :
    let B := joint V G H P Q a b c m k p M
    Γ ⊢[PRAAx] le one (magnitude (disc J B a p)) ⋏ denominatorOf (disc J B a p) ≐ one := by
  have h := construct left hm (joint_eq first second)
  exact RationalGramFactors.integral_disc ij sj pj h.andE₁ h.andE₂.andE₁

#print axioms joint_integral

end RationalImageIntersection
end LeanProofs.IPRA.Analysis
