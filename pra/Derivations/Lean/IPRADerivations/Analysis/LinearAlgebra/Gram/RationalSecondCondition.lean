import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointDiscriminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreimageCost
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageObstruction

/-! # Cost of imposing the second image condition

Suppose the second map on the first lattice factors through M W.
If the columns of W A lie in the second target lattice and A is
nonsingular, changing columns by the preimage basis imposes the
second condition at a cost of at most |det A| in the index. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalImageIntersection (transport)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralSplitting (after_change)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V G H P Q J a b c m k p M D I : PTm n}
variable {B U C Y W A X K q : PTm n}

theorem JointLower.cost (low : JointLower Γ V G H P Q J a b c m k p M D)
    (ib : Γ ⊢[PRAAx] integerRect B a p)
    (inv : Γ ⊢[PRAAx] matEq (matMul U B p a p) (identityMat p) p p)
    (span : Γ ⊢[PRAAx] matEq (matMul V C a p p) B a p)
    (iy : Γ ⊢[PRAAx] integerRect Y m p)
    (first : Γ ⊢[PRAAx] matEq (matMul G B b a p) (scaleMat (natCode M) (matMul P Y b m p) b p) b p)
    (ia : Γ ⊢[PRAAx] integerMatrix A q) (na : Γ ⊢[PRAAx] nonzero (determinant A q))
    (cap : Γ ⊢[PRAAx] le (magnitude (determinant A q)) I)
    (ix : Γ ⊢[PRAAx] integerRect X q p) (ik : Γ ⊢[PRAAx] integerRect K k q)
    (eq : Γ ⊢[PRAAx] matEq (matMul H B c a p) (scaleMat (natCode M) (matMul W X c q p) c p) c p)
    (back : Γ ⊢[PRAAx] matEq (matMul W A c q q) (matMul Q K c k q) c q) :
    Γ ⊢[PRAAx] le (D*denominatorOf (disc J B a p)) (pw I two*magnitude (disc J B a p)) := by
  let S := RationalLatticePreimage.basis A X q p
  have h := RationalLatticePreimage.spec ix ia na
  have second := RationalLatticePreimage.image ia na ix ik eq back
  have is := h.andE₁
  have ns := h.andE₂.andE₁
  have bound := le_trans h.andE₂.andE₂.andE₂.andE₂.andE₂ cap
  have cols := matEq_trans (matEq_symm (matMul_assoc V C S a p p p))
    (matMul_congr_left S a p p span)
  exact preimage_cost is bound (low (integer_mul ib is) (after_change inv ns) cols
    (integer_mul iy is) second.andE₁ (transport S p first) second.andE₂)

#print axioms JointLower.cost

end LeanProofs.IPRA.Analysis.RationalCommonIndex
