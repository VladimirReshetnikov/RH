import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonLattice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalJointImage

/-! # A common discriminant bound for two image conditions

The same discriminant controls every independent integral family
in the given span satisfying both conditions. The order in which
we impose the two conditions is immaterial. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalGramFactors (disc)
open RationalImageIntersection (recover joint joint_eq)
open RationalIntegralBlocks (integerRect integer_vcat)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V L G H P Q J a b c m k p M D : PTm n}

/-- A rule for applying a lower estimate to any particular pair of witnesses.
The parameters of each instance are terms in the original context. -/
def JointLower (Γ : List (Fm PTm n)) (V G H P Q J a b c m k p M D : PTm n) : Prop :=
  ∀ {B U C Y Z : PTm n},
    (Γ ⊢[PRAAx] integerRect B a p) →
    (Γ ⊢[PRAAx] matEq (matMul U B p a p) (identityMat p) p p) →
    (Γ ⊢[PRAAx] matEq (matMul V C a p p) B a p) →
    (Γ ⊢[PRAAx] integerRect Y m p) → (Γ ⊢[PRAAx] integerRect Z k p) →
    (Γ ⊢[PRAAx] matEq (matMul G B b a p) (scaleMat (natCode M) (matMul P Y b m p) b p) b p) →
    (Γ ⊢[PRAAx] matEq (matMul H B c a p) (scaleMat (natCode M) (matMul Q Z c k p) c p) c p) →
    (Γ ⊢[PRAAx] le (D*denominatorOf (disc J B a p)) (magnitude (disc J B a p)))

theorem JointLower.swap (h : JointLower Γ V G H P Q J a b c m k p M D) :
    JointLower Γ V H G Q P J a c b k m p M D := by
  intro B U C Z Y ib inv span iz iy second first
  exact h ib inv span iy iz first second

theorem joint_lower
    (left : Γ ⊢[PRAAx] matEq (matMul L V p a p) (identityMat p) p p)
    (hm : Γ ⊢[PRAAx] le one M)
    (low : let B := joint V G H P Q a b c m k p M
      Γ ⊢[PRAAx] le (D*denominatorOf (disc J B a p)) (magnitude (disc J B a p))) :
    JointLower Γ V G H P Q J a b c m k p M D := by
  intro B U C Y Z ib inv span iy iz first second
  have h := recover left hm ib (integer_vcat iy iz) span (joint_eq first second)
  have back := matEq_trans (matMul_assoc _ _ _ p a p p)
    (matEq_trans (matMul_congr_right _ p a p h.andE₂) inv)
  have gram := metricGram_congr_matEq (matEq_refl J a a) (matEq_symm h.andE₂)
  have init := le_congr (.eqRefl _) (one_mul _).eqSymm low
  exact le_congr (.eqRefl _) (one_mul _) (sublattice J J _ B _ a a p gram h.andE₁
    (nonzero_det_of_left_inverse _ _ p back) init)

#print axioms joint_lower

end LeanProofs.IPRA.Analysis.RationalCommonIndex
