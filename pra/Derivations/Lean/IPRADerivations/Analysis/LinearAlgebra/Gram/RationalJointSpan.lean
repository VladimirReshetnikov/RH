import IPRADerivations.Analysis.LinearAlgebra.Local.RationalJointImage

/-! # Integral columns, a left inverse and coordinates for the joint image lattice -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalImageIntersection

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalSaturation (reader)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L V G H P Q Y Z a b c m k p M : PTm n}

theorem joint_span
    (left : Γ ⊢[PRAAx] matEq (matMul L V p a p) (identityMat p) p p)
    (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] matEq (matMul G V b a p) (scaleMat (natCode M) (matMul P Y b m p) b p) b p)
    (second : Γ ⊢[PRAAx] matEq (matMul H V c a p) (scaleMat (natCode M) (matMul Q Z c k p) c p) c p) :
    let B := joint V G H P Q a b c m k p M
    let T := directSum P Q b c m k
    let r := rank T (b+c) (m+k)
    let A := tests (vcatMat G H b c a) T (b+c) (m+k) a
    let K := RationalScaledKernel.basis (matMul A (RationalSaturation.basis V a p) r a p) r p M
    let D := matMul (ratInv K p) (reader V a p) p p a
    let S := matMul (ratInv (matMul (reader V a p) V p a p) p) K p p p
    Γ ⊢[PRAAx] integerRect B a p ⋏ matEq (matMul D B p a p) (identityMat p) p p ⋏
      matEq (matMul V S a p p) B a p := by
  have h := construct left hm (joint_eq first second)
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (in_span (vcatMat G H b c a) (directSum P Q b c m k) (b+c) (m+k) M left))

#print axioms joint_span

end LeanProofs.IPRA.Analysis.RationalImageIntersection
