import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldKernelProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailAnnihilator

/-! # Change the annihilator of a column space to a field-linear one

The field scan supplies a retraction. Its complementary projection
kills the original columns and fixes every left annihilator on the
right. This allows a rational test to be recovered after a field test. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalInnerInverse (inverse)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matMul_sub_left matSub_self
  matSub_zero_right matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B d m u v h L w : PTm n}

namespace RationalInnerInverse

def residual (A C d m : PTm n) :=
  matSub (identityMat d) (matMul A C d m d) d d

theorem residual_fixed (C : PTm n)
    (nil : Γ ⊢[PRAAx] matEq (matMul L A w d m) (zeroMat w m) w m) :
    Γ ⊢[PRAAx] matEq (matMul L (residual A C d m) w d d) L w d := by
  have gone := matEq_trans (matEq_symm (matMul_assoc L A C w d m d))
    (matEq_trans (matMul_congr_left C w m d nil) (matMul_zero_left _ _ _ _))
  exact matEq_trans (matMul_sub_right _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq (matMul_id_right _ _ _) gone) (matSub_zero_right _ _ _))

#print axioms residual_fixed

end RationalInnerInverse

namespace RationalBlockRank

def leftProjection (A u v h : PTm n) :=
  RationalInnerInverse.residual A (fstT (scan A u v h v)) (u*h) (v*h)

theorem left_projection_field (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u u h (leftProjection A u v h) := by
  have alg := (isRatField_comm field).andE₁
  have row := (invariant field ha (le_refl v)).andE₁
  exact isBlockAlgMat_sub (isBlockAlgMat_id _ _ _ _ alg) (isBlockAlgMat_matMul alg ha row)

theorem left_projection_zero (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) :
    Γ ⊢[PRAAx] matEq (matMul (leftProjection A u v h) A (u*h) (u*h) (v*h))
      (zeroMat (u*h) (v*h)) (u*h) (v*h) := by
  have fix := fixes_all (invariant field ha (le_refl v)).andE₂.andE₁
  exact matEq_trans (matMul_sub_left _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq (matMul_id_left _ _ _) fix) (matSub_self _ _ _))

#print axioms left_projection_field
#print axioms left_projection_zero

end RationalBlockRank

namespace RationalTailSystem

theorem kills_of_system
    (nil : Γ ⊢[PRAAx] matEq (matMul L (system A B d w w) d d (w+w)) (zeroMat d (w+w)) d (w+w)) :
    Γ ⊢[PRAAx] kills L A d w ⋏ kills L B d w := by
  let K := system A B d w w
  let Q := test A B d w w
  have fix := RationalInnerInverse.residual_fixed (inverse K d (w+w)) nil
  have row {X : PTm n} (gone : Γ ⊢[PRAAx] kills Q X d w) : Γ ⊢[PRAAx] kills L X d w :=
    matEq_trans (matMul_congr_left X d d w (matEq_symm fix))
      (matEq_trans (matMul_assoc L Q X d d d w)
        (matEq_trans (matMul_congr_right L d d w gone) (RationalBlockTriangular.matMul_zero_right _ _ _ _)))
  have both := test_zero (Γ := Γ) A B d w w
  exact .andI (row both.andE₁) (row both.andE₂)

#print axioms kills_of_system

end RationalTailSystem
end LeanProofs.IPRA.Analysis
