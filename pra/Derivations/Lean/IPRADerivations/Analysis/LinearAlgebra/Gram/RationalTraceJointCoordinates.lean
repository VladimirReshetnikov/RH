import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceJointProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMotionCoordinates

/-! # Level coordinates using both rows of the joint projection

Both transported rows vanish on the tested kernel. With one generator
slot per standard column the rank bound is automatic. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockRank (unstack_zero stack_zero)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (agrees kernel kernel_zero)
open RationalIntegralBlocks (integerRect integer_hcat integer_zero integer_identity integer_mul subst_integerRect)
open RationalIntegralPlane
open RationalIntegralProjection (rank rank_le)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : FrameModel n}
variable {P N A g u h X M m : PTm n}

theorem joint_coordinates_of_rank
    (chart : z.chart = coordinates P N g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(z.blocks+z.blocks))
    (ok : let r := z.blocks*h
          Γ ⊢[PRAAx] agrees M (z.testValues g u h N) (z.constraints (g*h) h (u*h)) (two*h) (r+r) (u*h))
    (bound : let d := u*h
             let r := z.blocks*h
             let F := matMul (jointProjection z.chart r h d) X (r+h) d d
             Γ ⊢[PRAAx] le (rank (matMul F (standardColumns (g*h) h r d) (r+h) d r) (r+h) r) m) :
    let d := u*h
    let r := z.blocks*h
    let C := jointProjection z.chart r h d
    let F := matMul C X (r+h) d d
    let L := generatorRows F (standardColumns (g*h) h r d) z.chart.dual (r+h) d r m
    let W := retain (monus g one*h) h (r+r)
    let G := positiveImage C X N g z.blocks h d (g*h) (r+h)
    let Y := frameImage C X g z.blocks h d (r+h) m
    let Q := vcatMat (z.constraints (g*h) h d) M (r+r) (two*h) d
    Γ ⊢[PRAAx] integerRect L m d ⋏
      agrees (matMul G W (r+h) (g*h) d) (matMul Y L (r+h) m d) Q (r+h) (r+r+two*h) d := by
  intro d r C F L W G Y Q
  let K := kernel Q (r+r+two*h) d
  have size : Γ ⊢[PRAAx] u*h ≐ g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [dim]; ipra_ring
  have neg := common_negative (z := z) (g := g) (u := u) hn (.eqRefl (u*h)) rfl ok
  have both := unstack_zero (unstack_zero (Γ := Γ) (kernel_zero Q (r+r+two*h) d)).andE₁
  have inv : Γ ⊢[PRAAx] matEq (matMul C (positiveAction A N g z.blocks h) (r+h) d d) C (r+h) d := by
    unfold C
    rw [chart]
    exact fixed_joint P N A pos size
  have eq : Γ ⊢[PRAAx] matEq (matMul C z.motion (r+h) d d) F (r+h) d := by
    rw [motion]
    exact matEq_trans (matEq_symm (matMul_assoc _ _ X (r+h) d d d)) (matMul_congr_left X _ _ _ inv)
  have moved := stack_zero (matEq_trans (matEq_symm (matMul_assoc z.chart.constraint z.motion K r d d d))
    both.andE₂) neg.andE₂
  have gone := matEq_trans (matMul_congr_left K _ _ _ (matEq_symm eq))
    (matEq_trans (matMul_assoc C z.motion K (r+h) d d d) moved)
  have images := computed_images (g := g) (t := z.blocks) (h := h) (N := N)
    (j := g*h) (C := C) (X := X) (rfl : G = _) (rfl : Y = _) bound
  have hz : Γ ⊢[PRAAx] matEq (matMul z.chart.negPart K h d d) (zeroMat h d) h d := neg.andE₁
  have hc : Γ ⊢[PRAAx] matEq (matMul z.chart.constraint K r d d) (zeroMat r d) r d := both.andE₁
  have integral : Γ ⊢[PRAAx] integerRect z.chart.dual r d := by
    rw [chart]
    unfold d
    ipra_rw [size] using [subst_integerRect]
    exact integer_mul (integer_hcat (integer_zero r r) (integer_identity r))
      (integer_hcat (integer_zero (r+r) (g*h+h)) (integer_identity (r+r)))
  rw [chart] at hz hc
  have recov := kernel_decomposition pos hn size hz hc
  rw [← chart] at recov
  exact read_generators integral images.andE₂ images.andE₁ gone recov

theorem joint_coordinates
    (chart : z.chart = coordinates P N g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(z.blocks+z.blocks))
    (ok : let r := z.blocks*h
          Γ ⊢[PRAAx] agrees M (z.testValues g u h N) (z.constraints (g*h) h (u*h)) (two*h) (r+r) (u*h))
    (room : Γ ⊢[PRAAx] le (z.blocks*h) m) :
    let d := u*h
    let r := z.blocks*h
    let C := jointProjection z.chart r h d
    let F := matMul C X (r+h) d d
    let L := generatorRows F (standardColumns (g*h) h r d) z.chart.dual (r+h) d r m
    let W := retain (monus g one*h) h (r+r)
    let G := positiveImage C X N g z.blocks h d (g*h) (r+h)
    let Y := frameImage C X g z.blocks h d (r+h) m
    let Q := vcatMat (z.constraints (g*h) h d) M (r+r) (two*h) d
    Γ ⊢[PRAAx] integerRect L m d ⋏
      agrees (matMul G W (r+h) (g*h) d) (matMul Y L (r+h) m d) Q (r+h) (r+r+two*h) d := by
  exact joint_coordinates_of_rank chart motion pos hn dim ok
    (le_trans (rank_le (matMul_id_right _ _ _)) room)

#print axioms joint_coordinates_of_rank
#print axioms joint_coordinates

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
