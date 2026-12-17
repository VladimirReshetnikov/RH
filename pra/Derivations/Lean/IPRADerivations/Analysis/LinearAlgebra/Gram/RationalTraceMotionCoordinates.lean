import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLevelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonNegative
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePositiveAction

/-! # Integral generator rows for a transported frame

The original and moved constraints kill the common kernel. Removing
the positive transport from the moved constraint leaves exactly the
projection used to compute both frame images. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (agrees kernel kernel_zero)
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : FrameModel n}
variable {P N A g u h X K b M m : PTm n}

theorem motion_coordinates
    (chart : z.chart = coordinates P N g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(z.blocks+z.blocks))
    (hz : Γ ⊢[PRAAx] matEq (matMul z.chart.negPart K h (u*h) b) (zeroMat h b) h b)
    (both : let r := z.blocks*h
            Γ ⊢[PRAAx] matEq (matMul (z.constraints (g*h) h (u*h)) K (r+r) (u*h) b)
              (zeroMat (r+r) b) (r+r) b)
    (bound : let d := u*h
             let r := z.blocks*h
             let F := matMul z.chart.constraint X r d d
             Γ ⊢[PRAAx] le (rank (matMul F (standardColumns (g*h) h r d) r d r) r r) m) :
    let d := u*h
    let r := z.blocks*h
    let F := matMul z.chart.constraint X r d d
    let L := generatorRows F (standardColumns (g*h) h r d) z.chart.dual r d r m
    let W := retain (monus g one*h) h (r+r)
    let G := positiveImage z.chart.constraint X N g z.blocks h d (g*h) r
    let Y := frameImage z.chart.constraint X g z.blocks h d r m
    Γ ⊢[PRAAx] integerRect L m d ⋏
      matEq (matMul (matMul G W r (g*h) d) K r d b) (matMul (matMul Y L r m d) K r d b) r b := by
  intro d r F L W G Y
  have size : Γ ⊢[PRAAx] u*h ≐ g*h+h+(z.blocks*h+z.blocks*h) := by
    ipra_rw [dim]
    ipra_ring
  have inv : Γ ⊢[PRAAx] matEq (matMul z.chart.constraint (positiveAction A N g z.blocks h)
      r d d) z.chart.constraint r d := by
    rw [chart]
    exact fixed_constraint (middleChange P N (monus g one*h) h) A _ size
  have eq : Γ ⊢[PRAAx] matEq (matMul z.chart.constraint z.motion r d d) F r d := by
    rw [motion]
    exact matEq_trans (matEq_symm (matMul_assoc _ _ X r d d d)) (matMul_congr_left X r d d inv)
  have ker := unstack_zero both
  have gone := matEq_trans (matMul_congr_left K r d b (matEq_symm eq)) ker.andE₂
  have hc : Γ ⊢[PRAAx] matEq (matMul z.chart.constraint K r d b) (zeroMat r b) r b := ker.andE₁
  have images := computed_images (g := g) (t := z.blocks) (h := h) (N := N)
    (j := g*h) (C := z.chart.constraint) (X := X) (rfl : G = _) (rfl : Y = _) bound
  rw [chart] at hz hc
  have result := level_coordinates pos hn size hz hc gone images.andE₂ images.andE₁
  unfold L
  rw [chart]
  exact result

theorem common_coordinates
    (chart : z.chart = coordinates P N g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(z.blocks+z.blocks))
    (ok : let r := z.blocks*h
          Γ ⊢[PRAAx] agrees M (z.testValues g u h N) (z.constraints (g*h) h (u*h)) (two*h) (r+r) (u*h))
    (bound : let d := u*h
             let r := z.blocks*h
             let F := matMul z.chart.constraint X r d d
             Γ ⊢[PRAAx] le (rank (matMul F (standardColumns (g*h) h r d) r d r) r r) m) :
    let d := u*h
    let r := z.blocks*h
    let F := matMul z.chart.constraint X r d d
    let L := generatorRows F (standardColumns (g*h) h r d) z.chart.dual r d r m
    let W := retain (monus g one*h) h (r+r)
    let G := positiveImage z.chart.constraint X N g z.blocks h d (g*h) r
    let Y := frameImage z.chart.constraint X g z.blocks h d r m
    let Q := vcatMat (z.constraints (g*h) h d) M (r+r) (two*h) d
    Γ ⊢[PRAAx] integerRect L m d ⋏
      agrees (matMul G W r (g*h) d) (matMul Y L r m d) Q r (r+r+two*h) d := by
  intro d r F L W G Y Q
  have neg := common_negative (z := z) (g := g) (u := u) hn (.eqRefl (u*h)) rfl ok
  have both := (unstack_zero (Γ := Γ) (kernel_zero (vcatMat (z.constraints (g*h) h d) M
    (r+r) (two*h) d) (r+r+two*h) d)).andE₁
  exact motion_coordinates chart motion pos hn dim neg.andE₁ both bound

#print axioms motion_coordinates
#print axioms common_coordinates

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
