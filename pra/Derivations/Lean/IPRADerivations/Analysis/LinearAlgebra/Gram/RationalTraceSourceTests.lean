import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNegativeTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceProjection

/-! # Express both scaled test rows on the original motion

Let B denote the integral negative projection. The two row blocks
are B X and B. In particular neither the positive correction nor
the similarity matrix enters the resulting index test. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matEq_vcatMat)
open RationalDivision (rationalEq_refl)
open RationalIntegralPlane (coordinates positiveAction fixed_negative scaled_projection negativeProjection)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMetricGraph (reader last_coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {N g h u X P A b k d : PTm n}

def projectionRows (X N g t h d : PTm n) :=
  let B := negativeProjection N (monus g one*h) (g*h) h (t*h)
  vcatMat (matMul B X h d d) B h h d

private theorem scaled_read (W Y : PTm n) (dim : Γ ⊢[PRAAx] b ≐ k+h) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode N) (reader k h) h b)
      (vcatMat W Y k h d) h b d) (scaleMat (natCode N) Y h d) h d :=
  matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _)
    (last_coordinate dim (matEq_refl (vcatMat W Y k h d) b d)))

theorem FrameModel.source_tests {z : FrameModel n}
    (chart : z.chart = coordinates P N g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one g)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(z.blocks+z.blocks))
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (z.testValues g u h N) (projectionRows X N g z.blocks h (u*h)) (h+h) (u*h) := by
  let d := u*h
  let x := coordinates P N g z.blocks h
  let T := positiveAction A N g z.blocks h
  have dim : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := by
    have e := (eq_add_of_le pos).eqTrans (add_comm _ _)
    exact (congrMul e (.eqRefl h)).eqTrans (by ipra_ring)
  have width : Γ ⊢[PRAAx] d ≐ g*h+h+(z.blocks*h+z.blocks*h) := by
    unfold d; ipra_rw [size]; ipra_ring
  have fixed : Γ ⊢[PRAAx] matEq (matMul x.negPart T h d d) x.negPart h d := by
    ipra_rw [width] using [subst_matEq,subst_matMul]
    exact fixed_negative P N A (z.blocks*h) dim
  have row := matEq_trans (matEq_symm (matMul_assoc x.negPart T X h d d d))
    (matMul_congr_left X h d d fixed)
  have eq := scaled_projection P pos width hn
  have moved := matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode N)) row)
    (matEq_trans (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) (matMul_congr_left X h d d eq))
  have b : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  unfold testValues projected reversed
  rw [chart,motion]
  exact matEq_vcatMat (matEq_trans (scaled_read _ _ b) moved) (matEq_trans (scaled_read _ _ b) eq)

#print axioms FrameModel.source_tests

end LeanProofs.IPRA.Analysis.PairedDiscriminants
