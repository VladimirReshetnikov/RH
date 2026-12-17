import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonNegative

/-! # What the common test kernel tells us about the two outputs

A difference row equates the images. The moving tests kill the
selected coordinate of the input and of this common image. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left)
open RationalMetricPairing (matEq_of_matSub_zero)
open RationalSelectedTests (forms stackRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V Z A R h b e w : PTm n}

theorem RationalSelectedTests.common_rows (rows : Γ ⊢[PRAAx] e ≐ h+h)
    (read : Γ ⊢[PRAAx] matEq R (stackRows A U h b) e b)
    (kill : Γ ⊢[PRAAx] matEq (matMul (vcatMat (matSub U V b b) R b e b) Z (b+e) b w)
      (zeroMat (b+e) w) (b+e) w) :
    Γ ⊢[PRAAx] matEq (matMul U Z b b w) (matMul V Z b b w) b w ⋏
      matEq (matMul A Z h b w) (zeroMat h w) h w ⋏
      matEq (matMul A (matMul U Z b b w) h b w) (zeroMat h w) h w := by
  have both := unstack_zero kill
  have pair := matEq_trans (matMul_congr_left Z e b w (matEq_symm read)) both.andE₂
  ipra_rw [rows] at pair using [subst_matEq,subst_matMul,subst_zeroMat]
  have tests := unstack_zero pair
  exact .andI (matEq_of_matSub_zero (matEq_trans (matEq_symm (matMul_sub_left U V Z b b w)) both.andE₁))
    (.andI tests.andE₁ (matEq_trans (matEq_symm (matMul_assoc A U Z h b b w)) tests.andE₂))

namespace PairedDiscriminants.TraceProgram

theorem common_tests {p : TraceProgram n} {N : PTm n}
    (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (act : Γ ⊢[PRAAx] p.action N h U)
    (kill : let b := (p.g+one)*h
            let e := two*h
            let R := forms (p.metric N h) ((p.moving U N h).tests h) b e
            Γ ⊢[PRAAx] matEq (matMul (vcatMat (matSub U V b b) R b e b) Z (b+e) b w)
              (zeroMat (b+e) w) (b+e) w) :
    let b := (p.g+one)*h
    let A := FrameModel.scaledReader p.g h N
    Γ ⊢[PRAAx] matEq (matMul U Z b b w) (matMul V Z b b w) b w ⋏
      matEq (matMul A Z h b w) (zeroMat h w) h w ⋏
      matEq (matMul A (matMul U Z b b w) h b w) (zeroMat h w) h w := by
  have facts := of_action hn field act
  have read := (p.moving U N h).test_rows (.eqRefl _) (.eqRefl _)
    facts.andE₁.andE₂.andE₂.andE₁ facts.andE₂.andE₁
  exact RationalSelectedTests.common_rows (by ipra_ring) read kill

#print axioms common_tests
#print axioms RationalSelectedTests.common_rows

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis
