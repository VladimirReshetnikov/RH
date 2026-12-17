import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionColumns

/-! # Recover the original coordinates on both sides of a section

On a tested section, exchanging the negative blocks does not affect
either projection. Both the lift and its image satisfy the original
constraint and have zero negative coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open RationalBlockRank (unstack_zero stack_zero)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_vcat_left matEq_vcatMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : FrameModel n}
variable {N g u h w X Y Z : PTm n}

theorem exchange_zero {p b d : PTm n} (dim : Γ ⊢[PRAAx] b ≐ p+h)
    (src : Γ ⊢[PRAAx] matEq (matMul z.chart.negPart X h d w) (zeroMat h w) h w)
    (tgt : Γ ⊢[PRAAx] matEq (matMul z.chart.negPart (matMul z.motion X d d w) h d w)
      (zeroMat h w) h w) :
    let D := z.original p h d
    Γ ⊢[PRAAx] matEq (matMul D X b d w) (matMul (z.projected p h d) X b d w) b w ⋏
      matEq (matMul D (matMul z.motion X d d w) b d w)
        (matMul (z.reversed p h d) X b d w) b w := by
  intro D
  have same := matEq_trans tgt (matEq_symm src)
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  refine .andI (matEq_trans (matMul_vcat_left _ _ X p h d w) ?_)
    (matEq_trans (matMul_vcat_left _ _ _ p h d w) ?_)
  · exact matEq_trans (matEq_vcatMat (matEq_refl _ p w)
      (matEq_symm (matEq_trans (matMul_assoc _ _ X h d d w) same)))
      (matEq_symm (matMul_vcat_left _ _ X p h d w))
  exact matEq_trans (matEq_vcatMat (matEq_symm (matMul_assoc _ _ X p d d w)) same)
    (matEq_symm (matMul_vcat_left _ _ X p h d w))

def reads (z : FrameModel n) (X Z g u h w : PTm n) :=
  let b := (g+one)*h
  let d := u*h
  let r := z.blocks*h
  matEq (matMul z.chart.constraint X r d w) (zeroMat r w) r w ⋏
    matEq (matMul z.chart.negPart X h d w) (zeroMat h w) h w ⋏
    matEq (matMul (z.original (g*h) h d) X b d w) Z b w

theorem section_read (hn : Γ ⊢[PRAAx] le one N)
    (ker : let r := z.blocks*h
           Γ ⊢[PRAAx] matEq (matMul (z.constraints (g*h) h (u*h)) X (r+r) (u*h) w)
             (zeroMat (r+r) w) (r+r) w)
    (src : Γ ⊢[PRAAx] matEq (matMul (z.projected (g*h) h (u*h)) X ((g+one)*h) (u*h) w) Z ((g+one)*h) w)
    (tgt : Γ ⊢[PRAAx] matEq (matMul (z.reversed (g*h) h (u*h)) X ((g+one)*h) (u*h) w) Y ((g+one)*h) w)
    (zs : Γ ⊢[PRAAx] matEq (matMul (scaledReader g h N) Z h ((g+one)*h) w) (zeroMat h w) h w)
    (ys : Γ ⊢[PRAAx] matEq (matMul (scaledReader g h N) Y h ((g+one)*h) w) (zeroMat h w) h w) :
    Γ ⊢[PRAAx] z.reads X Z g u h w ⋏ z.reads (matMul z.motion X (u*h) (u*h) w) Y g u h w := by
  let b := (g+one)*h
  let d := u*h
  let R := scaledReader g h N
  have vals : Γ ⊢[PRAAx] matEq (matMul (z.testValues g u h N) X (two*h) d w)
      (zeroMat (two*h) w) (two*h) w := by
    have rows : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
    ipra_rw [rows] using [subst_matEq,subst_matMul,subst_zeroMat]
    exact stack_zero (matEq_trans (matMul_assoc R _ X h b d w)
      (matEq_trans (matMul_congr_right R h b w src) zs))
      (matEq_trans (matMul_assoc R _ X h b d w) (matEq_trans (matMul_congr_right R h b w tgt) ys))
  have neg := negatives_zero (z := z) (g := g) (u := u) hn vals
  have dim : Γ ⊢[PRAAx] b ≐ g*h+h := by unfold b; ipra_ring
  have read := exchange_zero (z := z) dim neg.andE₁ neg.andE₂
  have both := unstack_zero ker
  exact .andI (.andI both.andE₁ (.andI neg.andE₁ (matEq_trans read.andE₁ src)))
    (.andI (matEq_trans (matEq_symm (matMul_assoc _ _ X (z.blocks*h) d d w)) both.andE₂)
      (.andI neg.andE₂ (matEq_trans read.andE₂ tgt)))

#print axioms exchange_zero
#print axioms section_read

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
