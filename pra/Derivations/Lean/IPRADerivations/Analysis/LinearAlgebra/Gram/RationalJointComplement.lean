import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderCompletion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitExtension
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel

/-! # Integral complement for a split map and a rational constraint

A rational constraint B kills the image of the integral injection U.
Take the section of B modulo U and keep U itself as the first block.
The remaining columns lie in both kernels. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (zeroMat matMul_zero_right subst_zeroMat)
open RationalFrameIndex (removeColumns remove_integer join_section reader_at selected_at)
open RationalIntegralBlocks (integerRect integer_hcat integer_vcat subst_integerRect)
open RationalIntegralProjection (sectionOf rank)
open RationalIntegralSplitting (rest restRows rest_basis)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matSub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U R B b k t m a : PTm n}

def jointRows (R B b k t : PTm n) :=
  vcatMat R (RationalIntegralProjection.map B t b) k t b

def jointSection (U R B b k t : PTm n) :=
  hcatMat U (removeColumns (sectionOf B t b) U R b t k) b k t

theorem joint_split (size : Γ ⊢[PRAAx] a ≐ k+t)
    (iu : Γ ⊢[PRAAx] integerRect U b k) (ir : Γ ⊢[PRAAx] integerRect R k b)
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (bu : Γ ⊢[PRAAx] matEq (matMul B U t b k) (zeroMat t k) t k)
    (full : Γ ⊢[PRAAx] rank B t b ≐ t) :
    let A := jointSection U R B b k t
    let X := jointRows R B b k t
    Γ ⊢[PRAAx] integerRect A b a ⋏ integerRect X a b ⋏
      matEq (matMul X A a b a) (identityMat a) a a := by
  have sel := selected_at full
  have zero := matEq_trans (matMul_congr_left U _ _ _ (matEq_symm (reader_at full)))
    (matEq_trans (matMul_assoc _ B U t t b k)
      (matEq_trans (matMul_congr_right _ _ _ _ bu) (matMul_zero_right _ _ _ _)))
  dsimp only
  ipra_rw [size] using [subst_integerRect,subst_matEq,subst_matMul,subst_identityMat]
  exact .andI (integer_hcat iu (remove_integer sel.andE₂.andE₁ iu ir))
    (.andI (integer_vcat ir sel.andE₁) (join_section ru zero sel.andE₂.andE₂.andE₁))

theorem joint_kernel {V : PTm n} (size : Γ ⊢[PRAAx] a ≐ k+t)
    (full : Γ ⊢[PRAAx] rank B t b ≐ t)
    (ker : Γ ⊢[PRAAx] matEq (matMul (jointRows R B b k t) V a b m) (zeroMat a m) a m) :
    Γ ⊢[PRAAx] matEq (matMul R V k b m) (zeroMat k m) k m ⋏
      matEq (matMul B V t b m) (zeroMat t m) t m := by
  ipra_rw [size] at ker using [subst_matEq,subst_matMul,subst_zeroMat]
  have both := unstack_zero ker
  have span := (selected_at full).andE₂.andE₂.andE₂
  exact .andI both.andE₁ (matEq_trans (matMul_congr_left V _ _ _ (matEq_symm span))
    (matEq_trans (matMul_assoc _ _ V t t b m)
      (matEq_trans (matMul_congr_right _ _ _ _ both.andE₂) (matMul_zero_right _ _ _ _))))

theorem joint_completion (q : PTm n) (size : Γ ⊢[PRAAx] a ≐ k+t)
    (dim : Γ ⊢[PRAAx] a+m ≐ b)
    (iu : Γ ⊢[PRAAx] integerRect U b k) (ir : Γ ⊢[PRAAx] integerRect R k b)
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (bu : Γ ⊢[PRAAx] matEq (matMul B U t b k) (zeroMat t k) t k)
    (full : Γ ⊢[PRAAx] rank B t b ≐ t) :
    let A := jointSection U R B b k t
    let X := jointRows R B b k t
    let V := rest A X b a
    let F := uncorrected A (removeColumns V U R b m k) b a q m
    let L := completionReader X (restRows A X b a) b a q m
    Γ ⊢[PRAAx] integerRect V b m ⋏ matEq (matMul B V t b m) (zeroMat t m) t m ⋏
      integerRect F (b+q) (b+q) ⋏ integerRect L (b+q) (b+q) ⋏
      matEq (matMul F L (b+q) (a+q+m) (b+q)) (identityMat (b+q)) (b+q) (b+q) := by
  intro A X V F L
  ipra_rcases joint_split size iu ir ru bu full as ⟨ia,ix,xa⟩
  ipra_rcases rest_basis dim ia ix xa as ⟨iv,iy,xv,ya,yv⟩
  ipra_rcases joint_kernel size full xv as ⟨rv,bv⟩
  have zero := matEq_trans (matMul_congr_right U b k m rv) (matMul_zero_right _ _ _ _)
  have eq := matEq_trans (matSub_congr_matEq (matEq_refl V b m) zero) (matSub_zero_right V b m)
  have data := completion_basis q dim ia (remove_integer iv iu ir) ix iy xa
    (matEq_trans (matMul_congr_right X _ _ _ eq) xv) ya
    (matEq_trans (matMul_congr_right _ _ _ _ eq) yv)
  exact .andI iv (.andI bv data)

#print axioms joint_split
#print axioms joint_kernel
#print axioms joint_completion

end LeanProofs.IPRA.Analysis.RationalBorderMetric
