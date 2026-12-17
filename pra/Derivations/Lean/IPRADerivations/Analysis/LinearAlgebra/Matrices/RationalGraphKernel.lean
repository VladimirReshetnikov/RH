import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIntersections
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel

/-! # The graph of a linear map on a kernel

The two block columns present the equations x = L v and Q v = 0.
The bottom coordinates recover the original vector even if L has
more rows than columns or has deficient rank. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalGraphKernel

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (upper lower interchange split_rows)
open RationalBlockRank (stack_zero unstack_zero)
open RationalBlockTriangular (zeroMat matNeg matMul_hcat_vcat matAdd_congr_matEq
  matMul_zero_left matAdd_zero_left matAdd_zero_right matAdd_neg_cancel)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMetricPairing (matEq_of_matSub_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q L V K a m d w : PTm n}

def first (a m : PTm n) := vcatMat (identityMat m) (zeroMat a m) m a m

def second (Q L a m d : PTm n) := vcatMat (matNeg L m d) Q m a d

def system (Q L a m d : PTm n) :=
  hcatMat (first a m) (second Q L a m d) (m+a) m d

def pad (P b m d : PTm n) := hcatMat (zeroMat b m) P b m d

theorem pad_mul (P K b m d w : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (pad P b m d) K b (m+d) w)
      (matMul P (matMul (lower m d) K d (m+d) w) b d w) b w :=
  matEq_trans (matMul_congr_right _ _ _ _ (split_rows K m d w))
    (matEq_trans (matMul_hcat_vcat _ _ _ _ b m d w)
      (matEq_trans (matAdd_congr_matEq (matMul_zero_left _ _ _ _) (matEq_refl _ b w))
        (matAdd_zero_left _ b w)))

theorem graph_zero (L m : PTm n)
    (ker : Γ ⊢[PRAAx] matEq (matMul Q V a d w) (zeroMat a w) a w) :
    let X := vcatMat (matMul L V m d w) V m d w
    Γ ⊢[PRAAx] matEq (matMul (system Q L a m d) X (m+a) (m+d) w)
      (zeroMat (m+a) w) (m+a) w := by
  intro X
  refine matEq_trans (matMul_congr_left X _ _ _ (interchange _ _ _ _ m a m d)) (stack_zero ?_ ?_)
  · exact matEq_trans (matMul_hcat_vcat _ _ _ V m m d w)
      (matEq_trans (matAdd_congr_matEq (matMul_id_left _ m w) (matMul_neg_left L V m d w))
        (matAdd_neg_cancel _ m w))
  exact matEq_trans (matMul_hcat_vcat _ _ _ V a m d w)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left _ _ _ _) (matEq_refl _ a w))
      (matEq_trans (matAdd_zero_left _ a w) ker))

theorem read_graph (ker : Γ ⊢[PRAAx] matEq (matMul (system Q L a m d) K (m+a) (m+d) w)
    (zeroMat (m+a) w) (m+a) w) :
    let V := matMul (lower m d) K d (m+d) w
    Γ ⊢[PRAAx] matEq (matMul (upper m d) K m (m+d) w) (matMul L V m d w) m w ⋏
      matEq (matMul Q V a d w) (zeroMat a w) a w := by
  intro V
  have eq := interchange (Γ := Γ) (identityMat m) (matNeg L m d) (zeroMat a m) Q m a m d
  have parts := unstack_zero (matEq_trans (matMul_congr_left K _ _ _ (matEq_symm eq)) ker)
  refine .andI (matEq_of_matSub_zero ?_) (matEq_trans (matEq_symm (pad_mul Q K a m d w)) parts.andE₂)
  have product := matEq_trans (matMul_congr_right (Γ := Γ) (hcatMat (identityMat m)
    (matNeg L m d) m m d) m (m+d) w (split_rows K m d w))
    (matEq_trans (matMul_hcat_vcat _ _ _ _ m m d w)
      (matAdd_congr_matEq (matMul_id_left _ m w) (matMul_neg_left L V m d w)))
  exact matEq_trans (matEq_symm product) parts.andE₁

#print axioms pad_mul
#print axioms graph_zero
#print axioms read_graph

end LeanProofs.IPRA.Analysis.RationalGraphKernel
