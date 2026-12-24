import IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCartesianPermutation

/-! # Exchanging pairs of consecutive rows

Swap block zero with block t, preserving the order of the two rows in each block. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalPairExchange

open_ipra
open GaussianRationalPermutationSum (boundedRange inverseLaw)
open RationalElementaryMatrices (swapIdx subst_swapIdx swapIdx_lt swapIdx_invol)
open RationalPermutationMatrix (selectRows subst_selectRows)
open RationalPermutationSum (cartesian cartesianData subst_cartesianData cartesian_block
  cartesian_permutes permutes_identity subst_permutes)

variable {m : ℕ} {Γ : List (Fm PTm m)} {d r t : PTm m}

def flip : PTm 2 := swapIdx zero (var 1) (var 0)
def perm : PTm 2 := cartesian flip (var 0)
def stack {n : ℕ} (G d t : PTm n) := selectRows perm d (cartesianData two t zero) G

ipra_subst stack [subst_selectRows,subst_cartesianData]

/-- The j-th matrix places the last block-row's j-th pair first. -/
def layouts (G d n q : PTm 1) : PTm 2 :=
  let up (u : PTm 1) : PTm 2 := inst1 u (var 1)
  stack (up G) (up d) (pred (up n) * up q + var 0)

theorem layouts_at (G d n q j : PTm 1) :
    inst2 (layouts G d n q) j (var 0) = stack G d (pred n * q + j) := by
  simp only [inst2,layouts,subst_stack,PTm.subst_add,PTm.subst_mul,PTm.subst_pred,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem flip_at (b t : PTm m) : inst2 flip b t = swapIdx zero t b := by
  simp only [inst2,flip,subst_swapIdx,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem permutes (dim : Γ ⊢[PRAAx] d ≐ two*r) (ht : Γ ⊢[PRAAx] lt t r) :
    Γ ⊢[PRAAx] RationalPermutationSum.permutes perm perm d (cartesianData two t zero) := by
  have range : Γ ⊢[PRAAx] boundedRange flip r t := by
    unfold boundedRange
    ipra_enter [hi] with [ht] using [subst_inst2]
    rw [flip_at]
    exact swapIdx_lt zero _ _ _ (le_trans (Common.one_le_succ _) ht) ht hi
  have inv : Γ ⊢[PRAAx] inverseLaw flip flip r t := by
    unfold inverseLaw
    ipra_enter [_hi] using [subst_inst2]
    rw [flip_at,flip_at]
    exact swapIdx_invol zero _ _
  have h : Γ ⊢[PRAAx] RationalPermutationSum.permutes flip flip r t :=
    .andI range (.andI range (.andI inv inv))
  have size := dim.eqTrans (mul_comm _ _)
  ipra_rw [size] using [subst_permutes,subst_cartesianData]
  exact cartesian_permutes Common.one_le_two h (permutes_identity two zero)

theorem at_pair (b t : PTm m) {ε : PTm m} (hε : Γ ⊢[PRAAx] lt ε two) :
    Γ ⊢[PRAAx] inst2 perm (b*two+ε) (cartesianData two t zero) ≐
      swapIdx zero t b*two+ε := by
  rw [← flip_at]
  exact cartesian_block flip (var 0) b t zero Common.one_le_two hε

#print axioms subst_stack
#print axioms layouts_at
#print axioms flip_at
#print axioms permutes
#print axioms at_pair

end LeanProofs.IPRA.Analysis.RationalPairExchange
