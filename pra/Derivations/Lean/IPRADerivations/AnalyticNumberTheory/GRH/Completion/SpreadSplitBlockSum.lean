import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCoordinateFixed
import IPRADerivations.Foundations.RuntimePermutationInvolution

/-! Reindex a natural sum by the permutation from chain order
to block order. The middle block can have any number of extra
coordinates, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open HeckeColengthFiniteInvolution (boundedLeftInverse involutionMappedBody involution_mapped_at
  sum_reindex_left_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def blockIndex : PTm 2 :=
  toBlock (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

def chainIndex : PTm 2 :=
  fromBlock (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

def reordered (f : PTm 2) : PTm 2 :=
  involutionMappedBody (inst2 f (var 0) (sndT (var 1))) blockIndex

theorem block_index (r k i t : PTm n) :
    Γ ⊢[PRAAx] inst2 blockIndex i (pairT (pairT r k) t) ≐ toBlock r k i := by
  ipra_eval [blockIndex,subst_toBlock]

theorem block_inverse (r k t : PTm n) :
    Γ ⊢[PRAAx] boundedLeftInverse blockIndex chainIndex (dimension r k) (pairT (pairT r k) t) := by
  unfold boundedLeftInverse
  ipra_enter [hi] using [subst_dimension]
  ipra_rw [block_index] using [subst_inst2]
  refine .andI (to_block _ _ _ hi).andE₁ (Prf.eqTrans ?_ (to_block _ _ _ hi).andE₂)
  ipra_eval [chainIndex,subst_fromBlock]

theorem reordered_at (f : PTm 2) (r k i t : PTm n) :
    Γ ⊢[PRAAx] inst2 (reordered f) i (pairT (pairT r k) t) ≐ inst2 f (toBlock r k i) t := by
  unfold reordered
  rw [involution_mapped_at]
  ipra_rw [block_index] using [subst_inst2]
  ipra_eval
  exact congrInst2 f (.eqRefl _) (snd_pair _ _)

theorem block_sum (f : PTm 2) (r k t : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (reordered f)) (dimension r k) (pairT (pairT r k) t) ≐
      ap2 (sumF f) (dimension r k) t := by
  refine (sum_reindex_left_inverse (inst2 f (var 0) (sndT (var 1))) _ _ _ _
    (block_inverse r k t)).eqTrans ?_
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi]
  ipra_eval
  exact congrInst2 f (.eqRefl _) (snd_pair _ _)

#print axioms block_inverse
#print axioms reordered_at
#print axioms block_sum

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
