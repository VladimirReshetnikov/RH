import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedTensor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedVariation

/-! Absolute masses on the unexpanded axes. Each old block of length
N·z gives z+1 new blocks of length N. Every one of those new blocks
has mass at most that of the old block, with no factor of two. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedArray

open_ipra
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr)
open SpreadRamifiedDifference (absolute absolute_at total point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weights := absolute unpack
def block (x p N : PTm n) := ap2 (sumF (offB weights)) N (pairT (p*N) x)

ipra_subst block

theorem local_mass (x p N z t : PTm n) :
    Γ ⊢[PRAAx] inst2 (blkB (offB weights)) t (pairT z (pairT (p*(N*z)) x)) ≐
      total row z (pairT ((p*N+t)*z) x) := by
  refine (blk_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hi]
  ipra_scope j sh Δ shifting [p,N,z,t,x]
  have e : Δ ⊢[PRAAx] p'*(N'*z')+(t'*z'+j) ≐ (p'*N'+t')*z'+j := by ipra_ring
  have inRow (v : ZB) (i y : PTm (n+1)) :
      inst2 (absolute (⟨offB v.pos,offB v.neg⟩ : ZB)) i y =
        inst2 (offB (absolute v)) i y := by
    rw [inst2_offB,absolute_at,absolute_at]
    simp only [ZB.val,inst2_offB]
  unfold row
  rw [inRow]
  ipra_rw* [inst2_offB_pair,e]

theorem new_entry (x p R N z i t : PTm n)
    (hK : Γ ⊢[PRAAx] le one (R*N)) (hi : Γ ⊢[PRAAx] lt i (succ z))
    (hp : Γ ⊢[PRAAx] lt p R) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] le (inst2 (offB weights) t (pairT ((i*R+p)*N) (transform (R*N) z x)))
      (inst2 (blkB (offB weights)) t (pairT z (pairT (p*(N*z)) x))) := by
  have value := zabs_congr (transform_at _ _ x _ _ hK hi (Order.mul_add_lt_mul hp ht))
  have e : Γ ⊢[PRAAx] (i*R+p)*N+t ≐ i*(R*N)+(p*N+t) := by ipra_ring
  ipra_rw [inst2_offB_pair,e,local_mass]
  unfold weights
  rw [absolute_at]
  exact le_congr value.eqSymm (.eqRefl _) (point _ _ _ _ hi)

theorem block_step (x p R N z i : PTm n)
    (hK : Γ ⊢[PRAAx] le one (R*N)) (hi : Γ ⊢[PRAAx] lt i (succ z))
    (hp : Γ ⊢[PRAAx] lt p R) :
    Γ ⊢[PRAAx] le (block (transform (R*N) z x) (i*R+p) N) (block x p (N*z)) := by
  unfold block
  ipra_rw [block_sum (offB weights) N z]
  apply sum_le_params
  ipra_enter [ht] with [hK,hi,hp] using [subst_transform]
  exact new_entry _ _ _ _ _ _ _ hK hi hp ht

#print axioms block_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedArray
