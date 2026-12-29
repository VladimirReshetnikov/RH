import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotCompression
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSlotProduct

/-! # Decoding the marked slot of a simultaneous rank

Separate the p-rank from the suffix before converting the remaining
q-word back to tuple order. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalPermutationSum (permuteBlocks_at)
open RationalProjectedEnergy.Regular (leftSlotIndex leftSlotIndex_lt slotSection_total)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t i u v : PTm n}

theorem fixedIndex_lt (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] lt (fixedIndex q p d f j r t i) (Simultaneous.total q p d f) :=
  leftSlotIndex_lt hq hp (lt_congr (.eqRefl _) (slotSection_total (d := d) hq hp hj).eqSymm
    (Order.mul_add_lt_mul hr (Order.mul_add_lt_mul hi ht)))

private theorem leftSlotIndex_pair (q w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt v (Tuple.total p d f)) :
    Γ ⊢[PRAAx] leftSlotIndex q p d f (w*Tuple.total p d f + v) ≐
      Simultaneous.pairRank q p d f (inst2 Tuple.ofPower w (Tuple.args q d f)) v := by
  have qr := BlockSum.qr_block (i := w) (Common.pos_of_one_le (Tuple.total_pos d f hp)) hv
  dsimp only [leftSlotIndex]
  ipra_rw [permuteBlocks_at,qr.andE₁,qr.andE₂] using [subst_inst2]
  exact Simultaneous.ofProduct_block _ _ hp hv

theorem fixedIndex_pair (q j r i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (split : Γ ⊢[PRAAx] t ≐ u*Tuple.total p d f + v)
    (hv : Γ ⊢[PRAAx] lt v (Tuple.total p d f)) :
    Γ ⊢[PRAAx] fixedIndex q p d f j r t i ≐
      Simultaneous.pairRank q p d f (Tuple.slotRank q d f j r i u) v := by
  let M := Tuple.total q d one
  let k := monus f (succ j)
  let P := Tuple.total p d f
  have e : Γ ⊢[PRAAx] r*(M*(pw M k*P)) + (i*(pw M k*P) + t) ≐
      Tuple.slotWord M k r i u * P + v := by
    refine (congrAdd (.eqRefl _) (congrAdd (.eqRefl _) split)).eqTrans ?_
    unfold Tuple.slotWord
    ipra_ring
  dsimp only [M,k,P] at e
  dsimp only [fixedIndex]
  ipra_rw [e] using [RationalProjectedEnergy.Regular.subst_leftSlotIndex]
  exact leftSlotIndex_pair _ _ hp hv

theorem fixedIndex_axis (q d f j i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] fixedIndex q p d f j zero zero i ≐
      Simultaneous.pairRank q p d f (Tuple.slotRank q d f j zero i zero) zero :=
  fixedIndex_pair q j zero i hp ((zero_add zero).eqSymm.eqTrans
    (congrAdd (zero_mul (Tuple.total p d f)).eqSymm (.eqRefl zero))) (Tuple.total_pos d f hp)

#print axioms fixedIndex_lt
#print axioms fixedIndex_pair
#print axioms fixedIndex_axis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
