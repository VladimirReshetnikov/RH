import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotProduct
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSlotRightProduct

/-! # Right multiplication at the marked index

The right factor is the identity away from the marked coordinate.
The prefix and the two parts of the tail are read from the left. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 29200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t i h : PTm n}

theorem fixedIndex_mul_right (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q d one)) :
    Γ ⊢[PRAAx] inst2 (Simultaneous.permutation false) (fixedIndex q p d f j zero zero h)
      (pairT (fixedIndex q p d f j r t i) (Simultaneous.args q p d f)) ≐
      fixedIndex q p d f j r t (tupleMul q d i h) := by
  have hm := Tuple.total_pos d one hq
  have hn := Tuple.total_pos d f hp
  have pos := Common.pos_of_one_le hn
  have hu := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) ht)
  have qr := div_mod_at (x := t) pos
  have split := qr.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have axis := Tuple.slotRank_lt hq hj (pw_one_le hm j) hh (pw_one_le hm (monus f (succ j)))
  have base := Tuple.slotRank_lt hq hj hr hi hu
  ipra_rw [fixedIndex_axis q d f j h hp,fixedIndex_pair q j r i hp split qr.andE₂,
    fixedIndex_pair q j r (tupleMul q d i h) hp split qr.andE₂] using [subst_inst2]
  refine (Simultaneous.permutation_pair false hq hp base qr.andE₂ axis hn).eqTrans ?_
  refine Simultaneous.pairRank_congr q p d f ?_
    ((Tuple.permutation_at false _ _ _ _ _).eqTrans (Tuple.move_units hp qr.andE₂).andE₂)
  unfold tupleMul
  ipra_rw [Tuple.permutation_at false q d one i h] using [Tuple.subst_slotRank]
  exact (Tuple.permutation_at false _ _ _ _ _).eqTrans (Tuple.slotRank_mul_right hq hj hr hi hh hu)

#print axioms fixedIndex_mul_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
