import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotIndex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularInverse

/-! # Translation and inverse translation at one tensor coordinate

Only the marked q-slot changes. The other q-slots and the entire
p-tuple retain their ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t i h : PTm n}

theorem fixedIndex_mul (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q d one)) :
    Γ ⊢[PRAAx] inst2 (Simultaneous.permutation false) (fixedIndex q p d f j r t h)
      (pairT (fixedIndex q p d f j zero zero i) (Simultaneous.args q p d f)) ≐
      fixedIndex q p d f j r t (tupleMul q d i h) := by
  have hm := Tuple.total_pos d one hq
  have hn := Tuple.total_pos d f hp
  have pos := Common.pos_of_one_le hn
  have hu := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) ht)
  have qr := div_mod_at (x := t) pos
  have split := qr.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have axis := Tuple.slotRank_lt hq hj (pw_one_le hm j) hi (pw_one_le hm (monus f (succ j)))
  have base := Tuple.slotRank_lt hq hj hr hh hu
  ipra_rw [fixedIndex_axis q d f j i hp,fixedIndex_pair q j r h hp split qr.andE₂,
    fixedIndex_pair q j r (tupleMul q d i h) hp split qr.andE₂] using [subst_inst2]
  refine (Simultaneous.permutation_pair false hq hp axis hn base qr.andE₂).eqTrans ?_
  refine Simultaneous.pairRank_congr q p d f ?_
    ((Tuple.permutation_at false _ _ _ _ _).eqTrans (Tuple.move_units hp qr.andE₂).andE₁)
  unfold tupleMul
  ipra_rw [Tuple.permutation_at false q d one i h] using [Tuple.subst_slotRank]
  exact (Tuple.permutation_at false _ _ _ _ _).eqTrans (Tuple.slotRank_mul hq hj hr hi hh hu)

theorem fixedIndex_product (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] inst2 (Simultaneous.permutation false) (fixedIndex q p d f j r t zero)
      (pairT (fixedIndex q p d f j zero zero i) (Simultaneous.args q p d f)) ≐
      fixedIndex q p d f j r t i := by
  have e : Γ ⊢[PRAAx] tupleMul q d i zero ≐ i :=
    (Tuple.permutation_at false q d one i zero).eqTrans (Tuple.move_units hq hi).andE₂
  refine (fixedIndex_mul hq hp hj hr ht hi (Tuple.total_pos d one hq)).eqTrans ?_
  ipra_rw [e] using [subst_fixedIndex]

theorem tupleMul_cancel_left (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q d one)) :
    Γ ⊢[PRAAx] tupleMul q d i (tupleMul q d (tupleInv q d i) h) ≐ h := by
  exact ipra_chain [Tuple.permutation_at false q d one i (tupleMul q d (tupleInv q d i) h),
    Tuple.move_congr false q d one (.eqRefl i) (Tuple.permutation_at false q d one (tupleInv q d i) h),
    ← Tuple.move_assoc hq hi (tupleInv_lt hq hi) hh,
    Tuple.move_congr false q d one (Tuple.undo_move true hq hi (Tuple.total_pos d one hq)) (.eqRefl h),
    (Tuple.move_units hq hh).andE₁]

theorem fixedIndex_move (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q d one)) :
    Γ ⊢[PRAAx] inst2 (Simultaneous.permutation true) (fixedIndex q p d f j r t h)
      (pairT (fixedIndex q p d f j zero zero i) (Simultaneous.args q p d f)) ≐
      fixedIndex q p d f j r t (tupleMul q d (tupleInv q d i) h) := by
  have hm := Tuple.total_pos d one hq
  have axis := fixedIndex_lt hq hp hj (pw_one_le hm j)
    (Common.one_le_mul _ _ (pw_one_le hm (monus f (succ j))) (Tuple.total_pos d f hp)) hi
  have bound := tupleMul_lt_modular hq (tupleInv_lt hq hi) hh
  have e := fixedIndex_mul hq hp hj hr ht hi bound
  ipra_rw [tupleMul_cancel_left hq hi hh] at e using [subst_fixedIndex]
  exact (congrInst2 _ e.eqSymm (.eqRefl _)).eqTrans (inverse_at _ _ _ _ _
    (Simultaneous.permutation_inverse false hq hp axis) (fixedIndex_lt hq hp hj hr ht bound))

#print axioms fixedIndex_mul
#print axioms fixedIndex_product
#print axioms tupleMul_cancel_left
#print axioms fixedIndex_move

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
