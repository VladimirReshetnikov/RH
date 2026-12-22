import IPRADerivations.Foundations.SequenceEvaluation
import IPRADerivations.Foundations.BlockedSum
import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Algebra.FiniteSeries.DiagonalWeights

/-! # Natural sums indexed by the two gap tables

A unit stride omits the initial value. A stride of two reads the
odd indices, so that pairing consecutive terms suffices whenever
the even terms are zero. All three formulas allow an empty range
of positive indices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.BlockedSum (blockBody block_body_at flat_sum_eq_blocks)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry apply_entry_at)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem positive_entry_at (f : PTm 2) (u r x i : PTm k) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] inst2 (applyEntry f) i (pairT (positiveGaps u r) x) ≐ inst2 f (succ (u*i)) x :=
  (apply_entry_at _ _ _ _).eqTrans (congrInst2 f (positive_gap_at _ _ _ hi) (.eqRefl _))

theorem sum_full_gaps (f : PTm 2) (r x : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF f) (succ r) x ≐
      ap2 (sumF (applyEntry f)) (succ r) (pairT (fullGaps r) x) := by
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_fullGaps]
  exact ((apply_entry_at f _ _ _).eqTrans (congrInst2 f (full_gap_at _ _ hi) (.eqRefl _))).eqSymm

theorem sum_unit_gaps (f : PTm 2) (r x : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF f) (succ r) x ≐ inst2 f zero x +
      ap2 (sumF (applyEntry f)) r (pairT (positiveGaps one r) x) := by
  refine (sum_shift f r x).eqTrans (congrAdd (.eqRefl _) ?_)
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_positiveGaps]
  rw [inst2_shiftBody]
  exact ((positive_entry_at f one _ _ _ hi).eqTrans
    (congrInst2 f (congrSucc (one_mul _)) (.eqRefl _))).eqSymm

private theorem block_two_at (f : PTm 2) (i x : PTm k) :
    Γ ⊢[PRAAx] inst2 (blockBody f) i (pairT two x) ≐
      inst2 f (two*i) x + inst2 f (succ (two*i)) x := by
  refine (block_body_at f two x i).eqTrans ((sum_succ' _ one _).eqTrans (congrAdd ?_ ?_))
  · exact (sum_singleton _ _).eqTrans ((inst2_offB_pair _ _ _ _).eqTrans
      (congrInst2 f (add_zero _) (.eqRefl _)))
  exact (inst2_offB_pair _ _ _ _).eqTrans (congrInst2 f (succ_eq_add_one _).eqSymm (.eqRefl _))

theorem sum_odd_gaps (f : PTm 2) (r x : PTm k)
    (off : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 f (two*var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF f) (two*r) x ≐
      ap2 (sumF (applyEntry f)) r (pairT (positiveGaps two r) x) := by
  refine (flat_sum_eq_blocks f two r x).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_positiveGaps]
  have even := off.allOpen.wk.impE hi
  refine (block_two_at f _ _).eqTrans ?_
  exact ((congrAdd even (.eqRefl _)).eqTrans (zero_add _)).eqTrans
    (positive_entry_at f two _ _ _ hi).eqSymm

#print axioms positive_entry_at
#print axioms sum_full_gaps
#print axioms sum_unit_gaps
#print axioms sum_odd_gaps

end LeanProofs.IPRA.Algebra.FiniteSeries
