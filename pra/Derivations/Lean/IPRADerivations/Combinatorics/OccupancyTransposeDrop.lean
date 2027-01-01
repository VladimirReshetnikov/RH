import IPRADerivations.Combinatorics.OccupancyInterlacing
import IPRADerivations.Core.OffsetOrder

/-! # Strict height loss under interlacing

When the shorter diagram has a column of positive height h, its row
h−1 reaches that column. If this row fits in row h of the larger
diagram, the column in the latter has height strictly above h. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_one_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y i j : PTm n} {f g : PTm 2}

theorem interlaced_at (h : Γ ⊢[PRAAx] interlaced f g N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (inst2 g i y) (inst2 f i x) ⋏
      (lt (succ i) N ⟶ le (inst2 f (succ i) x) (inst2 g i y)) := by
  ipra_elim h at i with [hi] using [interlaced,subst_inst2]

def decreasingSteps (f : PTm 2) (N x : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift N) ⟶
    le (inst2 f (succ (var 0)) (Syn.shift x)) (inst2 f (var 0) (Syn.shift x)))

ipra_subst decreasingSteps

private theorem backwards (i : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (step : Γ ⊢[PRAAx] decreasingSteps f N x) :
    Γ ⊢[PRAAx] le i j ⟶ le (inst2 f j x) (inst2 f i x) := by
  ipra_induct_upto j (⟨trivial,trivial⟩) using [subst_inst2]
  · exact .impI (Order.le_of_eq (congrInst2 f (le_antisymm (zero_le i) Prf.hyp0) (.eqRefl _)))
  · ipra_step [ih,ht] with [hj] using [subst_inst2]
    have a := step.allOpen.wk.wk.impE (lt_of_le_of_lt ht hj)
    refine .impI (.orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_)
    · exact le_trans a.wk.wk (ih.wk.wk.impE (Order.le_of_lt_succ Prf.hyp0))
    · exact Order.le_of_eq (congrInst2 f Prf.hyp0.eqSymm (.eqRefl _))

theorem decreasing_of_steps
    (step : Γ ⊢[PRAAx] decreasingSteps f N x) :
    Γ ⊢[PRAAx] decreasing f N x := by
  unfold decreasing earlier
  ipra_enter [hj,hij] with [step] using [subst_inst2,subst_decreasingSteps]
  exact (backwards _ hj step).impE hij

theorem interlaced_decreasing (h : Γ ⊢[PRAAx] interlaced f g N x y) :
    Γ ⊢[PRAAx] decreasing f N x ⋏ decreasing g N y := by
  apply Prf.andI <;> apply decreasing_of_steps <;> unfold decreasingSteps <;>
    ipra_enter [hi] with [h] using [subst_inst2,subst_interlaced] <;>
    have prev := interlaced_at h (lt_of_le_of_lt (le_succ_self _) hi)
  · exact le_trans (prev.andE₂.impE hi) prev.andE₁
  · exact le_trans (interlaced_at h hi).andE₁ (prev.andE₂.impE hi)

theorem transpose_drop (c : PTm n) (h : Γ ⊢[PRAAx] interlaced f g N x y)
    (pos : Γ ⊢[PRAAx] le one (inst2 (transpose g) c (pairT N y)))
    (size : Γ ⊢[PRAAx] lt (inst2 (transpose g) c (pairT N y)) N)
    (tight : let H := inst2 (transpose g) c (pairT N y)
      Γ ⊢[PRAAx] le (inst2 g (pred H) y) (inst2 f H x)) :
    Γ ⊢[PRAAx] lt (inst2 (transpose g) c (pairT N y)) (inst2 (transpose f) c (pairT N x)) := by
  have dec := interlaced_decreasing h
  have low := Common.pred_lt (Common.pos_of_one_le pos)
  have hit := (transpose_bit c dec.andE₂ (Order.lt_trans low size)).eqSymm.eqTrans
    ((lt_bit_one_iff _ _).iffMpr low)
  have next := lt_of_lt_of_le ((lt_bit_one_iff _ _).iffMp hit) tight
  exact (lt_bit_one_iff _ _).iffMp
    ((transpose_bit c dec.andE₁ size).eqTrans ((lt_bit_one_iff _ _).iffMpr next))

#print axioms interlaced_at
#print axioms subst_decreasingSteps
#print axioms decreasing_of_steps
#print axioms interlaced_decreasing
#print axioms transpose_drop

end LeanProofs.IPRA.Combinatorics.Occupancy
