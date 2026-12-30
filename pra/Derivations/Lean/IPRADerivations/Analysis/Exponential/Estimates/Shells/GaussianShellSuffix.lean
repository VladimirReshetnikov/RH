import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellPrefix
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianDyadicTail
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Core.OffsetOrder

/-! # Truncation error for a series of Gaussian names

Only rows at or above the threshold and below the actual row clock
need a size estimate. The cutoff and the row clock may be different. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellSeries

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedFiniteSumFamily (body finite term_at)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalFiniteSum (sum_canonical sum_index_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tail (f : PR 2) (t : PTm 2) (R x : PTm n) : Fm PTm n :=
  .all (.all (le (Syn.shift (Syn.shift R)) (var 1) ⟶ lt (var 1) (var 0) ⟶
    bounded (ap2 f (var 0) (inst2 t (var 1) (Syn.shift (Syn.shift x)))) one (unit (var 1))))

ipra_subst tail [Syn.subst_shift,Syn.shift_subst]

theorem tail_at (f : PR 2) (t : PTm 2) (R x i k : PTm n)
    (h : Γ ⊢[PRAAx] tail f t R x) (hr : Γ ⊢[PRAAx] le R i) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] bounded (ap2 f k (inst2 t i x)) one (unit i) := by
  have hh : Γ ⊢[PRAAx] le R i ⟶ lt i k ⟶ bounded (ap2 f k (inst2 t i x)) one (unit i) := by
    simpa [tail,Syn.subst_up_shift] using (h.allE i).allE k
  exact (hh.impE hr).impE hi

theorem offset_rows (f : PR 2) (t : PTm 2) (R x A m k : PTm n)
    (h : Γ ⊢[PRAAx] tail f t R x) (ha : Γ ⊢[PRAAx] le R (succ A))
    (hm : Γ ⊢[PRAAx] le (succ A + m) k) :
    Γ ⊢[PRAAx] GaussianDyadicTail.rows (offB (body f t)) m A (pairT (succ A) (pairT k x)) := by
  ipra_enter [hi] with [hs := h, as' := ha, ms := hm]
  let sh (a : PTm n) := Syn.shift a
  have bound := tail_at f t (sh R) (sh x) (succ (sh A) + var 0) (sh k) hs
    (le_trans as' (le_add_right _ _))
    (lt_of_lt_of_le (Order.add_lt_add_left _ hi) ms)
  have e := (inst2_offB_pair (Γ := lt (var 0) (sh m) :: Γ.map Fm.shift)
    (body f t) (var 0) (succ (sh A)) (pairT (sh k) (sh x))).eqTrans (term_at _ _ _ _ _)
  simpa only [Syn.shift,sh,subst_pairT,PTm.subst_succ,unit] using
    bound_congr e.eqSymm (.eqRefl _) (congrAp2 powF (succ_add _ _) (.eqRefl _)) bound

/-- Any larger finite sum, evaluated at the same clock, differs by at most 2^(-A). -/
theorem suffix_bound (f : PR 2) (t : PTm 2) (R x A N k : PTm n)
    (h : Γ ⊢[PRAAx] tail f t R x) (ha : Γ ⊢[PRAAx] le R (succ A))
    (hn : Γ ⊢[PRAAx] le (succ A) N) (hk : Γ ⊢[PRAAx] le N k) :
    Γ ⊢[PRAAx] distanceBounded (finite f t k N x) (finite f t k (succ A) x) one (unit A) := by
  let m := monus N (succ A)
  have eq := eq_add_of_le hn
  have rows := offset_rows f t R x A m k h ha (le_congr eq (.eqRefl _) hk)
  have split := (sum_index_congr (body f t) eq (.eqRefl (pairT k x))).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split _ _ _ _)
  have sub := (qsub_congr split (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical _ _ _))
  exact bound_congr sub.eqSymm (.eqRefl _) (.eqRefl _) (GaussianDyadicTail.tail_bound _ _ _ _ rows)

theorem suffix_distance (f : PR 2) (t : PTm 2) (R p q x : PTm n)
    (hpq : Γ ⊢[PRAAx] le p q) (h : Γ ⊢[PRAAx] tail f t R x) :
    Γ ⊢[PRAAx] distanceBounded (finite f t (tick R q) (cut R q) x)
      (finite f t (tick R q) (cut R p) x) one (unit (succ p)) := by
  have first := le_trans (Γ := Γ) (le_add_right R p) (le_trans (le_succ_self _) (le_succ_self _))
  exact distance_radius_mono_den (unit_positive _) (GaussianFactorBudget.power_monotone_length
    two _ _ Common.one_le_two (Common.succ_le_succ (le_add_left p R)))
    (suffix_bound f t R x (succ (R+p)) _ _ h first (cut_le R p q hpq) (cut_tick R q))

#print axioms tail_at
#print axioms offset_rows
#print axioms suffix_bound
#print axioms suffix_distance

end LeanProofs.IPRA.Analysis.GaussianShellSeries
