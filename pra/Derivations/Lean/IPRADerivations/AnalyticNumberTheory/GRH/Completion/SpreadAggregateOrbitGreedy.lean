import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitWindow

/-! A single second moment bound suffices in the greedy rank comparison. Pair the current projector with the full Gram matrix and divide by its common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGreedySequence (history cell rows)
open SpreadGreedyStack (capacity increment)
open SpreadProjectorGram (read_amount lower pairing divide)
open SpreadActionTests (scale subst_scale)
open SpreadGreedyStack (target domain score rankBody subst_target subst_domain)
open SpreadTranslatedArray (coordinates cost funded block)
open SpreadStackProjector (coefficients projection paid)
open SpreadPrefixOrbit (score_at shape_rank fixed_matrix numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (v d m y A h : PTm n)
  (tv : Γ ⊢[PRAAx] target y ≐ v) (td : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
  (tm : Γ ⊢[PRAAx] domain y ≐ m)
  (hv : Γ ⊢[PRAAx] le one v) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)
  (hh : Γ ⊢[PRAAx] le one (h+h))

include tv td tm hv hm hd hh

theorem step (E c : PTm n)
    (a : Γ ⊢[PRAAx] blocks T (succ (fstT y)) v d y A (h+h))
    (b : Γ ⊢[PRAAx] budget T (succ (fstT y)) v d y A (h+h)) :
    Γ ⊢[PRAAx] cell (score T) (rankBody T) (numerator T) E v d m A (scale T v d y (h+h))
      (allowance T (succ (fstT y)) v d y A (h+h)) c y := by
  ipra_rcases increment T m c y hm tm as ⟨rise,rank⟩
  have proj := paid T c v m (succ (fstT y)*d) y tv tm hv
  have high := mass_le T _ v d y A (h+h) c (.eqRefl _) tv td (le_trans hm hd) b
  have low := windows T v d m y A h tv td tm hv hm hd hh c a
  have fit := Common.pos_mul (Common.succ_pos (fstT y)) (Common.pos_of_one_le (le_trans hm hd))
  unfold cell numerator
  refine .andI ?_ (.andI rank (.impI ?_))
  · ipra_le sl rise with natEq rank
  · ipra_rw [read_amount (coefficients T) (coordinates T) (SpreadStackProjector.scale T)
      c y v d tv.wk td.wk]
    refine .andI (lower _ _ _ _ _ _ _ _ _ _ proj.andE₁.wk low.wk) ?_
    apply divide _ _ _ proj.andE₁.wk
    exact le_trans (pairing _ _ _ _ _ (Common.pos_of_one_le hv.wk) fit.wk)
      (le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul proj.andE₂.wk high.wk))

theorem greedy (K E : PTm n)
    (a : Γ ⊢[PRAAx] blocks T (succ (fstT y)) v d y A (h+h))
    (b : Γ ⊢[PRAAx] budget T (succ (fstT y)) v d y A (h+h)) :
    Γ ⊢[PRAAx] rows (score T) (rankBody T) (numerator T) K E v d m A (scale T v d y (h+h))
      (allowance T (succ (fstT y)) v d y A (h+h)) y := by
  unfold rows
  ipra_enter with [tv,td,tm,hv,hm,hd,hh,a,b] using [subst_target,subst_domain,subst_scale,
    subst_blocks,subst_budget,subst_allowance]
  refine .andI (.impI (capacity T _ _ _ tv.wk)) (.impI ?_)
  exact step T _ _ _ _ _ _ tv.wk td.wk tm.wk hv.wk hm.wk hd.wk hh.wk _ _ a.wk b.wk

#print axioms step
#print axioms greedy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit
