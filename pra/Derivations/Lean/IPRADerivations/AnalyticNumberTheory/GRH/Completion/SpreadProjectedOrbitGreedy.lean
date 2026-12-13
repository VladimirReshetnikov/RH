import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitWindow

/-! The projected mass comparison supplies all cells of the greedy selection. A common increase by the row dimension clears the moment inequality after the rank estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGreedySequence (history cell rows)
open SpreadGreedyStack (target domain score rankBody capacity increment subst_target subst_domain)
open SpreadProjectorGram (lower pairing divide)
open SpreadActionTests (scale subst_scale)
open SpreadStackProjector (paid)
open SpreadAggregateOrbit (raw subst_raw)
open SpreadTranslatedMoment (limit subst_limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (T : PTm 3) (v d m y A H : PTm n)
  (tv : Γ ⊢[PRAAx] target y ≐ v) (td : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
  (tm : Γ ⊢[PRAAx] domain y ≐ m)
  (hv : Γ ⊢[PRAAx] le one v) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)
  (a : Γ ⊢[PRAAx] near T (succ (fstT y)) v d y A H)
  (b : Γ ⊢[PRAAx] raw T (succ (fstT y)) v d y A H)

include tv td tm hv hm hd a b

theorem step (E c : PTm n) :
    let B := scale T v d y H
    Γ ⊢[PRAAx] cell (score T) (rankBody T) (numerator T) E v d m A (v*B)
      (v*limit (succ (fstT y)) d A B) c y := by
  intro B
  ipra_rcases increment T m c y hm tm as ⟨rise,rank⟩
  have proj := paid T c v m (succ (fstT y)*d) y tv tm hv
  have high := of_raw T _ v d y A H c (.eqRefl _) tv td (le_trans hm hd) hv b
  have low := windows T v d m y A H c tv td tm hv hm hd a
  have fit := Common.pos_mul (Common.succ_pos (fstT y)) (Common.pos_of_one_le (le_trans hm hd))
  unfold cell
  refine .andI ?_ (.andI rank (.impI ?_))
  · ipra_le sl rise with natEq rank
  · ipra_rw [read T c y v d tv.wk td.wk]
    refine .andI (multiply_lower _ _ _ _ _ _ _ (lower _ _ _ _ _ _ _ _ _ _ proj.andE₁.wk low.wk))
      (multiply_upper _ _ _ _ _ _ ?_ high.wk)
    apply divide _ _ _ proj.andE₁.wk
    exact le_trans (pairing _ _ _ _ _ (Common.pos_of_one_le hv.wk) fit.wk)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right _ proj.andE₂.wk))

theorem greedy (K E : PTm n) :
    let B := scale T v d y H
    Γ ⊢[PRAAx] rows (score T) (rankBody T) (numerator T) K E v d m A (v*B)
      (v*limit (succ (fstT y)) d A B) y := by
  dsimp only
  unfold rows
  ipra_enter with [tv,td,tm,hv,hm,hd,a,b] using [subst_target,subst_domain,subst_scale,
    subst_near,subst_raw,subst_limit]
  refine .andI (.impI (capacity T _ _ _ tv.wk)) (.impI ?_)
  exact step T _ _ _ _ _ _ tv.wk td.wk tm.wk hv.wk hm.wk hd.wk a.wk b.wk _ _

#print axioms step
#print axioms greedy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
