import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitWindow

/-! The action and identity estimate supply every greedy projector comparison on the actual datum. A single reference moment pays the uniform denominator scale. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGreedyStack (target domain subst_target subst_domain score)
open SpreadGreedySequence (history)
open SpreadTranslatedTable (reference)
open SpreadTranslatedUnitary (action subst_action invariance_of_action)
open SpreadTranslatedArray (coordinates funded comparison)
open SpreadTranslatedMoment (unscaled limit)
open SpreadAmbientPreimage (first subst_first)
open SpreadStackProjector (tests coefficients)
open SpreadProjectorGram (near)
open SpreadActionTests (scale subst_scale moments)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (p inv U : PTm 2)
  (v d m y A H : PTm n)
  (tv : Γ ⊢[PRAAx] target y ≐ v) (td : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
  (tm : Γ ⊢[PRAAx] domain y ≐ m)
  (hv : Γ ⊢[PRAAx] le one v) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)

include tv td tm hv hm hd

theorem all_windows (h : PTm n)
    (act : Γ ⊢[PRAAx] action T p inv U (succ (fstT y)) v d y)
    (iso : Γ ⊢[PRAAx] first T v d y A H) :
    Γ ⊢[PRAAx] near (coefficients T) (coordinates T) (score T) v (succ (fstT y)) d A
      (scale T v d y H) (inst2 (SpreadStackProjector.scale T) h y) (pairT h y) := by
  unfold near
  ipra_enter [hg] with [tv,td,tm,hv,hm,hd,act,iso] using [subst_action,subst_target,
    subst_domain,subst_first,subst_scale]
  exact at_translate T p inv U _ _ _ _ (Syn.shift h) _ _ _ tv td tm hv hm hd hg act iso

theorem histories (K E : PTm n)
    (act : Γ ⊢[PRAAx] action T p inv U (succ (fstT y)) v d y)
    (iso : Γ ⊢[PRAAx] first T v d y A H) :
    let X := coordinates T
    Γ ⊢[PRAAx] tests X T (reference X) p inv K E v d A (scale T v d y H) y := by
  dsimp only
  unfold tests
  ipra_enter [_i] with [tv,td,tm,hv,hm,hd,act,iso] using [subst_first,subst_action,
    subst_target,subst_domain,subst_scale]
  ipra_scope i sh Δ shifting [v,d,m,y,A,H]
  let h := history (score T) i y'
  have low := all_windows T p inv U v' d' m' y' A' H' tv td tm hv hm hd h act iso
  have cov := comparison T _ v' d' y' (.eqRefl _) tv td p inv h
    (invariance_of_action _ _ _ _ _ _ _ _ act)
  exact .impI (.andI low.wk cov.wk)

theorem estimates (K E : PTm n) (hh : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] moments T p inv U v d y A H) :
    let X := coordinates T
    let B := scale T v d y H
    Γ ⊢[PRAAx] le one B ⋏
      le (v*ap2 (sumF (reference X)) (d*(succ (fstT y)*d)) y) (limit (succ (fstT y)) d A B) ⋏
      tests X T (reference X) p inv K E v d A B y := by
  intro X B
  have hr := funded (Γ := Γ) T (succ (fstT y)) v d y
  have paid := unscaled T _ _ _ _ _ _ (.eqRefl _) tv td (le_trans hm hd) hv h.andE₂.andE₂
  exact .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _ hr hr) hh)
    (.andI paid (histories T p inv U v d m y A H tv td tm hv hm hd K E h.andE₁ h.andE₂.andE₁))

#print axioms all_windows
#print axioms histories
#print axioms estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit
