import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPreimageWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadStackEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedPayment

/-! The same action and two moment estimates pay for every selection
history. The reference row, the signed coordinates of all translates
and the scale are computed from the ambient translation program. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadActionTests

open_ipra
open SpreadGreedyStack (fields score)
open SpreadGreedySequence (history)
open SpreadRestrictedTranslate (input subst_input params restricted)
open SpreadTranslatedTable (reference)
open SpreadTranslatedUnitary (action subst_action invariance_of_action)
open SpreadTranslatedArray (coordinates cost subst_cost funded comparison)
open SpreadTranslatedMoment (budget unscaled limit)
open SpreadAmbientPreimage (first subst_first all_windows)
open SpreadStackProjector (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (p inv U : PTm 2)

def scale (v d y H : PTm n) :=
  let R := cost T (succ (fstT y)) v d y
  R*R*H

ipra_subst scale

def moments (v d y A H : PTm n) :=
  let G := succ (fstT y)
  action T p inv U G v d y ⋏ first T v d y A H ⋏ budget T G v d y A H v

theorem histories (a v c z f x A H K E : PTm n)
    (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (e : Γ ⊢[PRAAx] action T p inv U (succ (fstT (input a v c z f x))) v (c*pw (succ z) f) (input a v c z f x))
    (iso : Γ ⊢[PRAAx] first T v (c*pw (succ z) f) (input a v c z f x) A H) :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    let X := coordinates T
    Γ ⊢[PRAAx] tests X (restricted T) (reference X) p inv K E v d A (scale T v d y H) y := by
  dsimp only
  unfold tests
  ipra_enter [_i] with [hv,hc,hz,e,iso] using [subst_first,subst_action,subst_input,subst_scale,pw]
  ipra_scope i sh Δ shifting [a,v,c,z,f,x,A,H]
  let y := input a' v' c' z' f' x'
  let d := c'*pw (succ z') f'
  let h := history (score (restricted T)) i y
  have pack := fields (Γ := Δ) a' d v' (c'*pw z' f') (params c' z' f' x')
  have low := all_windows T p inv U a' v' c' z' f' x' h A' H' hv hc hz e iso
  have cov := comparison T _ v' d y (.eqRefl _) pack.andE₂.andE₂.andE₁ pack.andE₂.andE₁ p inv h
    (invariance_of_action _ _ _ _ _ _ _ _ e)
  exact .impI (.andI low.wk cov.wk)

theorem estimates (a v c z f x A H K E : PTm n)
    (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hd : Γ ⊢[PRAAx] le one (c*pw (succ z) f)) (hh : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] moments T p inv U v (c*pw (succ z) f) (input a v c z f x) A H) :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    let X := coordinates T
    let B := scale T v d y H
    Γ ⊢[PRAAx] le one B ⋏
      le (v*ap2 (sumF (reference X)) (d*(succ (fstT y)*d)) y) (limit (succ a) d A B) ⋏
      tests X (restricted T) (reference X) p inv K E v d A B y := by
  intro y d X B
  have pack := fields (Γ := Γ) a d v (c*pw z f) (params c z f x)
  unfold moments at h
  ipra_rcases h as ⟨e,iso,ref⟩
  have hr := funded (Γ := Γ) T (succ (fstT y)) v d y
  have paid := unscaled T _ _ _ _ _ _ (.eqRefl _) pack.andE₂.andE₂.andE₁ pack.andE₂.andE₁ hd hv ref
  refine .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _ hr hr) hh)
    (.andI ?_ (histories T p inv U a v c z f x A H K E hv hc hz e iso))
  refine le_congr (.eqRefl _) ?_ paid
  change Γ ⊢[PRAAx] limit (succ (fstT y)) d A B ≐ limit (succ a) d A B
  ipra_rw [pack.andE₁] using [SpreadTranslatedMoment.subst_limit]

#print axioms estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadActionTests
