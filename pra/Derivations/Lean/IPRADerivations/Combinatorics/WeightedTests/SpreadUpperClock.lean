import IPRADerivations.Combinatorics.WeightedTests.SpreadBesselLift
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkRoot

/-! # Upper endpoint of a rounded level

The window costs H + 2 binary steps. Rounding down the root costs
one more step after taking the (m − 1)-st power. Their combined
cost at exponent 2f fits in one power of the base per place. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.SpreadUpperClock

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRoot (weights)
open SpreadLinkRatio (lifts places combined)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reserve (b H : PTm n) (hh : Γ ⊢[PRAAx] le one H)
    (room : Γ ⊢[PRAAx] le (pw two (pw (H+two) two)) b) :
    Γ ⊢[PRAAx] le (pw (pw two (succ (succ H))*two) two) b := by
  have cost : Γ ⊢[PRAAx] le (two*(H+num 3)) (pw (H+two) two) := by
    ipra_rw [Common.pw_two]
    ipra_le 2*sl hh + 𝔞 H*𝔞 H
  exact le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw_exp Common.one_le_two cost)) room

theorem rounded (D r W a b H f : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (cost : Γ ⊢[PRAAx] le (two*a) r)
    (cut : Γ ⊢[PRAAx] le (D*pw W (two*f)) (pw (succ r) (two*f)))
    (width : Γ ⊢[PRAAx] le (pw (pw two (succ (succ H))*two) two) b) :
    Γ ⊢[PRAAx] le (pw (D*pw W (two*f)) a * pw (pw two (succ (succ H))) (two*f))
      (pw r (two*f*a)*pw b f) := by
  have step : Γ ⊢[PRAAx] le (pw (succ r) a) (pw r a*two) :=
    le_congr (congrAp2 powF (.eqRefl _) (by ipra_ring)) (.eqRefl _)
      (SpreadBesselLift.lifted r one a hr (by ipra_le! with [cost]))
  have h := le_trans (pw_le_pw a cut)
    (le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw (two*f) step))
  refine le_trans (mul_le_mul_right _ h) ?_
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left _ (pw_le_pw f width))

def window (b w u M N m f D P T H : PTm n) :=
  let K := two*f*pred m
  le (pw b (num 15*f)*pw P K*pw N (two*f))
    (pw b (two*(m*u))*pw w (two*(m*monus f u))*(pw (M*T) K*pw D (pred m))*
      pw (pw two (succ (succ H))) (two*f))

ipra_subst window

theorem transfer (b w u M N m ρ f D P T W r H : PTm n)
    (shape : Γ ⊢[PRAAx] m ≐ lifts ρ)
    (cost : Γ ⊢[PRAAx] le (two*lifts ρ) W)
    (lo : Γ ⊢[PRAAx] le W r)
    (hi : Γ ⊢[PRAAx] le (D*pw W (two*f)) (pw (succ r) (two*f)))
    (hh : Γ ⊢[PRAAx] le one H)
    (room : Γ ⊢[PRAAx] le (pw two (pw (H+two) two)) b)
    (h : Γ ⊢[PRAAx] window b w u M N m f D P T H) :
    Γ ⊢[PRAAx] le (pw N (two*f)*pw b (num 14*f)*pw (combined one (W*P) ρ f) two)
      (pw (pw M (places ρ f)*combined (weights b w u f) (r*T) ρ f) two) := by
  have e : Γ ⊢[PRAAx] pred (lifts ρ) ≐ two*ρ+one := by
    have a : Γ ⊢[PRAAx] lifts ρ ≐ succ (two*ρ+one) := by unfold lifts; ipra_ring
    exact (congrPred a).eqTrans (pred_succ _)
  have paid := le_trans cost lo
  unfold lifts at paid
  have d := rounded D r W (two*ρ+one) b H f (by ipra_le! with [paid])
    (by ipra_le! with [paid]) hi (reserve b H hh room)
  ipra_rw [shape] at h using [subst_window]
  dsimp only [window] at h
  ipra_rw [e] at h
  let K := two*f*(two*ρ+one)
  let L := lifts ρ
  have v := mul_le_mul_left
    (pw b (two*(L*u))*pw w (two*(L*monus f u))*pw (M*T) K) d
  have q := mul_le_mul_right (pw W K) h
  have hb := le_trans (pw_one_le Common.one_le_two _) room
  apply Common.mul_cancel_le (pw_one_le hb f)
  unfold combined weights places
  unfold K at v q
  unfold L at v
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) q) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) v

#print axioms transfer

end LeanProofs.IPRA.Combinatorics.WeightedTests.SpreadUpperClock
