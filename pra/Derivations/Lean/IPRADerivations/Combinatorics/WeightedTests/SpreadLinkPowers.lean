import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkCardinal
import IPRADerivations.Foundations.PowerTactics

/-! # Power estimates for weighted counts and terminal decay -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio

open_ipra
open SpreadMinorBudget (scale)
open SpreadFixerScore (multiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem predecessor (b N k f : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hn : Γ ⊢[PRAAx] le two N) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (pw (pw N k) f) (pw (pred (pw N k)) f*pw b f) := by
  have h : Γ ⊢[PRAAx] le two (pw N k) := le_trans hn (le_base_pw hk)
  have e := Common.pos_of_one_le (le_trans Common.one_le_two h)
  have step : Γ ⊢[PRAAx] le (pw N k) (pred (pw N k)*b) := by
    have q := le_congr (.eqRefl _) e h
    refine le_congr e.eqSymm (.eqRefl _) ?_
    ipra_le 𝔞 (pred (pw N k))*sl hb + sl q
  exact le_congr (.eqRefl _) (pw_mul_bases _ _ _) (pw_le_pw f step)

theorem assemble (b w T Q J V F X s f : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hq : Γ ⊢[PRAAx] le one Q)
    (ht : Γ ⊢[PRAAx] le (T*Q) (J*X*pw b s))
    (hj : Γ ⊢[PRAAx] le (pw J (num 4)) (pw (V*Q) (num 4)*pw b (num 30*w)))
    (hv : Γ ⊢[PRAAx] le V (F*pw b f))
    (hs : Γ ⊢[PRAAx] le (num 4*(s+f)) w) :
    Γ ⊢[PRAAx] le (pw T (num 4)) (pw b (num 31*w)*pw (F*X) (num 4)) := by
  apply Common.mul_cancel_le (pw_one_le hq (num 4))
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw (num 4) ht)) ?_
  have u := le_trans hj
    (mul_le_mul_right _ (pw_le_pw (num 4) (mul_le_mul_right Q hv)))
  have v := mul_le_mul_right (pw (X*pw b s) (num 4)) u
  have exp : Γ ⊢[PRAAx] le (num 30*w+num 4*(s+f)) (num 31*w) := by ipra_le sl hs
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) v) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (pw (Q*F*X) (num 4)) (pw_le_pw_exp hb exp))

/-- A saving of ten powers per place pays for two powers of
loss, six powers per fixed vector and the terminal factor eight. -/
theorem terminal_factor {b k f q r : PTm n}
    (hb : Γ ⊢[PRAAx] le (num 8) b) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one f) (hr : Γ ⊢[PRAAx] le r f)
    (hq : Γ ⊢[PRAAx] le (pw b (num 10)) q) :
    Γ ⊢[PRAAx] le (num 8*pw (scale b k) r*pw (pw b (two*f)) k) (pw (pw q f) k) := by
  have pos : Γ ⊢[PRAAx] le one b := by ipra_le! with [hb]
  have cost : Γ ⊢[PRAAx] le (one+num 6*k*r+two*f*k) (num 10*f*k) := by
    ipra_le 6*𝔞 k*sl hr + 2*𝔞 f*sl hk + 2*sl hf + 1
  unfold scale
  refine le_trans (mul_le_mul_right _ (mul_le_mul_right _ hb)) ?_
  refine le_trans ?_ (pw_le_pw k (pw_le_pw f hq))
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw_exp pos cost)

theorem terminal_diagonal {rank : PTm 2} {b k z i v f q C A : PTm n}
    (hb : Γ ⊢[PRAAx] le (num 8) b) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one f) (hr : Γ ⊢[PRAAx] le (inst2 rank i z) f)
    (hq : Γ ⊢[PRAAx] le (pw b (num 10)) q)
    (bound : Γ ⊢[PRAAx] le (pw (pw q f) k*(v*C)) (pw (pw b (two*f)) k*A)) :
    Γ ⊢[PRAAx] le (num 8*(multiplier rank b k z i v*C)) (one*A) := by
  have cost := terminal_factor hb hk hf hr hq
  have pos : Γ ⊢[PRAAx] le one b := by ipra_le! with [hb]
  apply Common.mul_cancel_le (pw_one_le (pw_one_le pos (two*f)) k)
  unfold multiplier
  ipra_le 𝔞 v*𝔞 C*sl cost + sl bound

#print axioms assemble
#print axioms terminal_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio
