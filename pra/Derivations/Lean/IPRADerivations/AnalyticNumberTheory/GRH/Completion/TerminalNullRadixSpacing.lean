import IPRADerivations.Foundations.DirectionLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPower

/-! Give each site a digit of base p^c. The site uses exponent J+c*s
in its own direction matrix while the edge tests retain exponent J. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteShift (J c s : PTm n) := J + c*s
ipra_subst siteShift

def siteWeight (p J c s : PTm n) := pw p (siteShift J c s)
ipra_subst siteWeight

theorem site_weight (p J c s : PTm n) :
    Γ ⊢[PRAAx] siteWeight p J c s ≐ pw p J * pw (pw p c) s :=
  (pw_add p J (c*s)).eqTrans (congrMul (.eqRefl _) (pw_pow p c s).eqSymm)

theorem site_weight_succ (p J c s : PTm n) :
    Γ ⊢[PRAAx] siteWeight p J c (succ s) ≐ siteWeight p J c s * pw p c :=
  (congrPw (.eqRefl _) ((congrAdd (.eqRefl J) (mul_succ c s)).eqTrans (add_assoc J _ _).eqSymm)).eqTrans
    (pw_add p (siteShift J c s) c)

theorem site_capacity (p J c Q F s L : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hs : Γ ⊢[PRAAx] lt s Q)
    (fit : Γ ⊢[PRAAx] le (pw p J * pw (pw p c) Q) F)
    (bound : Γ ⊢[PRAAx] le L (pw p c)) :
    Γ ⊢[PRAAx] le (siteWeight p J c s * L) F := by
  have step := le_congr (.eqRefl _) (site_weight_succ p J c s).eqSymm
    (mul_le_mul_left _ bound)
  have next := pw_le_pw_exp hp (add_le_add_left J (mul_le_mul_left c hs))
  exact le_trans step (le_trans (le_congr (.eqRefl _) (site_weight p J c Q) next) fit)

theorem site_digit_bound (p J c Q F s j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hs : Γ ⊢[PRAAx] lt s Q)
    (fit : Γ ⊢[PRAAx] le (pw p J * pw (pw p c) Q) F)
    (hj : Γ ⊢[PRAAx] lt j (pw p c)) :
    Γ ⊢[PRAAx] lt (siteWeight p J c s * j) F :=
  lt_of_lt_of_le (Order.mul_lt_mul_left (pw_one_le hp (siteShift J c s)) hj)
    (site_capacity p J c Q F s _ hp hs fit (le_refl _))

#print axioms site_weight
#print axioms site_weight_succ
#print axioms site_capacity
#print axioms site_digit_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
