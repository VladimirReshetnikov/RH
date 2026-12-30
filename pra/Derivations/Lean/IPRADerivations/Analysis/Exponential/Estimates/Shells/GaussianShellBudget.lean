import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.BrunElementary
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.SubstCommand

/-!
# Dyadic bounds for boxes of variable rank

The whole box of radius `r` bounds the number of terms in a shell.
The exponent reserves a factor of `2^r` after allowing for the box and
an optional polynomial weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellBudget

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.BrunElementary (succ_le_two_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rate (N r : PTm n) := (two * N + one) * r

ipra_subst rate

theorem box_volume (N r : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ (two * r)) N) (pw two (two * N * r)) := by
  have e : Γ ⊢[PRAAx] two * r * N ≐ two * N * r := by ipra_ring
  exact le_congr (.eqRefl _)
    ((pw_pow two (two * r) N).eqTrans (congrAp2 powF e (.eqRefl _)))
    (pw_le_pw N (succ_le_two_pow (two * r)))

theorem box_budget (N r : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ (two * r)) N * pw two r) (pw two (rate N r)) := by
  have e : Γ ⊢[PRAAx] two * N * r + r ≐ rate N r := by unfold rate; ipra_ring
  exact le_congr (.eqRefl _)
    ((pw_add two (two * N * r) r).eqSymm.eqTrans (congrAp2 powF e (.eqRefl _)))
    (mul_le_mul_right (pw two r) (box_volume N r))

theorem polynomial_budget (N d r : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ (two * r)) N * pw (succ (two * r)) d * pw two r)
      (pw two (rate (N + d) r)) :=
  le_congr (congrMul (pw_add (succ (two * r)) N d) (.eqRefl _)) (.eqRefl _)
    (box_budget (N + d) r)

theorem rate_le (N r a b c : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le (c * (two * N + one)) r)
    (h : Γ ⊢[PRAAx] le (r * r * b) (c * a)) :
    Γ ⊢[PRAAx] le (rate N r * b) a := by
  have e : Γ ⊢[PRAAx] c * (two * N + one) * r * b ≐ c * (rate N r * b) := by
    unfold rate
    ipra_ring
  refine Common.mul_cancel_le hc (le_trans ?_ h)
  exact le_congr e (.eqRefl _) (mul_le_mul_right b (mul_le_mul_right r hr))

#print axioms box_volume
#print axioms box_budget
#print axioms polynomial_budget
#print axioms rate_le

end LeanProofs.IPRA.Analysis.GaussianShellBudget
