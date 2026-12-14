import IPRADerivations.Algebra.FiniteSeries.TwistPrecision

/-! # An inverse for the twist exponent at full jet precision

A modular inverse at p gives inverse Teichmüller lifts at precision
k(d+1). The k-fold iteration of the p^k-th power on the inverse
already attains this precision when d + 1 ≤ k. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (teichmullerPower teichmuller_coherent teichmuller_inverse)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_lift_inverse (p k d g j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] le (succ d) k)
    (inv : Γ ⊢[PRAAx] rem (g * j) p ≐ one) :
    Γ ⊢[PRAAx] rem (twistExponent p k d g * pw j (pw (pw p k) k)) (pw (pw p k) (succ d)) ≐ one := by
  have hj : Γ ⊢[PRAAx] neg (dvd p j) := by
    refine .impI (succ_ne_zero' _ (inv.wk.eqSymm.eqTrans ?_))
    refine (rem_mul_congr_both (Euler.N_pos hp.andE₁.wk) (.eqRefl _) (Prf.hyp0.eqTrans (rem_zero _).eqSymm)).eqTrans ?_
    exact (congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _)
  have index := Common.one_le_mul _ _ hk (le_trans hd (le_succ_self _))
  have hq := le_trans hp.andE₁ (le_base_pw index)
  have room := le_trans (mul_le_mul_left k hdk) (le_succ_self _)
  have high := teichmuller_coherent p (k * succ d) (succ (k * k)) j hp index room hj
  unfold teichmullerPower at high
  ipra_rw [pred_succ] at high using [rem,pw]
  unfold twistExponent
  ipra_rw [pw_pow,pw_pow] using [rem,pw]
  exact (rem_mul_congr_both (Euler.N_pos hq) (Euler.rem_rem hq _) high).eqTrans
    (teichmuller_inverse p _ g j hp index inv)

#print axioms twist_lift_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
