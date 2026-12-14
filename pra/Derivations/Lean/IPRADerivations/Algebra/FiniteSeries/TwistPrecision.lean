import IPRADerivations.Algebra.FiniteSeries.TwistLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPrecision

/-! # Reduction of a twist exponent to coefficient precision

The exponent computed for a whole jet agrees modulo p^k with the
Teichmüller lift at precision k, independently of the degree cutoff.
It also agrees there with the k-fold iteration of the p^k-th power. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (teichmullerPower teichmuller_coherent teichmuller_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_exponent_reduce (p k d g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] rem (twistExponent p k d g) (pw p k) ≐ rem (teichmullerPower p k g) (pw p k) := by
  have pos := Common.pos_pw (Euler.N_pos hp.andE₁) k
  have room : Γ ⊢[PRAAx] le k (k * succ d) := le_of_eq_add (d := k*d) (by ipra_ring)
  have factor := (pw_succ (Γ := Γ) (pw p k) d).eqTrans (mul_comm _ _)
  exact (Division.rem_rem_of_mul pos (Common.pos_pw pos (succ d)) factor).eqTrans
    (teichmuller_coherent p k (k * succ d) g hp hk room hg)

theorem twist_exponent_power (p k d g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] rem (pw g (pw (pw p k) k)) (pw p k) ≐ rem (twistExponent p k d g) (pw p k) := by
  have room := le_congr (one_mul k) (mul_comm _ _) (mul_le_mul_right k hk)
  have high := teichmuller_coherent p k (succ (k*k)) g hp hk (le_trans room (le_succ_self _)) hg
  unfold teichmullerPower at high
  ipra_rw [pred_succ] at high using [rem,pw]
  ipra_rw [pw_pow] using [rem,pw]
  exact high.eqTrans (twist_exponent_reduce p k d g hp hk hg).eqSymm

theorem twist_exponent_unit (p k d g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] rem (pw (twistExponent p k d g) (pred p)) (pw p k) ≐ one := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine (Order.pw_rem_congr (Euler.N_pos hq) (twist_exponent_reduce p k d g hp hk hg) _).eqTrans ?_
  exact (teichmuller_unit p k g hp hk hg).eqTrans (Euler.rem_small hq hq)

#print axioms twist_exponent_reduce
#print axioms twist_exponent_power
#print axioms twist_exponent_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
