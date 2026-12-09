import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTail
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.InductTactics

/-!
# An elementary factorial bound and the dyadic tail of the exponential majorant

Natural-number facts for the Taylor tail of `SlackScheduleTail`. With
`S_k(K,U) = ∑_{j<k} U^(K+j)/(K+j)!`, kept as the numerator `tsum K U k` over `(K+k)!`
(`ExponentialTail.tsum`), proved here, as object derivations for free terms:

* `power_ratio_inv`: `(m+1)^j (m ∸ j) ≤ m^(j+1)` for all `m, j` (induction on `j`; the step is
  `(m+1)(m ∸ (j+1)) ≤ m (m ∸ j)`, `shrink`). It is the finite form of
  `(1 + 1/m)^j ≤ m/(m-j)`;
* `ratio_power`: `(m+1)^m ≤ 8 m^m`, from `power_ratio_inv` at the two halves `a = ⌊m/2⌋`,
  `b = m - a` of the exponent: `(m+1)^m a b ≤ m^(m+2)` and `m^2 ≤ 8ab` for `m ≥ 2`;
* `power_le_factorial`: `m^m ≤ 8^m m!` (induction on `m`);
* `dyadic_power_le_factorial`: `2^K U^K ≤ K!` when `16 U ≤ K`, since
  `(16U)^K ≤ K^K ≤ 8^K K!`;
* `tail_numerator_dyadic`: `tsum K U k · 2^K ≤ 2 (K+k)!` when `16 U ≤ K`, i.e.
  `∑_{K ≤ l < K+k} U^l/l! ≤ 2 · 2^-K` for every `k`: the terms from `K ≥ 2U` on have ratio at most
  `1/2` (`ExponentialTail.ratio_inv`), so the section is at most twice its first term `U^K/K!`.

The constant `16` replaces the `6` of the analytic argument (`U^K/K! ≤ (eU/K)^K`, `e/6 < 1/2`):
the bound `m^m ≤ 8^m m!` (instead of `m^m ≤ e^m m!`) costs the factor `8/e`.

Not proved here: nothing is assumed; the module has no hypotheses beyond the displayed `16 U ≤ K`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleFactorial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open ExponentialTail (tsum ratio_inv)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### `(1 + 1/m)^j ≤ m/(m - j)` -/

private theorem shrink_large {m j : PTm n} (h : Γ ⊢[PRAAx] le (succ j) m) :
    Γ ⊢[PRAAx] le (succ m*monus m (succ j)) (m*monus m j) := by
  have e := eq_add_of_le h
  have u : Γ ⊢[PRAAx] monus m j ≐ succ (monus m (succ j)) :=
    (congrMonus (e.eqTrans (by ipra_ring)) (.eqRefl j)).eqTrans (add_monus _ _)
  ipra_rw [u]; ipra_le 𝔞 j+1 with natEq e

/-- `(m+1)(m ∸ (j+1)) ≤ m (m ∸ j)`. -/
theorem shrink (m j : PTm n) : Γ ⊢[PRAAx] le (succ m*monus m (succ j)) (m*monus m j) := by
  ipra_cases le_total (succ j) m as [h, z]
  · exact shrink_large h
  · exact le_congr ((congrMul (.eqRefl _) (show _ ⊢[PRAAx] monus m (succ j) ≐ zero from z)).eqTrans (mul_zero _)).eqSymm
      (.eqRefl _) (zero_le _)

def ratioLaw (m j : PTm n) : Fm PTm n := le (pw (succ m) j*monus m j) (pw m (succ j))
ipra_subst ratioLaw

theorem ratio_zero (m : PTm n) : Γ ⊢[PRAAx] ratioLaw m zero := by
  unfold ratioLaw
  ipra_rw [pw_zero _, monus_zero m, pw_succ m zero, pw_zero m, one_mul m]; exact le_refl m

theorem ratio_step (m j : PTm n) (ih : Γ ⊢[PRAAx] ratioLaw m j) : Γ ⊢[PRAAx] ratioLaw m (succ j) :=
  le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left (pw (succ m) j) (shrink m j)))
    (le_congr (by ipra_ring) (by ipra_pow_eq) (mul_le_mul_left m ih))

/-- `(m+1)^j (m ∸ j) ≤ m^(j+1)`. -/
theorem power_ratio_inv (m j : PTm n) : Γ ⊢[PRAAx] le (pw (succ m) j*monus m j) (pw m (succ j)) := by
  have all : Γ ⊢[PRAAx] .all (ratioLaw (Syn.shift m) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_ratioLaw]
    · exact ratio_zero m
    · exact ratio_step (Syn.shift m) (var 0) Prf.hyp0
  change Γ ⊢[PRAAx] ratioLaw m j
  ipra_simpa_inst [subst_ratioLaw] using all.allE j

/-! ### `(m+1)^m ≤ 8 m^m` -/

/-- The case `m ≥ 2`. -/
theorem ratio_power_large (m : PTm n) (h : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] le (pw (succ m) m) (num 8*pw m m) := by
  have hd : Γ ⊢[PRAAx] (two : PTm n) ≐ succ one := .eqRefl _
  let a := quo m two
  let b := monus m a
  have h2a : Γ ⊢[PRAAx] le (two*a) m := Division.mul_quo_le hd
  have hlt : Γ ⊢[PRAAx] lt m (two*succ a) := Division.lt_mul_succ_quo hd
  have ha1 : Γ ⊢[PRAAx] le one a := Division.le_quo_of_mul_le hd (by ipra_le sl h)
  have ham : Γ ⊢[PRAAx] le a m := by ipra_le sl h2a+𝔞 a
  have em : Γ ⊢[PRAAx] m ≐ a+b := eq_add_of_le ham
  have hab : Γ ⊢[PRAAx] le a b := by ipra_le sl h2a with -natEq em
  have hb2 : Γ ⊢[PRAAx] le b (two*a) := by ipra_le sl hlt+sl ha1 with natEq em
  have mb : Γ ⊢[PRAAx] monus m b ≐ a := (congrMonus em (.eqRefl b)).eqTrans (add_monus a b)
  have i1 : Γ ⊢[PRAAx] le (pw (succ m) a*b) (pw m (succ a)) := power_ratio_inv m a
  have i2 : Γ ⊢[PRAAx] le (pw (succ m) b*a) (pw m (succ b)) :=
    le_congr (congrMul (.eqRefl _) mb) (.eqRefl _) (power_ratio_inv m b)
  have key : Γ ⊢[PRAAx] le (pw (succ m) m*(a*b)) (pw m m*(m*m)) :=
    le_congr (by ipra_pow_eq with [em]) (by ipra_pow_eq with [em])
      (le_trans (mul_le_mul_right _ i1) (mul_le_mul_left _ i2))
  have sq : Γ ⊢[PRAAx] le (m*m) (num 8*(a*b)) := by
    ipra_le 𝔞 a*sl hab+𝔞 b*sl hb2+3*𝔞 a*𝔞 b with -(𝔞 m+𝔞 a+𝔞 b)*natEq em
  have final : Γ ⊢[PRAAx] le (m*m*pw (succ m) m) (m*m*(num 8*pw m m)) := by
    ipra_le 8*sl key+𝔞 (pw (succ m) m)*sl sq
  have pos : Γ ⊢[PRAAx] le one (m*m) := by ipra_le sl h*𝔞 m+2*sl h+3
  exact mul_le_cancel_at (Common.pos_of_one_le pos) final

/-- `(m+1)^m ≤ 8 m^m`. -/
theorem ratio_power (m : PTm n) : Γ ⊢[PRAAx] le (pw (succ m) m) (num 8*pw m m) := by
  ipra_cases lt_or_le m two as [hm2, hge]
  · ipra_cases zero_or_succ m as [z, s] with [hm2]
    · ipra_rw [z]; ipra_pow_le
    · have o := le_antisymm (Common.le_of_lt_succ hm2) (Common.one_le_of_pos s)
      ipra_rw [o]; ipra_pow_le
  · exact ratio_power_large m hge

/-! ### `m^m ≤ 8^m m!` -/

def factLaw (m : PTm n) : Fm PTm n := le (pw m m) (pw (num 8) m*fact m)
ipra_subst factLaw [fact]

theorem fact_law_zero : Γ ⊢[PRAAx] factLaw (zero : PTm n) := by
  unfold factLaw
  ipra_rw [pw_zero zero, pw_zero (num 8), fact_zero zero, one_mul one]; exact le_refl one

theorem fact_law_step (m : PTm n) (ih : Γ ⊢[PRAAx] factLaw m) : Γ ⊢[PRAAx] factLaw (succ m) :=
  le_congr (by ipra_pow_eq) (by ipra_rw [pw_succ (num 8) m, fact_succ m zero]; ipra_ring)
    (le_trans (mul_le_mul_right (succ m) (ratio_power m))
      (mul_le_mul_right _ (mul_le_mul_left _ (show Γ ⊢[PRAAx] le (pw m m) (pw (num 8) m*fact m) from ih))))

/-- `m^m ≤ 8^m m!`. -/
theorem power_le_factorial (m : PTm n) : Γ ⊢[PRAAx] le (pw m m) (pw (num 8) m*fact m) := by
  have all : Γ ⊢[PRAAx] .all (factLaw (var 0 : PTm (n+1))) := by
    ipra_qfind (le_QF _ _) [subst_factLaw]
    · exact fact_law_zero
    · exact fact_law_step (var 0) Prf.hyp0
  change Γ ⊢[PRAAx] factLaw m
  ipra_simpa_inst [subst_factLaw] using all.allE m

/-! ### The dyadic first term and the dyadic tail -/

/-- `2^K U^K ≤ K!` for `16 U ≤ K`. -/
theorem dyadic_power_le_factorial (U K : PTm n) (hK : Γ ⊢[PRAAx] le (num 16*U) K) :
    Γ ⊢[PRAAx] le (pw two K*pw U K) (fact K) :=
  mul_le_cancel_at (Common.pos_of_one_le (by ipra_pow_le : Γ ⊢[PRAAx] le one (pw (num 8) K)))
    (le_congr (by ipra_pow_eq) (.eqRefl _) (le_trans (pw_le_pw K hK) (power_le_factorial K)))

/-- `∑_{K ≤ l < K+k} U^l/l! ≤ 2 · 2^-K` for `16 U ≤ K`: `tsum K U k · 2^K ≤ 2 (K+k)!`. -/
theorem tail_numerator_dyadic (U K k : PTm n) (hK : Γ ⊢[PRAAx] le (num 16*U) K) :
    Γ ⊢[PRAAx] le (tsum K U k*pw two K) (two*fact (K+k)) := by
  have h2 : Γ ⊢[PRAAx] le (U+U) K := le_trans (by ipra_le 14*𝔞 U) hK
  have ti := ratio_inv h2 k
  have l4 := dyadic_power_le_factorial U K hK
  have core : Γ ⊢[PRAAx] le (fact K*(tsum K U k*pw two K)) (fact K*(two*fact (K+k))) := by
    ipra_le 𝔞 (pw two K)*sl ti+2*𝔞 (fact (K+k))*sl l4+2*𝔞 (pw two K)*𝔞 (pw U (K+k))*𝔞 (fact K)
  exact mul_le_cancel_at (fact_pos K) core

#print axioms power_ratio_inv
#print axioms ratio_power
#print axioms power_le_factorial
#print axioms tail_numerator_dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleFactorial
