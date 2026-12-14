import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics

/-! # Divisors of prime powers with a precision reserve

A divisor of a prime power strictly smaller than p^(k+1) divides p^k.
This leaves two powers of p in the complementary factor of
gcd(j p^(j+1), p^(2d)) for 4 ≤ j ≤ d and p ≥ 3. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_of_eq' gcd_dvd' dvd_le')
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_reserve)
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Descend through the powers of p by finding p in the complementary factor. -/
theorem small_power_divisor (p k t g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hg : Γ ⊢[PRAAx] le one g)
    (small : Γ ⊢[PRAAx] lt g (pw p (succ k)))
    (div : Γ ⊢[PRAAx] dvd g (pw p (k + t))) :
    Γ ⊢[PRAAx] dvd g (pw p k) := by
  suffices h : Γ ⊢[PRAAx] dvd g (pw p (k + t)) ⟶ dvd g (pw p k) from h.impE div
  ipra_induct t using [pw,dvd]
  · exact .impI (dvd_congr (congrAp2 powF (add_zero _) (.eqRefl _)) Prf.hyp0)
  refine .impI ?_
  ipra_step [ih,top] with [hp,hg,small] using [subst_prime,pw,dvd]
  ipra_scope i sh Δ shifting [p,k,g]
  let a := k' + i
  let y := quo (pw p' (succ a)) g'
  have high := dvd_congr (congrAp2 powF (add_succ _ _) (.eqRefl _)) top
  have split := eq_of_dvd' (Common.pos_of_one_le hg) high
  have positive := le_trans Common.one_le_two hp.andE₁
  have bound := lt_of_lt_of_le small
    (pw_le_pw_exp positive (Common.succ_le_succ (le_add_right k' i)))
  have self := dvd_of_eq' (Common.pos_of_one_le (pw_one_le positive (succ a))) (Common.mul_one_right _).eqSymm
  have step := prime_dvd_of_small_factor p' _ g' y hp hg bound (dvd_congr split self)
  have factor := eq_of_dvd' (prime_eq_succ_pred hp) step
  refine ih.impE (dvd_of_eq' (Common.pos_of_one_le hg) (w := quo y p') ?_)
  refine mul_eq_cancel_at (prime_eq_succ_pred hp) ?_
  refine (mul_comm _ _).eqTrans ((pw_succ _ _).eqSymm.eqTrans (split.eqTrans ?_))
  refine (congrMul (.eqRefl _) factor).eqTrans ?_
  change Δ ⊢[PRAAx] g' * (p' * quo y p') ≐ p' * (g' * quo y p')
  ipra_ring

/-- Every factor beyond k in the modulus can be retained alongside the gcd. -/
theorem gcd_mul_power_dvd (p k t c q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c)
    (small : Γ ⊢[PRAAx] lt c (pw p (succ k))) (hq : Γ ⊢[PRAAx] q ≐ pw p (k + t)) :
    Γ ⊢[PRAAx] dvd (gcd c q * pw p t) q := by
  let g := gcd c q
  have pos := Common.pos_of_one_le hc
  have hg := gcd_pos (B := q) pos
  have div := gcd_dvd' (b := q) pos
  have bound := lt_of_le_of_lt (dvd_le' hg div.andE₁ pos) small
  have low := small_power_divisor p k t g hp (Common.one_le_of_pos hg) bound (dvd_congr hq div.andE₂)
  have eq := eq_of_dvd' hg low
  have powpos := pw_one_le (le_trans Common.one_le_two hp.andE₁) t
  refine dvd_of_eq' (Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_of_pos hg) powpos))
    (w := quo (pw p k) g) ?_
  exact (hq.eqTrans (pw_add _ _ _)).eqTrans ((congrMul eq (.eqRefl _)).eqTrans (by ipra_ring))

/-- Bound the index using 2^(j−3) ≥ j−2 and 3(j−2) > j. -/
theorem index_lt_short_power (p j : PTm n)
    (hp : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] le (succ (succ two)) j) :
    Γ ⊢[PRAAx] lt j (pw p (monus j two)) := by
  let a := monus j (succ two)
  have h₂ := le_trans (le_succ_self two) hp
  have hj₃ := le_trans (le_succ_self (succ two)) hj
  have split := eq_add_of_le hj₃
  have diff := eq_add_of_le (le_trans (le_succ_self two) hj₃)
  have shift : Γ ⊢[PRAAx] monus j two ≐ succ a := by
    refine add_left_cancel (a := two) (diff.eqSymm.eqTrans (split.eqTrans ?_))
    dsimp only [a]
    ipra_ring
  have bound : Γ ⊢[PRAAx] lt j (succ a * succ two) := by
    dsimp only [a]
    ipra_le! with [split,hj]
  refine lt_congr (.eqRefl _) ((congrAp2 powF shift (.eqRefl p)).eqTrans (pw_succ _ _)).eqSymm ?_
  exact lt_of_lt_of_le bound (Common.mul_le_mul (le_trans (amplitude_reserve a) (pw_le_pw a h₂)) hp)

theorem index_power_lt (p j t k : PTm n)
    (hp : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] le (succ (succ two)) j)
    (ht : Γ ⊢[PRAAx] le (monus j two + t) k) :
    Γ ⊢[PRAAx] lt (j * pw p t) (pw p k) := by
  have pos := le_trans Common.one_le_two (le_trans (le_succ_self _) hp)
  have bound := Order.mul_lt_mul_right (pw_one_le pos t) (index_lt_short_power p j hp hj)
  exact lt_of_lt_of_le bound (le_congr (pw_add _ _ _) (.eqRefl _) (pw_le_pw_exp pos ht))

theorem index_power_square_lt (p d j : PTm n)
    (hp : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] le (succ (succ two)) j)
    (hd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] lt (j * pw p (pred j) * p * pw p two) (pw p (d + d)) := by
  have hj₂ : Γ ⊢[PRAAx] le two j := by ipra_le! with [hj]
  have step := Common.pos_of_one_le (le_trans Common.one_le_two hj₂)
  have eq := (congrAp2 powF step (.eqRefl p)).eqTrans (pw_succ _ _)
  refine lt_congr ?_ (.eqRefl _) (index_power_lt p j (j + two) (d + d) hp hj ?_)
  · refine (congrMul (.eqRefl _) ((pw_add _ _ _).eqTrans (congrMul eq (.eqRefl _)))).eqTrans ?_
    ipra_ring
  · ipra_le! with [eq_add_of_le hj₂,hd]

theorem gcd_index_power_mul_square_dvd (p d j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hj : Γ ⊢[PRAAx] le (succ (succ two)) j) (hd : Γ ⊢[PRAAx] le j d) :
    let q := pw p (d + d)
    Γ ⊢[PRAAx] dvd (gcd (j * pw p (succ j)) q * pw p two) q := by
  dsimp only
  have hj₂ : Γ ⊢[PRAAx] le two j := by ipra_le! with [hj]
  have hd₂ : Γ ⊢[PRAAx] le two (d + d) := by ipra_le! with [hj₂,hd]
  have split := eq_add_of_le hd₂
  have positive := Common.one_le_mul _ _ (le_trans Common.one_le_two hj₂)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ j))
  refine gcd_mul_power_dvd p (monus (d + d) two) two _ _ hp positive ?_
    (congrAp2 powF (split.eqTrans (add_comm _ _)) (.eqRefl p))
  refine index_power_lt _ _ _ _ h₃ hj ?_
  ipra_le! with [eq_add_of_le hj₂,split,hd]

#print axioms small_power_divisor
#print axioms gcd_mul_power_dvd
#print axioms index_lt_short_power
#print axioms index_power_lt
#print axioms index_power_square_lt
#print axioms gcd_index_power_mul_square_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation
