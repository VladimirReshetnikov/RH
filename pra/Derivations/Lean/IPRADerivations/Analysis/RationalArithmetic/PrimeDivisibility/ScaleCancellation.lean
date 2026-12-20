import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationBounds
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralSum
import IPRADerivations.Core.OrderTactics
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber

/-! # Cancelling natural prime powers in rational congruences

A multiplier that becomes integral after scaling by p^v loses at most v
digits of agreement. This includes precision zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArithmetic (multiply multiply_guard)
open RationalPrimeValuation (nonzero)
open RationalNormalForm (wellFormed)
open RationalRepresentations (represents_multiply represents_self)
open RationalAlgebra (multiply_associative multiply_add multiply_negative add_congr)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Failure of a prime-power divisibility test detects a nonzero numerator. -/
theorem nonzero_of_not_divisible {p k z : PTm n}
    (hz : Γ ⊢[PRAAx] integral p z) (live : Γ ⊢[PRAAx] neg (sDivisible p k z)) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero z := by
  apply OrderTactics.one_le_of_ne_zero
  exact .impI (live.wk.impE (.andI hz.wk (dvd_congr Prf.hyp0.eqSymm (rem_zero _))))

theorem natural_nonzero (p k z x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] z ≐ natCode x) (live : Γ ⊢[PRAAx] neg (sDivisible p k z)) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero z :=
  nonzero_of_not_divisible
    (sDivisible_congr p zero h.eqSymm (sDivisible_zero_exp (nat_integral p x hp))).andE₁ live

#print axioms natural_nonzero
#print axioms nonzero_of_not_divisible

theorem cancel_power (p u k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] dvd (pw p (u+k)) (pw p u * x)) :
    Γ ⊢[PRAAx] dvd (pw p k) x := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine GcdFiber.dvd_cancel (Common.pos_of_one_le (pw_one_le pos u))
    (Common.pos_of_one_le (pw_one_le pos k)) ?_
  exact (congrAp2 remF (.eqRefl _) (pw_add p u k).eqSymm).eqTrans h

theorem scaled_reflect (p u k z x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] z ≐ natCode (pw p u * x)) (hd : Γ ⊢[PRAAx] sDivisible p (u+k) z) :
    Γ ⊢[PRAAx] rem x (pw p k) ≐ zero :=
  cancel_power p u k x hp (dvd_congr (natural_size _) (sDivisible_congr p _ h hd).andE₂)

#print axioms cancel_power
#print axioms scaled_reflect

/-- Scaling a natural code by p^u preserves failure of divisibility at the shifted exponent. -/
theorem preserve_obstruction (p u K z w t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] z ≐ natCode (pw p u * t))
    (h : Γ ⊢[PRAAx] w ≐ natCode t)
    (live : Γ ⊢[PRAAx] neg (sDivisible p K w)) :
    Γ ⊢[PRAAx] neg (sDivisible p (u+K) z) := by
  refine .impI (live.wk.impE (sDivisible_congr p K h.wk.eqSymm (.andI (nat_integral p t hp.wk) ?_)))
  exact dvd_congr (natural_size t).eqSymm (scaled_reflect p u K z t hp.wk hz.wk Prf.hyp0)

/-- If a product represents this scaled code, each factor is nonzero. Retain the
divisibility obstruction on the product together with the right factor's nonvanishing. -/
theorem unscale_sum (p u K x r w t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] multiply r x ≐ natCode (pw p u * t))
    (h : Γ ⊢[PRAAx] w ≐ natCode t)
    (live : Γ ⊢[PRAAx] neg (sDivisible p K w)) :
    Γ ⊢[PRAAx] nonzero x ⋏ neg (sDivisible p (u+K) (multiply r x)) := by
  have ne := preserve_obstruction p u K _ w t hp hz h live
  exact .andI (RationalPrimeFactors.factors r x (natural_nonzero _ _ _ _ hp hz ne)).andE₂ ne

#print axioms preserve_obstruction
#print axioms unscale_sum

theorem cancel_divisible_power (p k v z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] wellFormed z)
    (h : Γ ⊢[PRAAx] sDivisible p (k+v) (multiply (natCode (pw p v)) z)) :
    Γ ⊢[PRAAx] sDivisible p k z := by
  refine .andI (RationalPrimeIntegralSum.integral_of_nonnegative _ _ hp hz ?_) ?_
  · ipra_enter [nz] with [hp,h]
    let y := multiply (natCode (pw p v)) z
    have e := natural_multiple_value p (pw p v) z hp
      (pw_one_le (le_trans Common.one_le_two hp.andE₁) v) nz
    have den := denominator_valuation_zero p y hp h.andE₁
    have bound := ValuationAdd.le_val_of_dvd hp.andE₁ (Common.pos_of_one_le e.andE₁) h.andE₂
    have low := le_congr (RationalPrimeValuation.val_prime_power p v hp).eqSymm (.eqRefl _)
      (le_trans (le_add_left v k) bound)
    have price : _ ⊢[PRAAx] zle (ZT.ofNat (Valuation.val p (pw p v))) (RationalPrimeValuation.value p y) :=
      le_congr ((congrAdd (.eqRefl _) den).eqTrans (add_zero _)).eqSymm (add_zero _).eqSymm low
    ipra_zle zsl price with -ZT.toZ_eq e.andE₂
  · have r := represents_multiply _ _ _ _ _ _ (natCode_represents (Γ := Γ) (pw p v)) (represents_self z)
    have d := absolute_multiple _ _ _ _ _ hp (sDivisible_congr_exp p _ (add_comm k v) h) r
    exact cancel_power _ _ _ _ hp (dvd_congr (zabs_scale _ _) d)

theorem coupling_precision (p k v c x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p v)) c))
    (h : Γ ⊢[PRAAx] agreesAt p (k+v) x y) :
    Γ ⊢[PRAAx] agreesAt p k (multiply c x) (multiply c y) := by
  have d := sDivisible_congr_exp p _ (zero_add _) (sDivisible_multiply hp (sDivisible_zero_exp hc) h)
  have scaled := sDivisible_congr _ _ (multiply_associative _ _ _) d
  exact sDivisible_congr _ _ ((multiply_add _ _ _).eqTrans (add_congr (.eqRefl _) (multiply_negative _ _)))
    (cancel_divisible_power p k v _ hp (multiply_guard _ _) scaled)

theorem integral_raise (p a b y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le a b) (it : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p a)) y)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p b)) y) := by
  have e := (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans
    ((pw_add p a (monus b a)).eqTrans (mul_comm _ _))
  let q := pw p (monus b a)
  have mul := RationalDeterminantPrimeIntegral.integral_multiply _ _ _ hp (nat_integral p q hp) it
  have eq := (RationalAlgebra.multiply_congr (GaussianRationalSyntheticBounds.natCode_congr e) (.eqRefl y)).eqTrans
    ((RationalAlgebra.multiply_congr (GaussianRationalSyntheticBounds.natCode_multiply _ _).eqSymm (.eqRefl y)).eqTrans
      (multiply_associative _ _ _))
  ipra_rw [eq] using [RationalDeterminantPrimeIntegral.subst_integral]
  exact mul

#print axioms integral_raise
#print axioms cancel_divisible_power
#print axioms coupling_precision

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
