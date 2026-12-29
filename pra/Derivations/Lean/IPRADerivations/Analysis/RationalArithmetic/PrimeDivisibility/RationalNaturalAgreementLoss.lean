import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationBounds
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NegativeAgreement

/-! # Cancelling a bounded natural multiplier in a rational congruence

A positive index at most r costs at most r digits even when the
index is divisible by the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalAlgebra (add_congr multiply_add multiply_negative multiply_commutative)
open RationalArithmetic (add multiply negative)
open RationalDeterminantPrimeIntegral (integral integral_add integral_negative denominator_valuation_zero)
open RationalSignedInteger (natCode)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k r j x y a b : PTm n}

theorem agree_mul (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integral p x) (ib : Γ ⊢[PRAAx] integral p b)
    (h : Γ ⊢[PRAAx] agreesAt p k x y) (g : Γ ⊢[PRAAx] agreesAt p k a b) :
    Γ ⊢[PRAAx] agreesAt p k (multiply x a) (multiply y b) :=
  agree_chain hp (agree_integral_factor hp ix g)
    (agree_congr (multiply_commutative b x) (multiply_commutative b y)
      (agree_integral_factor hp ib h))

theorem sDivisible_cancel_nat (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] le j r)
    (ix : Γ ⊢[PRAAx] integral p x)
    (h : Γ ⊢[PRAAx] sDivisible p (k+r) (multiply (natCode j) x)) :
    Γ ⊢[PRAAx] sDivisible p k x := by
  refine .andI ix ?_
  ipra_cases (zero_or_succ (zabs (numeratorOf x))) as [z,pos] with [hp,hj,hr,ix,h]
  · exact dvd_congr z.eqSymm (rem_zero _)
  let t := multiply (natCode j) x
  have mult := natural_multiple_value p j x hp hj (Common.one_le_of_pos pos)
  have lower := Valuation.exponent_le_of_dvd hp.andE₁ (Common.pos_of_one_le mult.andE₁) h.andE₂
  have upper := le_trans (Valuation.val_le hp.andE₁ (Common.pos_of_one_le hj)) hr
  have eq := mult.andE₂
  change _ ⊢[PRAAx] val p (zabs (numeratorOf t)) + (zero + val p (denominatorOf x)) ≐
    val p j + val p (zabs (numeratorOf x)) + val p (denominatorOf t) at eq
  ipra_rw* [denominator_valuation_zero p x hp ix,denominator_valuation_zero p t hp h.andE₁,
    zero_add,add_zero] at eq
  have budget := le_congr (.eqRefl _) eq lower
  apply Valuation.dvd_of_exponent_le
  ipra_le sl budget + sl upper

theorem agree_cancel_nat (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] le j r)
    (ix : Γ ⊢[PRAAx] integral p x) (iy : Γ ⊢[PRAAx] integral p y)
    (h : Γ ⊢[PRAAx] agreesAt p (k+r) (multiply (natCode j) x) (multiply (natCode j) y)) :
    Γ ⊢[PRAAx] agreesAt p k x y := by
  have iz := integral_add p x (negative y) hp ix (integral_negative p y hp iy)
  refine sDivisible_cancel_nat hp hj hr iz ?_
  exact sDivisible_congr _ _ ((multiply_add _ _ _).eqTrans
    (add_congr (.eqRefl _) (multiply_negative _ _))).eqSymm h

#print axioms agree_mul
#print axioms sDivisible_cancel_nat
#print axioms agree_cancel_nat

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
