import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeFactorDigits
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda

/-! # A factorial bound for the first moment of a prime Euler product

Charge each prime three times its binary length for each occurrence in
X!. For p ≤ X this dominates X times the binary length divided by p−1.
The total charge at X = 2^L is at most 6 L X.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength subst_binaryLength)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (qB' qB'_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (legendre_fact)
open FactorVector (digitBody digits digits_bound subst_isP)
open Primes (prime factorial_positive)
open Valuation (val subst_val isP_of_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X : PTm n}

/-- Keep the first summand in Legendre's formula. -/
theorem floor_le_val (hp : Γ ⊢[PRAAx] prime p) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (quo X p) (val p (fact X)) :=
  le_congr ((qB'_at zero p X).eqTrans (congrAp2 quoF (.eqRefl X) (pw_one p)))
    (legendre_fact hp X).eqSymm (term_le_sum qB' (i := zero) hX)

/-- The quotient q is positive, so p q + p − 1 ≤ 3 (p − 1) q. -/
theorem floor_bound (hp : Γ ⊢[PRAAx] le two p) (hpX : Γ ⊢[PRAAx] le p X) :
    Γ ⊢[PRAAx] le X (num 3 * pred p * quo X p) := by
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp)
  have lo := Division.le_quo_of_mul_le pos (le_congr (Common.mul_one_right p).eqSymm (.eqRefl X) hpX)
  have hi : Γ ⊢[PRAAx] le (succ X) (p * succ (quo X p)) := Division.lt_mul_succ_quo pos
  ipra_le sl hi + 𝔞 (quo X p) * sl hp + 𝔞 (pred p) * sl lo with
    -(2 * 𝔞 (quo X p) + 1) * natEq pos

theorem point (hp : Γ ⊢[PRAAx] prime p) (hpX : Γ ⊢[PRAAx] le p X) :
    Γ ⊢[PRAAx] le (X * binaryLength p) (pred p * (num 3 * inst2 digitBody p (fact X))) := by
  have floor := floor_le_val hp (le_trans Common.one_le_two (le_trans hp.andE₁ hpX))
  have bound := le_trans (floor_bound hp.andE₁ hpX) (mul_le_mul_left _ floor)
  have atP : Γ ⊢[PRAAx] inst2 digitBody p (fact X) ≐ binaryLength p * val p (fact X) := by
    unfold inst2 digitBody
    rw [PTm.subst_mul, PTm.subst_mul, subst_isP, subst_val, subst_binaryLength]
    exact congrMul (.eqRefl _) ((congrMul (isP_of_prime hp) (.eqRefl _)).eqTrans (one_mul _))
  ipra_le 𝔞 (binaryLength p) * sl bound with 3 * 𝔞 (pred p) * natEq atP

def charge : PTm 2 := num 3 * digitBody

theorem charge_at (p D : PTm n) :
    Γ ⊢[PRAAx] inst2 charge p D ≐ num 3 * inst2 digitBody p D := by
  unfold charge inst2
  rw [PTm.subst_mul, PTm.subst_num]
  exact .eqRefl _

theorem point_charge (hp : Γ ⊢[PRAAx] prime p) (hpX : Γ ⊢[PRAAx] le p X) :
    Γ ⊢[PRAAx] le (X * binaryLength p) (pred p * inst2 charge p (fact X)) :=
  le_congr (.eqRefl _) (congrMul (.eqRefl _) (charge_at p _).eqSymm) (point hp hpX)

theorem total_of_le {L : PTm n} (hX : Γ ⊢[PRAAx] le X (pw two L)) :
    Γ ⊢[PRAAx] le (ap2 (sumF charge) (succ X) (fact X)) (num 6 * L * X) := by
  have small := le_trans (HarmonicLambda.fact_le_pow X) (pw_le_pw X hX)
  have upper := digits_bound (succ X) (fact X) (L * X) (factorial_positive X)
    (le_congr (.eqRefl _) (pw_pow two L X) small)
  have scale : Γ ⊢[PRAAx] ap2 (sumF charge) (succ X) (fact X) ≐
      num 3 * digits (succ X) (fact X) := by
    refine sum_scale_bounded charge digitBody _ _ _ _ ?_
    ipra_enter [_hi]
    exact charge_at _ _
  exact le_congr scale.eqSymm (by ipra_ring) (mul_le_mul_left (num 3) upper)

theorem total (L : PTm n) :
    let X := pw two L
    Γ ⊢[PRAAx] le (ap2 (sumF charge) (succ X) (fact X)) (num 6 * L * X) :=
  total_of_le (le_refl (pw two L))

#print axioms point
#print axioms point_charge
#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
