import IPRADerivations.Combinatorics.KummerDigits
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.NumeralPrimes

/-! Local exponential terms in the coordinate T with T^D = p and π = T^I.
The numerator of the m-th term has T-exponent (p+1+I)m. The p-part
of p^m m! uses exactly D(m+v_p(m!)) units of that exponent.
The remaining exponent equals C times the base-p digit sum of m. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.KummerDigits (ds legendre_sum)
open Primes (prime)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_le)
open Valuation (val)
open WeightedMangoldt (pw_dvd_pw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scales (p D I C : PTm n) :=
  le one D ⋏ D ≐ monus p one*C ⋏ p+one+I ≐ D+C
ipra_subst scales

def inertDegree (p : PTm n) := monus p one*(p+one)
def ramifiedDegree (p : PTm n) := monus p one*two
ipra_subst inertDegree
ipra_subst ramifiedDegree

theorem inert_square_of_pos (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] succ (inertDegree p) ≐ p*p := by
  unfold inertDegree
  ipra_lc -𝔞 (p+one)*natEq (eq_add_of_le hp)

theorem inert_square (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] succ (inertDegree p) ≐ p*p :=
  inert_square_of_pos p (le_trans Common.one_le_two hp.andE₁)

theorem inert_degree (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le two (inertDegree p) :=
  le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul
    (Common.one_le_monus_of_lt one p hp) (le_trans hp (le_add_right p one)))

theorem ramified_degree (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le two (ramifiedDegree p) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right two (Common.one_le_monus_of_lt one p hp))

theorem inert_width (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (p+one) (inertDegree p) :=
  le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right (p+one) (Common.one_le_monus_of_lt one p hp.andE₁))

theorem ramified_width (p : PTm n) (hp : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (p+one) (ramifiedDegree p) := by
  unfold ramifiedDegree
  refine le_of_eq_add (d := monus p (succ two)) ?_
  ipra_lc natEq (eq_add_of_le hp) - 2 * natEq (eq_add_of_le (le_trans (Common.one_le_succ two) hp))

theorem inert_three_degree :
    Γ ⊢[PRAAx] inertDegree (num 3 : PTm n) ≐ num 8 := by
  have hp : Γ ⊢[PRAAx] prime (num 3 : PTm n) := prime_num 3 1 (by decide) (by decide) (by decide)
  exact succ_inj ((inert_square _ hp).eqTrans
    (Foundations.NumeralPrimes.num_mul 3 3))

theorem inert_three_width :
    Γ ⊢[PRAAx] le two (inertDegree (num 3 : PTm n)) :=
  le_congr (.eqRefl _) inert_three_degree.eqSymm (num_le (a := 2) (b := 8) (by decide))

theorem inert (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] scales p (inertDegree p) (inertDegree p) (p+one) :=
  .andI (Common.one_le_mul _ _ (Common.one_le_monus_of_lt _ _ hp.andE₁) (le_add_left _ _))
    (.andI (.eqRefl _) (add_comm _ _))

theorem ramified (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] scales p (ramifiedDegree p) (monus p one) two := by
  refine .andI (Common.one_le_mul _ _ (Common.one_le_monus_of_lt _ _ hp.andE₁) Common.one_le_two)
    (.andI (.eqRefl _) ?_)
  unfold ramifiedDegree
  ipra_lc natEq (eq_add_of_le (le_trans Common.one_le_two hp.andE₁))

def rootExponent (p I m : PTm n) := (p+one+I)*m
def factorialCost (p m : PTm n) := m+val p (fact m)
def whole (p D I m : PTm n) := quo (rootExponent p I m) D
def residue (p D I m : PTm n) := rem (rootExponent p I m) D
ipra_subst rootExponent
ipra_subst factorialCost [fact,val,Search.mu]
ipra_subst whole
ipra_subst residue

theorem digit_surplus (p D I C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] rootExponent p I m ≐ D*factorialCost p m+C*ds p m := by
  unfold rootExponent factorialCost
  ipra_lc 𝔞 m*natEq h.andE₂.andE₂ - 𝔞 (val p (fact m))*natEq h.andE₂.andE₁ -
    𝔞 C*natEq (legendre_sum hp m)

theorem covers (p D I C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] le (D*factorialCost p m) (rootExponent p I m) :=
  le_of_eq_add (digit_surplus _ _ _ _ _ hp h)

theorem scaled_divisibility (p D I C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] dvd (pw p (D*factorialCost p m)) (pw p (rootExponent p I m)) :=
  pw_dvd_pw hp.andE₁ (covers _ _ _ _ _ hp h)

theorem whole_covers (p D I C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] le (factorialCost p m) (whole p D I m) :=
  Division.le_quo_of_mul_le (Common.pos_of_one_le h.andE₁) (covers _ _ _ _ _ hp h)

theorem whole_divisibility (p D I C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] dvd (pw p (factorialCost p m)) (pw p (whole p D I m)) :=
  pw_dvd_pw hp.andE₁ (whole_covers _ _ _ _ _ hp h)

#print axioms inert_square_of_pos
#print axioms inert_degree
#print axioms ramified_degree
#print axioms inert_width
#print axioms ramified_width
#print axioms inert_three_degree
#print axioms inert_three_width
#print axioms inert_square
#print axioms inert
#print axioms ramified
#print axioms digit_surplus
#print axioms scaled_divisibility
#print axioms whole_divisibility

end LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales
