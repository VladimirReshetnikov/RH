import IPRADerivations.Combinatorics.Multinomial.Basic
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-! A split of p^e into two positive integers has a carry into
position e. Kummer therefore makes the corresponding binomial
coefficient a multiple of p. The case e=0 is excluded by the carry
identity itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq binom_zero' binom_self')
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open MultiIndexFactorial (multiFact subst_multiFact multiFact_succ)
open Primes (prime)
open LeanProofs.IPRA.Combinatorics.KummerCarries
  (cy cyB cy_at cy_zero congr_cy quo_add_split kummer_carries)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (quo_small)
open Valuation (lt_pw pw_pos' val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem carry_one (p e a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (eq : Γ ⊢[PRAAx] a+b ≐ pw p e) :
    Γ ⊢[PRAAx] cy p a b e ≐ one := by
  have pos := pw_pos' (ValuationMul.p_pos hp.andE₁) e
  have la : Γ ⊢[PRAAx] lt a (pw p e) :=
    lt_congr (.eqRefl _) eq (by ipra_le sl hb)
  have lb : Γ ⊢[PRAAx] lt b (pw p e) :=
    lt_congr (.eqRefl _) eq (by ipra_le sl ha)
  have top := Division.quo_eq_mul pos (eq.eqTrans (Common.mul_one_right _).eqSymm)
  have s := quo_add_split pos a b
  have ea := quo_small pos la
  have eb := quo_small pos lb
  unfold cy
  ipra_lc natEq top - natEq s - natEq ea - natEq eb

theorem carry_valuation (p e a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (eq : Γ ⊢[PRAAx] a+b ≐ pw p e) :
    Γ ⊢[PRAAx] le one (val p (binom (a+b) a)) := by
  have top := carry_one _ _ _ _ hp ha hb eq
  have l := lt_congr (.eqRefl _) eq.eqSymm (lt_pw hp.andE₁ e)
  refine le_congr (.eqRefl _) (kummer_carries hp a b).eqSymm ?_
  ipra_cases (zero_or_succ e) as [z,h] with [top,l]
  · have c := (congr_cy (p := p) (a := a) (b := b) (j := e)
      (congrAp2 powF z (.eqRefl p))).eqTrans (cy_zero p a b)
    exact .botE _ (succ_ne_zero (a := zero) (top.eqSymm.eqTrans c))
  · have i := le_trans (le_congr (.eqRefl _) h.eqSymm (le_refl _)) (le_of_lt l)
    refine le_congr ?_ (.eqRefl _) (term_le_sum cyB (x := pairT p (pairT a b)) i)
    exact (cy_at (pred e) p a b).eqTrans ((congr_cy (congrAp2 powF h.eqSymm (.eqRefl p))).eqTrans top)

theorem binomial_prime_power (p e a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (eq : Γ ⊢[PRAAx] a+b ≐ pw p e) :
    Γ ⊢[PRAAx] dvd p (binom (a+b) a) :=
  dvd_congr_left (Common.pw_one p) (ValuationAdd.dvd_of_le_val hp.andE₁
    (carry_valuation _ _ _ _ hp ha hb eq))

#print axioms carry_one
#print axioms carry_valuation
#print axioms binomial_prime_power

end LeanProofs.IPRA.Combinatorics.Multinomial
