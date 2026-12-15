import IPRADerivations.Combinatorics.Multinomial.Pure

/-! The exact valuation budget, with a strict gain for two distinct
positive exponents or for one exponent strictly inside (0,p^e). -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry_congr)
open LeanProofs.IPRA.Probability.SortingBound (fact_pos)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multinomial_positive (A N : PTm n) : Γ ⊢[PRAAx] le one (multinomial A N) := by
  ipra_cases (zero_or_succ (multinomial A N)) as [z,pos]
  · have f := (multinomial_exact (Γ := _) A N).andE₂.eqTrans
      ((congrMul (.eqRefl _) z).eqTrans (mul_zero _))
    exact lt_irrefl zero _ (le_congr (.eqRefl _) f (fact_pos _))
  · exact Common.one_le_of_pos pos

theorem multinomial_valuation (p A N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (fact (totalDegree A N)) ≐ val p (multiFact A N) + val p (multinomial A N) := by
  have f := multinomial_exact (Γ := Γ) A N
  exact (ValuationMul.val_congr p f.andE₂).eqTrans
    (ValuationMul.val_mul hp (Common.pos_of_one_le f.andE₁)
      (Common.pos_of_one_le (multinomial_positive _ _)))

theorem mixed_strict (p e A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (mixed : Γ ⊢[PRAAx] neg (pureAt A N (pw p e) (lastPositive A N))) :
    Γ ⊢[PRAAx] lt (val p (multiFact A N)) (val p (fact (pw p e))) := by
  have d := mixed_divisible _ _ _ _ hp degree mixed
  have v := ValuationAdd.le_val_of_dvd hp.andE₁ (Common.pos_of_one_le (multinomial_positive _ _))
    (dvd_congr_left (Common.pw_one _).eqSymm d)
  have eq := (ValuationMul.val_congr p (congrAp2 factF degree.eqSymm (.eqRefl zero))).eqTrans
    (multinomial_valuation _ _ _ hp)
  exact lt_congr (.eqRefl _) eq.eqSymm (by ipra_le sl v)

theorem interior_mixed (A N t i k : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (entry A i)) (less : Γ ⊢[PRAAx] lt (entry A i) t) :
    Γ ⊢[PRAAx] neg (pureAt A N t k) := by
  ipra_cases (eq_or_ne i k) as [eq,ne] with [hi,pos,less]
  · refine .impI ?_
    have ef := entry_congr (.eqRefl A) eq
    exact lt_irrefl t _ (lt_congr (ef.wk.eqTrans Prf.hyp0.andE₂.andE₁) (.eqRefl _) less.wk)
  · exact .impI (lt_irrefl zero _ (le_congr (.eqRefl _) (pure_other _ _ _ _ _ Prf.hyp0 hi.wk ne.wk) pos.wk))

theorem interior_divisible (p e A N i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (hi : Γ ⊢[PRAAx] lt i N) (pos : Γ ⊢[PRAAx] le one (entry A i))
    (less : Γ ⊢[PRAAx] lt (entry A i) (pw p e)) :
    Γ ⊢[PRAAx] dvd p (multinomial A N) :=
  mixed_divisible _ _ _ _ hp degree (interior_mixed _ _ _ _ _ hi pos less)

theorem two_positive_divisible (p e A N i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) (ne : Γ ⊢[PRAAx] neg (j ≐ i))
    (pi : Γ ⊢[PRAAx] le one (entry A i)) (pj : Γ ⊢[PRAAx] le one (entry A j)) :
    Γ ⊢[PRAAx] dvd p (multinomial A N) := by
  have b := distinct_bound A _ _ _ hi hj ne
  exact interior_divisible _ _ _ _ _ hp degree hi pi
    (lt_congr (.eqRefl _) degree (by ipra_le sl b + sl pj))

#print axioms multinomial_positive
#print axioms multinomial_valuation
#print axioms mixed_strict
#print axioms interior_divisible
#print axioms two_positive_divisible

end LeanProofs.IPRA.Combinatorics.Multinomial
