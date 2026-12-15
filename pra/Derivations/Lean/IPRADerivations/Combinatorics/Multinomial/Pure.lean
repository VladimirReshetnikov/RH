import IPRADerivations.Combinatorics.Multinomial.Split

/-! Characterization of the exceptional pure power. Its exponents
vanish on every other coordinate. No dimension bound is assumed. -/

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
open private degreeBody from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_mono (A i N : PTm n) (h : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] le (totalDegree A i) (totalDegree A N) := by
  have eq := (congrAp2 (sumF degreeBody) (eq_add_of_le h) (.eqRefl A)).eqTrans (sum_split _ _ _ _)
  exact le_congr (.eqRefl _) eq.eqSymm (le_add_right _ _)

private theorem ordered_bound (A N i j : PTm n)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (entry A i + entry A j) (totalDegree A N) :=
  le_trans (add_le_add₂ (coordinate_bound _ _ _ hij) (le_refl _))
    (le_congr (degree_succ A j) (.eqRefl _) (degree_mono _ _ _ hj))

theorem distinct_bound (A N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (ne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] le (entry A i + entry A j) (totalDegree A N) := by
  ipra_cases (lt_or_le i j) as [lt,ge] with [hi,hj,ne]
  · exact ordered_bound _ _ _ _ lt hj
  · ipra_cases (lt_or_eq_of_le ge) as [lt,eq] with [hi,ne]
    · exact le_congr (add_comm _ _) (.eqRefl _) (ordered_bound _ _ _ _ lt hi)
    · exact .botE _ (ne.impE eq)

theorem other_zero (A N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (eq : Γ ⊢[PRAAx] entry A i ≐ totalDegree A N)
    (hj : Γ ⊢[PRAAx] lt j N) (ne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] entry A j ≐ zero := by
  have b := distinct_bound A _ _ _ hi hj ne
  exact le_antisymm (by ipra_le sl b with natEq eq) (zero_le _)

def pureAt (A N t i : PTm n) :=
  lt i N ⋏ entry A i ≐ t ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    neg (var 0 ≐ Syn.shift i) ⟶ entry (Syn.shift A) (var 0) ≐ zero)
ipra_subst pureAt [Syn.subst_shift,Syn.shift_subst]

theorem pure_of_full (A N t i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (eq : Γ ⊢[PRAAx] entry A i ≐ t) (degree : Γ ⊢[PRAAx] totalDegree A N ≐ t) :
    Γ ⊢[PRAAx] pureAt A N t i := by
  have full := eq.eqTrans degree.eqSymm
  refine .andI hi (.andI eq ?_)
  ipra_enter [hj,ne] with [hi,full] using [subst_entry,totalDegree]
  exact other_zero _ _ _ _ hi full hj ne

theorem pure_other (A N t i j : PTm n) (h : Γ ⊢[PRAAx] pureAt A N t i)
    (hj : Γ ⊢[PRAAx] lt j N) (ne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] entry A j ≐ zero := by
  have all := h.andE₂.andE₂
  ipra_elim all at j with [hj,ne] using [subst_entry]

theorem multinomial_dichotomy (p e A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e) :
    Γ ⊢[PRAAx] dvd p (multinomial A N) ⋎
      (pureAt A N (pw p e) (lastPositive A N) ⋏ multinomial A N ≐ one) := by
  ipra_cases ((prime_power_split p e A N hp).impE degree) as [div,h] with [degree]
  · exact .orI₁ div
  · exact .orI₂ (.andI (pure_of_full _ _ _ _ h.andE₁ h.andE₂.andE₁ degree) h.andE₂.andE₂)

theorem mixed_divisible (p e A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (mixed : Γ ⊢[PRAAx] neg (pureAt A N (pw p e) (lastPositive A N))) :
    Γ ⊢[PRAAx] dvd p (multinomial A N) := by
  ipra_cases (multinomial_dichotomy _ _ _ _ hp degree) as [div,h] with [mixed]
  · exact div
  · exact .botE _ (mixed.impE h.andE₁)

#print axioms distinct_bound
#print axioms other_zero
#print axioms pure_of_full
#print axioms pure_other
#print axioms multinomial_dichotomy
#print axioms mixed_divisible

end LeanProofs.IPRA.Combinatorics.Multinomial
