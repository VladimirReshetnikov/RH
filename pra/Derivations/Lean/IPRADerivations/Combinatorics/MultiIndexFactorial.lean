import IPRADerivations.Combinatorics.LegendreBounds
import IPRADerivations.Probability.SortingBound
import IPRADerivations.Foundations.KroneckerSubstitution
import IPRADerivations.Core.InductTactics

/-! # Product of the coordinate factorials of a coded multi-index

The valuation is at least the total degree divided by p−1, up to L
per coordinate. The induction also proves positivity. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.MultiIndexFactorial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.SortingBound (fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open ValuationMul (val_mul val_congr)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorialBody : PTm 2 := fact (entry (var 1) (var 0))

def multiFact (A N : PTm n) := ap2 (prodF factorialBody) N A
ipra_subst multiFact

def factorialLaw (p L A N : PTm n) :=
  le one (multiFact A N) ⋏
    le (totalDegree A N) (monus p one*(val p (multiFact A N)+N*L))
ipra_subst factorialLaw [totalDegree,val,Search.mu]

theorem multiFact_succ (A i : PTm n) :
    Γ ⊢[PRAAx] multiFact A (succ i) ≐ multiFact A i*fact (entry A i) := by
  have e : inst2 factorialBody i A = fact (entry A i) := by
    simp only [factorialBody,fact,inst2,subst_ap2,subst_entry,PTm.subst_zero,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← e]
  exact prod_succ factorialBody i A

private theorem step (p L A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt (entry A i) (pw p L))
    (ih : Γ ⊢[PRAAx] factorialLaw p L A i) :
    Γ ⊢[PRAAx] factorialLaw p L A (succ i) := by
  have pos : Γ ⊢[PRAAx] le one (fact (entry A i)) := fact_pos _
  have e := multiFact_succ (Γ := Γ) A i
  have eq := (val_congr p e).eqTrans
    (val_mul hp (Common.pos_of_one_le ih.andE₁) (Common.pos_of_one_le pos))
  have deg : Γ ⊢[PRAAx] totalDegree A (succ i) ≐ totalDegree A i+entry A i := by
    simpa only [totalDegree,degree_body_at] using sum_succ' (Γ := Γ) degreeBody i A
  refine .andI (le_congr (.eqRefl _) e.eqSymm (Common.one_le_mul _ _ ih.andE₁ pos)) ?_
  ipra_le sl ih.andE₂ + sl (LegendreBounds.factorial_lower p L (entry A i) hp small)
    with natEq deg - 𝔞 (monus p one)*natEq eq

theorem multiIndex_lower (p L A N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt (totalDegree A N) (pw p L)) :
    Γ ⊢[PRAAx] factorialLaw p L A N := by
  ipra_induct_upto N (by unfold factorialLaw; trivial) using [subst_factorialLaw]
  · exact .andI (le_congr (.eqRefl _) (prod_zero factorialBody A).eqSymm (le_refl _))
      (le_congr (sum_zero degreeBody A).eqSymm (.eqRefl _) (zero_le _))
  · ipra_step [ih,hi] with [hp,small] using [subst_factorialLaw,Fermat.subst_prime,totalDegree]
    have bound := term_le_sum degreeBody (x := Syn.shift A) hi
    rw [degree_body_at] at bound
    exact step _ _ _ _ hp (lt_of_le_of_lt bound small) ih

#print axioms multiFact_succ
#print axioms multiIndex_lower

end LeanProofs.IPRA.Combinatorics.MultiIndexFactorial
