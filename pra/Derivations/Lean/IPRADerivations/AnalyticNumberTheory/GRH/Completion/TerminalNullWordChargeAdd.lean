import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetUsage

/-! A word records a total degree and its weighted charge. Adding words
preserves both values whenever the total degree rules out radix carries. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open MinorSubst (degreeWord subst_degreeWord degree_word_digit degree_word_of_counts)
open TerminalFillingKronecker (totalDegree substitutedExponent zero_counts_total_degree
  zero_counts_exponent merge_counts_total_degree merge_counts_exponent)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

def pricedWord (d N C j k g : PTm n) :=
  degreeWord d N j k ⋏ TerminalJetChain.charge C (degreeCounts (succ d) j N) N ≐ g
ipra_subst pricedWord [subst_degreeWord,TerminalJetChain.subst_charge,subst_degreeCounts]

theorem priced_of_counts (d N C X j k g : PTm n)
    (address : Γ ⊢[PRAAx] substitutedExponent X (succ d) N ≐ j)
    (degree : Γ ⊢[PRAAx] totalDegree X N ≐ k)
    (cost : Γ ⊢[PRAAx] TerminalJetChain.charge C X N ≐ g)
    (room : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] pricedWord d N C j k g := by
  refine .andI (degree_word_of_counts X d N j k address degree room) (Prf.eqTrans ?_ cost)
  have small := le_congr degree.eqSymm (.eqRefl _) room
  ipra_rw [address.eqSymm] using [TerminalJetChain.subst_charge,subst_degreeCounts]
  apply sum_congr_bounded
  ipra_enter [hi] with [small] using [subst_pairT,subst_degreeCounts,substitutedExponent,totalDegree]
  exact (TerminalJetChain.charge_at _ _ _).eqTrans ((congrMul (.eqRefl _) (degree_word_digit _ _ _ _ small hi)).eqTrans
    (TerminalJetChain.charge_at _ _ _).eqSymm)

theorem priced_zero (d N C : PTm n) :
    Γ ⊢[PRAAx] pricedWord d N C zero zero zero :=
  priced_of_counts _ _ _ _ _ _ _ (zero_counts_exponent _ _) (zero_counts_total_degree _)
    (GradeBudget.charge_empty _ _) (zero_le _)

theorem priced_add (d N C j k g t r w : PTm n)
    (hj : Γ ⊢[PRAAx] pricedWord d N C j k g) (ht : Γ ⊢[PRAAx] pricedWord d N C t r w)
    (room : Γ ⊢[PRAAx] le (k+r) d) :
    Γ ⊢[PRAAx] pricedWord d N C (j+t) (k+r) (g+w) :=
  priced_of_counts _ _ _ _ _ _ _
    ((merge_counts_exponent _ _ _ _).eqTrans (congrAdd hj.andE₁.andE₁ ht.andE₁.andE₁))
    ((merge_counts_total_degree _ _ _).eqTrans (congrAdd hj.andE₁.andE₂ ht.andE₁.andE₂))
    ((GradeBudget.charge_merge _ _ _ _).eqTrans (congrAdd hj.andE₂ ht.andE₂)) room

#print axioms priced_of_counts
#print axioms priced_zero
#print axioms priced_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
