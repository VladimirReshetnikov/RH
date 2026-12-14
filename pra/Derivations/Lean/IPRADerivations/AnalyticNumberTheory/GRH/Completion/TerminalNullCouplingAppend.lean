import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrefix

/-! Expose the two factors of a term when one power is appended to the sparse product. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_append (p F S H J V W t L i : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] sameWidth V W L)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] term (blocks p F S H J V (succ i)) (lowTerm p J W t (succ i)) ≐
      pairTerm p F S H (blocks p F S H J V i) (power p F S H (entry V i) (pw p (entry J i)))
        (lowTerm p J W t i) (nextTerm p J W t i) := by
  have c := prefix_count p F S H J V W L i size (le_of_lt hi)
  have e := (count_power p F S H (entry V i) (pw p (entry J i)) (Γ := Γ)).eqTrans
    (congrAp2 powF (.eqRefl _) (same_width_at _ _ _ _ size hi))
  have a := block_index_split W t (repeatedCount p J i) (pw p (entry J i)) hW
  have split : Γ ⊢[PRAAx] lowTerm p J W t (succ i) ≐
      count (blocks p F S H J V i) * nextTerm p J W t i + lowTerm p J W t i := by
    refine Prf.eqTrans ?_ (congrAdd (congrMul c.eqSymm (.eqRefl _)) (.eqRefl _))
    unfold lowTerm nextTerm
    ipra_rw [repeated_count_succ] using [rem,pw]
    exact a.andE₁
  ipra_rw [split] using [subst_term]
  unfold blocks
  ipra_rw [block_expansion_succ] using [subst_term]
  exact product_term _ _ _ _ _ _ _ _
    (lt_congr (.eqRefl _) c.eqSymm a.andE₂.andE₁) (lt_congr (.eqRefl _) e.eqSymm a.andE₂.andE₂)

#print axioms prefix_append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
