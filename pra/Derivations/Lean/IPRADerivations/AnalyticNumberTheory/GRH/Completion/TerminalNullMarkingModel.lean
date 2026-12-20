import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingSite
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! On a valid network each retained row agrees with its basis expansion.
Bounded coefficient checks suffice at any point of the model. -/

set_option autoImplicit false
set_option maxHeartbeats 2430000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open GaussianPolynomialDeterminantTerms (subst_cell)

variable {M : PRAModel} {x : M.V}

theorem row_in_model (a : Family 1) (q i : PTm 1)
    (hq : le one q ∈ theory M x) (valid : a.valid ∈ theory M x)
    (hi : lt i a.retained ∈ theory M x) :
    retainedRow a q i ∈ theory M x := by
  unfold retainedRow combinedRow
  apply bounded
  · exact True.intro
  simp only [Fm.subst_eq, subst_ap2, rem, subst_integerLift, subst_cell, subst_comboCoefficient,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  intro j hj
  exact of_derivation (ipra_uses [hq, valid, hi, hj])
    (retained_combination a q i j Prf.hyp0 Prf.hyp1 Prf.hyp2 Prf.hyp3)

theorem retained_at_site (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x)) (H s i : PTm 1)
    (hs : lt s a.Q ∈ theory M x) (hi : lt i (a.family s).retained ∈ theory M x) :
    (a.retainedAt H s i ≐ a.expansionAt H s i) ∈ theory M x := by
  obtain ⟨valid,hm,hn⟩ := ok s hs
  have hq := of_derivation (ipra_uses [hp])
    (pw_one_le (le_trans Common.one_le_two Prf.hyp0.andE₁) (succ H))
  have row := row_in_model _ _ i hq valid hi
  have use := ipra_uses [hp, hs, valid, hm, hn, hi, row]
  exact of_derivation use (a.site_change H s i (item use 0) (item use 1)
    (item use 2) (item use 3) (item use 4) (item use 5) (item use 6))

#print axioms row_in_model
#print axioms retained_at_site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
