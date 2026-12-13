import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteClosed

/-! A nonzero network product selects a concrete retained word for straightening by bounded search. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingProductAction (fillingValid subst_fillingValid)
open GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem detected_word (g : Generated M x) (ok : a.valid (theory M x)) (X Z : PTm 1)
    (live : neg (product X a.records Z a.Q ≐ qzero) ∈ theory M x) :
    contributes X a.records Z a.Q (witness X a.records Z a.Q) ∈ theory M x := by
  have ctx := prepend live (prepend (valid_in_model a g ok) (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (witness_spec _ _ _ _ (item ctx 1) (item ctx 0))

theorem detected_straightening (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (ok : a.valid (theory M x)) (X Z H : PTm 1)
    (live : neg (product X a.records Z a.Q ≐ qzero) ∈ theory M x) :
    let w := witness X a.records Z a.Q
    (a.retainedProduct H w ≐ a.straightProduct H w) ∈ theory M x := by
  have ctx := prepend (detected_word a g ok X Z live) (by simp [Uses] : Uses (theory M x) [])
  exact a.whole_word g hp ok H _ (close (maximal M x) ctx (item ctx 0).andE₂.andE₁)

#print axioms detected_word
#print axioms detected_straightening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
