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
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open Primes (prime)
open GaussianRationalHorner (qzero)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem detected_word (g : Generated M x) (ok : a.valid (theory M x)) (X Z : PTm 1)
    (live : neg (product X a.records Z a.Q ≐ qzero) ∈ theory M x) :
    contributes X a.records Z a.Q (witness X a.records Z a.Q) ∈ theory M x :=
  of_derivation (ipra_uses [valid_in_model a g ok, live])
    (witness_spec _ _ _ _ Prf.hyp0 Prf.hyp1)

theorem detected_straightening (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (ok : a.valid (theory M x)) (X Z H : PTm 1)
    (live : neg (product X a.records Z a.Q ≐ qzero) ∈ theory M x) :
    let w := witness X a.records Z a.Q
    (a.retainedProduct H w ≐ a.straightProduct H w) ∈ theory M x :=
  a.whole_word hp ok H _ (of_derivation (ipra_uses [detected_word a g ok X Z live])
    Prf.hyp0.andE₂.andE₁)

#print axioms detected_word
#print axioms detected_straightening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
