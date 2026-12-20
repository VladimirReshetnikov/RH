import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleCommon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleEstimate

/-! Preserve a coefficient after applying the actual Schur determinant powers. Only their exponents and ranks enter the proof. No additional unit or degree hypothesis is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelNumerals (Generated)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open Primes (prime)
open TerminalJetExponential (scales)
open RationalSupMetric (denominatorOf)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def schurSum (H b W : PTm 1) :=
  liftMul a.p a.degree a.S H (a.commonFactor H b) (a.total H W)

variable (g : Generated M x) (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)

include g hp ok hb hi fits hq

theorem schur_detect (u : PTm 1) :
    let H := rowOrder a.p u R i
    let Z := a.schurSum H b (a.weights H u R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
  intro H Z
  have pos := of_derivation (ipra_uses [hp]) (a.positive Prf.hyp0)
  obtain ⟨hl,live⟩ := a.detect hp ok R i hi fits hq g u
  refine twist_product_witness g a.p a.degree a.S H (a.squares H) (a.exponents b) a.Q
    (a.total H (a.weights H u R)) _ hp pos ?_ hl live
  intro s hs
  have ctx := ipra_uses [hp, hb, hs, (ok s hs).2.1]
  exact of_derivation ctx (a.twist_site H b s (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

theorem schur_estimate (D I C d w : PTm 1) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x) :
    let u := a.shift D I d w
    let H := rowOrder a.p u R i
    let Z := a.schurSum H b (a.weights H u R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∉ theory M x ∧
      (∀ cost : PTm 1, JetCombination (theory M x) a.p H d cost (denominatorOf (entry R i)) (entry Z l) →
        clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x) := by
  intro u H Z
  obtain ⟨l,hl,live⟩ := a.schur_detect g hp ok b hb R i hi fits hq u
  exact ⟨l,hl,live,fun cost => a.of_live_jet hp D I C d w hs perm lim _ cost _ hq live⟩

#print axioms schur_detect
#print axioms schur_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
