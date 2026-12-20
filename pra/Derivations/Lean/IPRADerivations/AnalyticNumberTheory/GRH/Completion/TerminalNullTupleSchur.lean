import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleCommon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleEstimate

/-! Preserve a coefficient after applying the actual Schur determinant powers. Only their exponents and ranks enter the proof. No additional unit or degree hypothesis is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open TerminalJetExponential (scales)
open RationalSupMetric (denominatorOf)
open RationalPrimeValuation (nonzero)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def schurSum (H b W : PTm 1) :=
  liftMul a.p a.degree a.S H (a.commonFactor H b) (a.total H W)

/-- The common factor preserves a live coordinate, possibly at a different index.
Only the rank bounds of the families are used for this step. -/
theorem common_factor_witness (H b Y i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (hm : ∀ s : PTm 1, lt s a.Q ∈ theory M x → le (a.family s).rank a.m ∈ theory M x)
    (hi : lt i a.degree ∈ theory M x)
    (live : (rem (entry Y i) (pw a.p (succ H)) ≐ zero) ∉ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry (liftMul a.p a.degree a.S H (a.commonFactor H b) Y) l)
        (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
  have pos := of_derivation (ipra_uses [hp]) (a.positive Prf.hyp0)
  refine twist_product_witness a.p a.degree a.S H (a.squares H) (a.exponents b) a.Q
    Y i hp pos ?_ hi live
  intro s hs
  exact of_derivation (ipra_uses [hp, hb, hs, hm s hs])
    (a.twist_site H b s Prf.hyp0 Prf.hyp1 Prf.hyp2 Prf.hyp3)

variable (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)

include hp ok hb hi fits hq

theorem schur_detect (u : PTm 1) :
    let H := rowOrder a.p u R i
    let Z := a.schurSum H b (a.weights H u R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
  intro H Z
  obtain ⟨hl,live⟩ := a.detect hp ok R i hi fits hq u
  exact a.common_factor_witness H b (a.total H (a.weights H u R)) _ hp hb
    (fun s hs => (ok s hs).2.1) hl live

theorem schur_estimate (D I C d w : PTm 1) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x) :
    let u := a.shift D I d w
    let H := rowOrder a.p u R i
    let Z := a.schurSum H b (a.weights H u R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∉ theory M x ∧
      (∀ cost : PTm 1, JetCombination (theory M x) a.p H d cost (denominatorOf (entry R i)) (entry Z l) →
        clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x) := by
  intro u H Z
  obtain ⟨l,hl,live⟩ := a.schur_detect hp ok b hb R i hi fits hq u
  exact ⟨l,hl,live,fun cost => a.of_live_jet hp D I C d w hs perm lim _ cost _ hq live⟩

#print axioms common_factor_witness
#print axioms schur_detect
#print axioms schur_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
