import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAgrees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendReady

/-! Combine samples with rational multipliers by matching each
slot to a common template fraction. Only nonzero column sums must
be integral and have a replayable template record. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation Generated)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- Replace a rectangular expansion by its verified template. This step only
uses agreement of the fractions and readiness of the surviving records. -/
theorem template_powered (D I P : PTm 1) (f : PTm 3) (r H B t z : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (total : (z ≐ powerSum a.p (pw a.p a.J) D (recordRectangle f r H t) (r*H)) ∈ theory M x)
    (agree : matrixAgrees f a.p (pw a.p a.J) D r H t B ∈ theory M x)
    (live : a.templateReady D I P (theory M x) f B r H t) :
    a.poweredCoefficient D I (theory M x) P z := by
  refine ⟨templateTable f B r H t,H,a.template_rows _ _ _ _ _ _ _ _ hp live,?_⟩
  exact of_derivation (ipra_uses [total, agree])
    (Prf.hyp0.eqTrans (template_sum f a.p (pw a.p a.J) D r H t B Prf.hyp1))

theorem aligned_powered (g : Generated M x) (D I P : PTm 1) (W Y V T : PTm 2) (r H B : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      le (inst2 T i (var 0)) H ∈ theory M x ∧
      (inst2 Y i (var 0) ≐ powerSum a.p (pw a.p a.J) D (inst2 V i (var 0)) (inst2 T i (var 0))) ∈ theory M x)
    (aligned : ∀ i j : PTm 1, lt i r ∈ theory M x → lt j (inst2 T i (var 0)) ∈ theory M x →
      (blendFactor a.p (pw a.p a.J) D (entry (inst2 V i (var 0)) j) ≐
        blendFactor a.p (pw a.p a.J) D (entry B j)) ∈ theory M x)
    (live : a.templateReady D I P (theory M x) (sampleMatrix W V T) B r H (var 0)) :
    a.poweredCoefficient D I (theory M x) P (RationalFiniteSum.sum (blendBody W Y) r (var 0)) := by
  exact a.template_powered D I P (sampleMatrix W V T) r H B (var 0) _ hp
    (flat_sum g W Y V T a.p (pw a.p a.J) D r H (var 0) data)
    (sample_agreement g W V T a.p (pw a.p a.J) D r H (var 0) B aligned) live

#print axioms template_powered
#print axioms aligned_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
