import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceResidual

/-! Choose a separate monic multiple at each residual prime in a pointed model. Retain the alternative local relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPrimeRecurrence (choices residual polynomial)
open TerminalModelPrimes (relationAt)
open TerminalIndexSplit (chargedAction)
open TerminalLatticeSample (fixed)
open TerminalTraceGram (Data)

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (P τ h k r : PTm 1) (d : Data 1) (L : PTm 1)

def byMultiples (Ω : Set (Fm PTm 1)) :=
  let a := fixed d L r
  ∀ p : PTm 1, residual s P τ h k r d L Ω p →
    (∃ D q : PTm 1, probe s τ h r a p D q ∈ Ω) ∨
    relationAt Ω p (chargedAction s τ h r a p (var 0)) d.degree

theorem choices_iff :
    byMultiples s P τ h k r d L (theory M x) ↔ choices s P τ h k r d L (theory M x) := by
  let a := fixed d L r
  refine forall_congr' fun p => imp_congr_right fun need => or_congr_left ?_
  constructor
  · rintro ⟨D, q, paid⟩
    exact of_derivation (ipra_uses [need.1.2.1, paid])
      (of_probe s τ h r a p D q Prf.hyp0 Prf.hyp1)
  · intro ok
    exact ⟨polynomial r a, a.degree, of_derivation (ipra_uses [need.1.2.1, ok])
      ((on_square s τ h r a p Prf.hyp0).iffMpr Prf.hyp1)⟩

#print axioms choices_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
