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
open TerminalModelGuard (theory maximal)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPrimeRecurrence (choices residual polynomial)
open TerminalModelPrimes (relationAt)
open TerminalIndexSplit (chargedAction)
open TerminalLatticeSample (fixed)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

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
  constructor
  · intro f p need
    rcases f p need with ⟨D,q,paid⟩ | rel
    · have use := prepend paid <| prepend need.1.2.1 (by simp [Uses] : Uses (theory M x) [])
      exact Or.inl (close (maximal M x) use (of_probe s τ h r a p D q (item use 1) (item use 0)))
    · exact Or.inr rel
  · intro f p need
    rcases f p need with ok | rel
    · have use := prepend ok <| prepend need.1.2.1 (by simp [Uses] : Uses (theory M x) [])
      exact Or.inl ⟨polynomial r a,a.degree,close (maximal M x) use
        ((on_square s τ h r a p (item use 1)).iffMpr (item use 0))⟩
    · exact Or.inr rel

#print axioms choices_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
