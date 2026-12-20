import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendReduce
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendWidth

/-! Realize the selected factors only at nonzero template slots.
The integral test also applies only to the combined scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem template_member (D I P u b c : PTm 1)
    (hp : prime a.p ∈ theory M x) (read : (u ≐ templatePack b c) ∈ theory M x)
    (live : neg (c ≐ scalarZero) ∈ theory M x →
      integral a.p c ∈ theory M x ∧ a.replaySlots D I (theory M x) P b) :
    integral a.p (powerScalar u) ∈ theory M x ∧ a.replaySlots D I (theory M x) P u := by
  have selected : selectedRecord (theory M x) u b c (neg (c ≐ scalarZero)) := by
    have split : (c ≐ scalarZero) ∈ theory M x ∨ neg (c ≐ scalarZero) ∈ theory M x :=
      of_derivation .nil (eq_or_ne c scalarZero)
    rcases split with zero | nz
    · exact .inl (of_derivation (ipra_uses [read, zero])
        (Prf.hyp0.eqTrans (template_zero b c Prf.hyp1)))
    · exact .inr ⟨nz, of_derivation (ipra_uses [read, nz])
        (Prf.hyp0.eqTrans (template_live b c Prf.hyp1))⟩
  exact ⟨integral_of_selection hp selected (fun nz => (live nz).1),
    a.replay_selection D I P selected (fun nz => (live nz).2)⟩

def templateReady (D I P : PTm 1) (Ω : Set (Fm PTm 1)) (f : PTm 3) (B r H t : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j H ∈ Ω → neg (columnScalar f r t j ≐ scalarZero) ∈ Ω →
    integral a.p (columnScalar f r t j) ∈ Ω ∧ a.replaySlots D I Ω P (entry B j)

theorem template_rows (D I P : PTm 1) (f : PTm 3) (B r H t : PTm 1)
    (hp : prime a.p ∈ theory M x) (live : a.templateReady D I P (theory M x) f B r H t) :
    a.powerRows D I (theory M x) P (templateTable f B r H t) H := by
  intro j hj
  exact a.template_member D I P _ _ _ hp
    (of_derivation (ipra_uses [hj]) (template_at f B r H t j Prf.hyp0)) (live j hj)

#print axioms template_member
#print axioms template_rows

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
