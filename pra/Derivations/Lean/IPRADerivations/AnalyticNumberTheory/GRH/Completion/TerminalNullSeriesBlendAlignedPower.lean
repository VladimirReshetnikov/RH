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
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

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
  let f := sampleMatrix W V T
  let R := pw a.p a.J
  refine ⟨templateTable f B r H (var 0),H,a.template_rows _ _ _ _ _ _ _ _ hp live,?_⟩
  have matchAll := sample_agreement g W V T a.p R D r H (var 0) B aligned
  have total := flat_sum g W Y V T a.p R D r H (var 0) data
  have ctx := prepend total (prepend matchAll (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx ((item ctx 0).eqTrans
    (template_sum f a.p R D r H (var 0) B (item ctx 1)))

#print axioms aligned_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
