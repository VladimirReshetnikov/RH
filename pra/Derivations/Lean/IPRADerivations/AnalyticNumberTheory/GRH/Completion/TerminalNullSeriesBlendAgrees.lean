import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendReduce
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendWidth

/-! Only the original slots, up to their own lengths, must agree
with the template. Shorter samples are handled automatically. -/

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

theorem sample_agreement (g : Generated M x) (W V T : PTm 2) (p R D r H t B : PTm 1)
    (aligned : ∀ i j : PTm 1, lt i r ∈ theory M x → lt j (inst2 T i t) ∈ theory M x →
      (blendFactor p R D (entry (inst2 V i t) j) ≐ blendFactor p R D (entry B j)) ∈ theory M x) :
    matrixAgrees (sampleMatrix W V T) p R D r H t B ∈ theory M x := by
  unfold matrixAgrees
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_columnAgrees,subst_entry,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro j _hj
  change columnAgrees (sampleMatrix W V T) p R D r t j (entry B j) ∈ theory M x
  unfold columnAgrees
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_agreesWith,subst_inst3,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro i hi
  rw [sample_matrix_at]
  have h : (lt j (inst2 T i t) ⟶
      blendFactor p R D (entry (inst2 V i t) j) ≐ blendFactor p R D (entry B j)) ∈ theory M x :=
    aligned i j hi
  have ctx := prepend h (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (sample_agrees p R D (inst2 W i t) (inst2 V i t) (inst2 T i t) j (entry B j) (item ctx 0))

#print axioms sample_agreement

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
