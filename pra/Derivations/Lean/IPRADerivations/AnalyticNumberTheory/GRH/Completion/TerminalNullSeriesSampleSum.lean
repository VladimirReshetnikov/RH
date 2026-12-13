import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSamplePowered
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleResult

/-! Record the equality for the specific sample table together with
its provenance. The shared keys are computable without choosing
witnesses from an existential poweredCoefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open TerminalJetExponential (coefficients)
open TerminalFillingKronecker (labelRange)
open GaussianRationalFubini (column_entry)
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

theorem sample_records_sum (g : Generated M x) (D I W N A E J B m R k r H P G Z C U : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (he : couplingInputs a.p N A E m ∈ theory M x)
    (hw : coefficients a.p W (succ N) ∈ theory M x)
    (hr : le (succ (H*N)) R ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.ratioCoordinates (theory M x) D I N A E J m k P G Z C U) :
    let V := pw a.p a.J
    let L := sampleRecords a.p V D I W N A J B m R k r H G Z C U
    let T := seriesCount a.p N J m R H
    (TerminalJetExponential.series a.p D I W (xiTable a.p N A J B m) N k r H ≐
      powerSum a.p V D L T) ∈ theory M x ∧ ∀ s : PTm 1, lt s T ∈ theory M x →
        a.replaySlots D I (theory M x) P (entry L s) := by
  intro V L T
  have each := a.sample_ratio_result g D I W N A E J B m R k r H P G Z C U
  refine ⟨?_,fun s hs => (each s hp hD ha he hw hk data hs).2⟩
  have h : seriesAgreement a.p V D I W N A J B m R k r H L ∈ theory M x := by
    unfold seriesAgreement
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_linearCell,subst_powerTerm,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro s hs
    exact (each s hp hD ha he hw hk data hs).1
  have ctx := prepend hr (prepend hk (prepend h (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx (series_power_sum a.p V D I W N A J B m R k r H L
    (item ctx 0) (item ctx 1) (item ctx 2))

theorem sample_program_shared (p V D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m R k r H G Z C : PTm 1) (U : PTm 2) (L : PTm 1) :
    sharedSamples (theory M x) (sampleProgram p V D I W N A J B m R k r H G Z C U)
      L (seriesCount p N J m R H) (sharedBasis p V D I N J m R k H G Z C) := by
  intro i s _hi hs
  rw [sample_program_at]
  have ctx := prepend hs (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx
    (sample_records_shared _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (item ctx 0))

#print axioms sample_records_sum
#print axioms sample_program_shared

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
