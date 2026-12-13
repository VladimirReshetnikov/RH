import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleData

/-! The actual sampled network series is a rectangular power sum with
provenance. After rational weighting, only the surviving column sums
are subject to the integral test. -/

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

theorem network_sample_sum (g : Generated M x) (D I P L : PTm 1) (W : PTm 2)
    (N : PTm 1) (X : PTm 2) (c F J : PTm 1) (B : PTm 2) (m k r H T C : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      a.networkSampleData (theory M x) D I P (inst2 W i (var 0)) N (inst2 X i (var 0))
        c F J (inst2 B i (var 0)) m k T C)
    (i : PTm 1) (hi : lt i L ∈ theory M x) :
    let R := succ (H*N+k)
    let V := inst2 (a.networkSampleProgram D I P W N X c F J B m k r H T C) i (var 0)
    let S := seriesCount a.p N J m R H
    (a.networkSeries D I (inst2 W i (var 0)) N (inst2 X i (var 0)) c F J
      (inst2 B i (var 0)) m k r H ≐ powerSum a.p (pw a.p a.J) D V S) ∈ theory M x ∧
      ∀ s : PTm 1, lt s S ∈ theory M x →
        a.replaySlots D I (theory M x) P (entry V s) := by
  intro R V S
  unfold V networkSampleProgram
  rw [sample_program_at,sample_gammas_at,sample_quotients_at]
  obtain ⟨ha,he,hw,coords⟩ := a.network_sample_data D I P _ N _ c F J _ m k T C hp perm hf (data i hi)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have bounds := close (maximal M x) nil (automatic_stride H N k)
  exact a.sample_records_sum g D I _ N _ _ J _ m R k r H P _ _ _ _ hp hD ha he hw bounds.1 bounds.2 coords

theorem network_samples_powered (g : Generated M x) (D I P L : PTm 1) (weights W : PTm 2)
    (N : PTm 1) (X : PTm 2) (c F J : PTm 1) (B : PTm 2) (m k r H T C : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      a.networkSampleData (theory M x) D I P (inst2 W i (var 0)) N (inst2 X i (var 0))
        c F J (inst2 B i (var 0)) m k T C)
    (check : sharedIntegral (theory M x) a.p weights
      (a.networkSampleProgram D I P W N X c F J B m k r H T C)
      L (seriesCount a.p N J m (succ (H*N+k)) H)) :
    a.poweredCoefficient D I (theory M x) P
      (RationalFiniteSum.sum (blendBody weights (a.networkSamples D I W N X c F J B m k r H)) L (var 0)) := by
  let A := a.sampleGammas N X c F m
  let G := a.gradeGrid D I F T m N
  let Z := a.pairingGrid P F T m N
  let U := a.sampleQuotients N X c F m Z C
  refine a.sample_series_powered g D I P L weights W N A (chosenExponents a.edges F m) J B m k r H
    G Z C U hp hD ?_ check
  intro i hi
  unfold A U
  rw [sample_gammas_at,sample_quotients_at]
  exact a.network_sample_data D I P _ N _ c F J _ m k T C hp perm hf (data i hi)

#print axioms network_sample_sum
#print axioms network_samples_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
