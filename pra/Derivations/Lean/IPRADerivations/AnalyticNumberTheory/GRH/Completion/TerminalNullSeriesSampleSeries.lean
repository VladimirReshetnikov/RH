import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesNetwork

/-! Weighted sums of the actual finite exponential series use one
shared fraction per cell. Only the combined rational coefficient
needs to be integral at the prime. -/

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

def sampleData (Ω : Set (Fm PTm 1)) (D I W N A E J B m k P G Z C U : PTm 1) : Prop :=
  xiIntegralInputs a.p N A B m ∈ Ω ∧ couplingInputs a.p N A E m ∈ Ω ∧
    coefficients a.p W (succ N) ∈ Ω ∧ a.ratioCoordinates Ω D I N A E J m k P G Z C U

theorem sample_series_powered (g : Generated M x) (D I P L : PTm 1) (weights W : PTm 2)
    (N : PTm 1) (A : PTm 2) (E J : PTm 1) (B : PTm 2) (m k r H G Z C : PTm 1) (U : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      a.sampleData (theory M x) D I (inst2 W i (var 0)) N (inst2 A i (var 0)) E J
        (inst2 B i (var 0)) m k P G Z C (inst2 U i (var 0)))
    (check : sharedIntegral (theory M x) a.p weights
      (sampleProgram a.p (pw a.p a.J) D I W N A J B m (succ (H*N+k)) k r H G Z C U)
      L (seriesCount a.p N J m (succ (H*N+k)) H)) :
    a.poweredCoefficient D I (theory M x) P
      (RationalFiniteSum.sum (blendBody weights (sampleSeries a.p D I W N A J B m k r H)) L (var 0)) := by
  let R := succ (H*N+k)
  let V := pw a.p a.J
  let Y := sampleProgram a.p V D I W N A J B m R k r H G Z C U
  refine a.shared_powered g D I P weights _ Y L (seriesCount a.p N J m R H)
    (sharedBasis a.p V D I N J m R k H G Z C) hp ?_ (sample_program_shared a.p V D I W N A J B m R k r H G Z C U L) check
  intro i hi
  unfold Y
  rw [sample_series_at,sample_program_at]
  have nil : Uses (theory M x) [] := by simp [Uses]
  have bounds := close (maximal M x) nil (automatic_stride H N k)
  obtain ⟨ha,he,hw,coords⟩ := data i hi
  have row := a.sample_records_sum g D I _ N _ E J _ m R k r H P G Z C (inst2 U i (var 0))
    hp hD ha he hw bounds.1 bounds.2 coords
  exact row

#print axioms sample_series_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
