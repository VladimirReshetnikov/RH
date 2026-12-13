import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesReplay

/-! Realize the actual finite exponential as a powered coefficient.
Only selected coordinates in nonzero summands require replay.
The proof constructs the entire power table and verifies its sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (coefficients scales)
open RationalDeterminantPrimeIntegral (integral)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem series_powered (g : Generated M x) (D I W N A J B m R k r H P Y : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (hw : coefficients a.p W (succ N) ∈ theory M x)
    (hr : le (succ (H*N)) R ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.seriesCoordinates (theory M x) D I W N A J B m R k r H P Y) :
    a.poweredCoefficient D I (theory M x) P
      (TerminalJetExponential.series a.p D I W (xiTable a.p N A J B m) N k r H) := by
  let V := pw a.p a.J
  let L := seriesRecords a.p V D I W N A J B m R k r H Y
  refine ⟨L,seriesCount a.p N J m R H,a.series_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hD ha hw hk data,?_⟩
  have h : seriesAgreement a.p V D I W N A J B m R k r H L ∈ theory M x := by
    unfold seriesAgreement
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_linearCell,subst_powerTerm,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro s hs
    exact (a.series_result D I W N A J B m R k r H P Y s hp hD ha hw hk data hs).2
  have use := prepend hr (prepend hk (prepend h (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) use (series_power_sum a.p V D I W N A J B m R k r H L
    (item use 0) (item use 1) (item use 2))

#print axioms series_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
