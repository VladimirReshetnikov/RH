import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSites

/-! The original coefficient tables suffice. The generated model
supplies the universally quantified conjunction from the pointwise
facts. Both replay tables are constructed, including their lengths. -/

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

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem input_series_coordinates (g : Generated M x) (D I W N A E J B m R k r H P G Z C U : PTm 1)
    (hp : prime a.p ∈ theory M x) (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (he : couplingInputs a.p N A E m ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.inputCoordinates (theory M x) D I N A E J m k P G Z C U) :
    a.seriesCoordinates (theory M x) D I W N A J B m R k r H P
      (spotTables a.p N J m R k H G Z C U) := by
  intro s hs nz
  have every := a.actual_slot (M := M) (x := x) D I W N A E J B m R k r H P G Z C U s
  refine ⟨?_,fun j hj => (every j hp ha he hk data hs nz hj).2⟩
  unfold linearFactors cellFactors seriesFactors
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_seriesFactor,subst_entry,subst_inst3,
    subst_digit,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro j hj
  exact (every j hp ha he hk data hs nz hj).1

theorem input_series_powered (g : Generated M x) (D I W N A E J B m R k r H P G Z C U : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (he : couplingInputs a.p N A E m ∈ theory M x)
    (hw : coefficients a.p W (succ N) ∈ theory M x)
    (hr : le (succ (H*N)) R ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.inputCoordinates (theory M x) D I N A E J m k P G Z C U) :
    a.poweredCoefficient D I (theory M x) P
      (TerminalJetExponential.series a.p D I W (xiTable a.p N A J B m) N k r H) :=
  a.series_powered g D I W N A J B m R k r H P _ hp hD ha hw hr hk
    (a.input_series_coordinates g D I W N A E J B m R k r H P G Z C U hp ha he hk data)

#print axioms input_series_coordinates
#print axioms input_series_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
