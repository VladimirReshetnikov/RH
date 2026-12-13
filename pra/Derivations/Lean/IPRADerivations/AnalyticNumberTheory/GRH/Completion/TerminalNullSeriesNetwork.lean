import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesChosen

/-! Specialize to the actual family routes and edge exponents. No
path radix, summation width or replay table has to be supplied. -/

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

open TerminalFillingKronecker (labelRange)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def networkGamma (N X c F m : PTm 1) :=
  chosenGamma a.p N X a.Q c a.edges a.forward F m

def networkSeries (D I W N X c F J B m k r H : PTm 1) :=
  TerminalJetExponential.series a.p D I W (xiTable a.p N (a.networkGamma N X c F m) J B m) N k r H

theorem network_series_powered (g : Generated M x) (D I W N X c F J B m k r H P G Z C U : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hx : integralVariables a.p N X (a.Q*c) ∈ theory M x) (h0 : noConstants X (a.Q*c) ∈ theory M x)
    (hb : coefficients a.p B m ∈ theory M x) (hw : coefficients a.p W (succ N) ∈ theory M x)
    (data : a.inputCoordinates (theory M x) D I N (a.networkGamma N X c F m)
      (chosenExponents a.edges F m) J m k P G Z C U) :
    a.poweredCoefficient D I (theory M x) P (a.networkSeries D I W N X c F J B m k r H) := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend perm (prepend hf (prepend hx (prepend h0 (prepend hb nil)))))
  have bounds := close (maximal M x) nil (automatic_stride H N k)
  have hi := close (maximal M x) use (chosen_integral_inputs a.p N X a.Q c a.edges
    a.forward a.inverse a.r F m B (item use 0) (item use 1) (item use 2) (item use 3) (item use 5))
  have he := close (maximal M x) use (chosen_inputs a.p N X a.Q c a.edges
    a.forward a.inverse a.r F m (item use 1) (item use 2) (item use 4))
  exact a.input_series_powered g D I W N (a.networkGamma N X c F m) (chosenExponents a.edges F m)
    J B m (succ (H*N+k)) k r H P G Z C U hp hD hi he hw bounds.1 bounds.2 data

#print axioms network_series_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
