import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftGrids

/-! A sampled network keeps the routes and exponent tables fixed.
The substituted variables, prefactor and xi coefficients can all depend
on the sample. The program computes every corresponding power record. -/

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

def sampleGammas (N : PTm 1) (X : PTm 2) (c F m : PTm 1) :=
  chosenGamma (Syn.shift a.p) (Syn.shift N) X (Syn.shift a.Q) (Syn.shift c)
    (Syn.shift a.edges) (Syn.shift a.forward) (Syn.shift F) (Syn.shift m)

theorem sample_gammas_at (N : PTm 1) (X : PTm 2) (c F m i : PTm 1) :
    inst2 (a.sampleGammas N X c F m) i (var 0) = a.networkGamma N (inst2 X i (var 0)) c F m := by
  simp only [sampleGammas,networkGamma,inst2,subst_chosenGamma,sample_read_shift]

def networkSamples (D I : PTm 1) (W : PTm 2) (N : PTm 1) (X : PTm 2)
    (c F J : PTm 1) (B : PTm 2) (m k r H : PTm 1) :=
  sampleSeries a.p D I W N (a.sampleGammas N X c F m) J B m k r H

theorem network_samples_at (D I : PTm 1) (W : PTm 2) (N : PTm 1) (X : PTm 2)
    (c F J : PTm 1) (B : PTm 2) (m k r H i : PTm 1) :
    inst2 (a.networkSamples D I W N X c F J B m k r H) i (var 0) =
      a.networkSeries D I (inst2 W i (var 0)) N (inst2 X i (var 0)) c F J
        (inst2 B i (var 0)) m k r H := by
  rw [networkSamples,sample_series_at,sample_gammas_at]
  rfl

def sampleQuotients (N : PTm 1) (X : PTm 2) (c F m Z C : PTm 1) :=
  unitTable (a.sampleGammas N X c F m) (Syn.shift (scaledTable a.p Z C N m)) (Syn.shift N) (Syn.shift m)

theorem sample_quotients_at (N : PTm 1) (X : PTm 2) (c F m Z C i : PTm 1) :
    inst2 (a.sampleQuotients N X c F m Z C) i (var 0) =
      unitTable (a.networkGamma N (inst2 X i (var 0)) c F m) (scaledTable a.p Z C N m) N m := by
  rw [← sample_gammas_at]
  simp only [sampleQuotients,inst2,subst_unitTable,sample_read_shift]

def networkSampleProgram (D I P : PTm 1) (W : PTm 2) (N : PTm 1) (X : PTm 2)
    (c F J : PTm 1) (B : PTm 2) (m k r H T C : PTm 1) :=
  let G := a.gradeGrid D I F T m N
  let Z := a.pairingGrid P F T m N
  sampleProgram a.p (pw a.p a.J) D I W N (a.sampleGammas N X c F m) J B m
    (succ (H*N+k)) k r H G Z C (a.sampleQuotients N X c F m Z C)

#print axioms sample_gammas_at
#print axioms network_samples_at
#print axioms sample_quotients_at

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
