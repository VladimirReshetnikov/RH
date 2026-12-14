import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorSource
import IPRADerivations.Algebra.FiniteSeries.CommonPower
import IPRADerivations.Algebra.FiniteSeries.CopyConstant

/-! The Fourier multiplicities give one common power.

Each form occurs in every copy with the same weight. Take the power
after multiplying all the individual factors and before multiplying
by the residual integral series. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonSource (h : PTm 2) (a : FamilyNetwork n) (H c b D d R S C k z : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let N := wordLength d L
  let P := jetProduct h q D R S N ((b*a.m)*H) z
  jetMul q D R S N (wordDilation q D d L a.p (wordTable d L q D C))
    (jetPower q D R S N P (c*(k*k)))

theorem factor_source_common (h : PTm 2) (a : FamilyNetwork n)
    (H c b D I d R S U V C k z : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw a.p (d+d)) a.p D I R S U V) :
    Γ ⊢[PRAAx] factorSource h a H c b D d R S C k z ≐ commonSource h a H c b D d R S C k z := by
  have hq := packet.andE₂.andE₁
  have bounds := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  exact weighted_product_constant h _ _ _ _ _ _ _ _ _ hq (le_trans Common.one_le_two bounds.andE₁)
    bounds.andE₂.andE₁ (copy_constant_weights H (b*a.m) (c*(k*k)))

#print axioms factor_source_common

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
