import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaResidualFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedJet

/-! Assemble the source for the actual Fourier family.

Each copy uses the prescribed weight c k². The product and the
field exponent range over exactly the same copies and form indices. -/

set_option autoImplicit false
set_option maxHeartbeats 2010000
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

def factorSource (h : PTm 2) (a : FamilyNetwork n) (H c b D d R S C k z : PTm n) :=
  let L := volume a.Q b a.m
  let W := fourierWeights H b a.m (c*(k*k))
  residualProduct h (pw a.p (d+d)) D R S a.p d L C ((b*a.m)*H) W z

def factorWords (g : PTm 2) (a : FamilyNetwork n) (H c b D d R S C k y : PTm n) :=
  let L := volume a.Q b a.m
  let W := fourierWeights H b a.m (c*(k*k))
  totalPrefactor g (pw a.p (d+d)) D R S d L C ((b*a.m)*H) W y

theorem factor_source_eq (h f g : PTm 2) (a : FamilyNetwork n)
    (H c b D I d R S U V C k z u y : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw a.p (d+d)) a.p D I R S U V)
    (rows : Γ ⊢[PRAAx] wordOrders f (pw a.p (d+d)) D d (volume a.Q b a.m)
      (FiniteSeries.wordBlock d (volume a.Q b a.m) * two) ((b*a.m)*H) u)
    (factors : Γ ⊢[PRAAx] factorMatches h f g a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume a.Q b a.m) ((b*a.m)*H) z u y) :
    Γ ⊢[PRAAx] factorSource h a H c b D d R S C k z ≐
      clearedSource a b d D R S (factorWords g a H c b D d R S C k y)
        (fieldExponent f a b D d H c k u) := by
  have hq := packet.andE₂.andE₁
  have bounds := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  exact cleared_residual_factor h f g a.p (d+d) D R S _ d (volume a.Q b a.m) C ((b*a.m)*H)
    (fourierWeights H b a.m (c*(k*k))) z u y hp hq (le_trans Common.one_le_two bounds.andE₁)
    bounds.andE₂.andE₁ rows factors

#print axioms factor_source_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
