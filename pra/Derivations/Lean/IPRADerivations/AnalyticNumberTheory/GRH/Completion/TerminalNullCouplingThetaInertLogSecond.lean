import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogRemainders
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDilation
import IPRADerivations.Algebra.FiniteSeries.CongruencePeriod
import IPRADerivations.Algebra.DividedPowers.OrdinaryLogDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveScalarInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.Algebra.DividedPowers.ProjectedLogSecond

/-! # The inert logarithmic series satisfies the second derivative equation

The curve input test controls the single exceptional inverse coefficient.
All other factors come from the parameter, its velocity and the horizontal
coordinate in the same change of variable. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared
  (projectedLogSeries subst_projectedLogSeries projectedLogSecond projected_log_second)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalJetExponential (inertDegree inert_square subst_inertDegree)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inertLogSeries (p d R S U a E : PTm n) :=
  let D := inertDegree p
  projectedLogSeries p d D R S U (dividedCurveParameter p d D D R S a) a E
ipra_subst inertLogSeries [subst_projectedLogSeries,subst_inertDegree,subst_dividedCurveParameter]

theorem inert_log_second (p d R S U V a C E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : let D := inertDegree p
      Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D D R S U V)
    (dil : let D := inertDegree p
      Γ ⊢[PRAAx] curveDilation p d D D R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) (inertDegree p) (succ d) E two)
    (change : let q := pw p (d+d)
      let D := inertDegree p
      Γ ⊢[PRAAx] curveParameter p (d+d) D D R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : let D := inertDegree p
      Γ ⊢[PRAAx] curveInputTest p d D D R S a C) :
    Γ ⊢[PRAAx] projectedLogSecond p (d+d) (inertDegree p) R S
      (MonicBasis.basis (pw p (d+d)) (inertDegree p) one) d a (inertLogSeries p d R S U a E) := by
  let D := inertDegree p
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,_,_,hD,_,_,hR,_,root,_⟩
  exact projected_log_second p d D R S (MonicBasis.basis (pw p (d+d)) D one) U
    (dividedCurveParameter p d D D R S a) a C E hp h₃ hd hD hR root
    dil.andE₁ dil.andE₂.andE₁ he change test

#print axioms inert_log_second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
