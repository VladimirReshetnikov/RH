import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogRowsSecond
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluatedDifferentials
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedOmegaLaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDilation
import IPRADerivations.Algebra.FiniteSeries.CongruencePeriod
import IPRADerivations.Algebra.DividedPowers.OrdinaryLogDilation

/-! # The inert logarithmic series satisfies the second derivative equation

The curve input test controls the single exceptional inverse coefficient.
All other factors come from the parameter, its velocity and the horizontal
coordinate in the same change of variable. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalJetExponential (inertDegree inert_square subst_inertDegree)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inertLogSeries (p d R S U a E : PTm n) :=
  let q := pw p (d+d)
  let D := inertDegree p
  let Y := dividedCurveParameter p d D D R S a
  let χ := projectedChi q p D D R S d a E
  let ω := omegaDigits p D D d (projectedOmega q D D R S d a E)
  logOuterSum p (d+d) D R S (succ d) d U Y χ ω
ipra_subst inertLogSeries [subst_logOuterSum,subst_inertDegree,subst_dividedCurveParameter,
  subst_projectedChi,subst_omegaDigits,subst_projectedOmega,pw]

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
    Γ ⊢[PRAAx] logSecondEquation p (d+d) (inertDegree p) R S d a (inertLogSeries p d R S U a E) := by
  let D := inertDegree p
  let q := pw p (d+d)
  let X := MonicBasis.basis q D one
  let J := dilatedCurveParameter p d D D R S a
  let XJ := jetAct q D R S (succ d) X J
  let W := projectedOmega q D D R S d a E
  let χ := projectedChi q p D D R S d a E
  let B := evalJet q D R S d (succ d) XJ (projectedVelocity q D D R S d a E)
  let G := jetRescale q D R S (succ d) X
    (congruencePart q D (succ d) (pred (pw p two)) (pred p) (translatedX p (d+d) D R S d a))
  have hh := le_trans hd (le_add_right d d)
  have law := projected_omega_law p d D R S U V a C E hp packet he change test
  have period := inert_period_value p hp
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,hq,_,hD,_,_,hR,_,root,_⟩
  have rel : Γ ⊢[PRAAx] coeffPower q D R S X (pred (pw p two)) ≐ coeffScale q D p U :=
    (coeff_power_congr q D R S (.eqRefl X) period.eqSymm).eqTrans root
  have sw := congruence_support_period _ _ _ _ _ period
    (projected_omega_support q D D R S d a E hq hD hR hD)
  have sc := congruence_support_period _ _ _ _ _ period
    (projected_chi_support q p D D R S d a E hq hD hR hD)
  have low := dilated_parameter_vanish p d D D R S V a dil
  have van : Γ ⊢[PRAAx] jetVanish q D (succ d) XJ one := jet_vanish_act _ _ _ _ _ _ _ _ low
  have speed := dilated_parameter_euler p d D D R S V a E hp hd hD hR hD dil he change
  have inv := evaluated_omega_mul q D D R S d a E XJ hq hD hR hd he van
  have prod := evaluated_chi_mul q p D D R S d a E XJ hq hD hR hd he van
  have part := dilated_parameter_x_part p d D D R S V a E (pred p) hp hd hD hR hD dil he change
  refine DividedPowers.OrdinaryRing.log_second_dilation p (d+d) D R S d U X
    (dividedCurveParameter p d D D R S a) W (omegaDigits p D D d W) χ B G
    hp h₃ hh hD hR (le_congr (.eqRefl _) period hD) rel low law sw sc speed inv ?_
  exact prod.eqTrans (jet_scale_congr _ _ _ (.eqRefl _) (part.eqTrans
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _) (congruence_part_period _ _ _ _ _ period))))

#print axioms inert_log_second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
