import IPRADerivations.Algebra.DividedPowers.EvaluatedDifferentials
import IPRADerivations.Algebra.DividedPowers.ProjectedDilation
import IPRADerivations.Algebra.DividedPowers.ProjectedOmegaLaw
import IPRADerivations.Algebra.DividedPowers.OrdinaryLogDilation
import IPRADerivations.Algebra.FiniteSeries.CongruencePeriod

/-! # Second derivative of the projected logarithm

The period I = p²−1 need not be the width of the coefficient algebra.
Use any X satisfying X^I = pU and any witness Y for the dilation of
the shifted curve parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree subst_inertDegree)

def projectedLogSeries (p d D R S U Y a E : PTm n) :=
  let q := pw p (d+d)
  let I := inertDegree p
  let χ := projectedChi q p D I R S d a E
  let ω := omegaDigits p D I d (projectedOmega q D I R S d a E)
  logOuterSum p (d+d) D R S (succ d) d U Y χ ω
omit [Coefficients] in
ipra_subst projectedLogSeries [subst_logOuterSum,subst_inertDegree,
  subst_projectedChi,subst_omegaDigits,subst_projectedOmega,pw]

def projectedLogSecond (p k D R S X d a H : PTm n) :=
  let q := pw p k
  let N := succ d
  let A := congruencePart q D N (pred (pw p two)) (pred p) (translatedX p k D R S d a)
  let L := jetAct q D R S N (coeffPower q D R S X (p+one)) (jetDilation q D N p H)
  let E := jetEuler q D N
  E (jetAdd q D N (E L) (jetScale q D N (pred q) L)) ≐
    logSecondTarget q D R S N p X (jetRescale q D R S N X A)
omit [Coefficients] in
ipra_subst projectedLogSecond [pw,subst_congruencePart,subst_translatedX,subst_jetAct,subst_coeffPower,
  subst_jetDilation,subst_jetEuler,subst_jetAdd,subst_jetScale,subst_logSecondTarget,subst_jetRescale]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [UnitReduction]

theorem projected_log_second (p d D R S X U Y a C E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (root : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffPower q D R S X (inertDegree p) ≐ coeffScale q D p U)
    (dil : let q := pw p (d+d)
      Γ ⊢[PRAAx] shiftRescale q D R S (succ d) X (curveParameter p (d+d) D (inertDegree p) R S d a) ≐
        jetDilation q D (succ d) p Y)
    (lowY : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) Y one)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (inertDegree p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : Γ ⊢[PRAAx] curveInputTest p d D (inertDegree p) R S a C) :
    Γ ⊢[PRAAx] projectedLogSecond p (d+d) D R S X d a (projectedLogSeries p d D R S U Y a E) := by
  let I := inertDegree p
  let q := pw p (d+d)
  let J := jetDilation q D (succ d) p Y
  let XJ := jetAct q D R S (succ d) X J
  let W := projectedOmega q D I R S d a E
  let χ := projectedChi q p D I R S d a E
  let B := evalJet q D R S d (succ d) XJ (projectedVelocity q D I R S d a E)
  let G := jetRescale q D R S (succ d) X
    (congruencePart q D (succ d) (pred (pw p two)) (pred p) (translatedX p (d+d) D R S d a))
  have hh := le_trans hd (le_add_right d d)
  have law := projected_omega_law p d D R S a C E hp hD hR he change test
  have period := inert_period_value p hp
  have hI := le_trans Common.one_le_two (inert_degree p hp.andE₁)
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have rel : Γ ⊢[PRAAx] coeffPower q D R S X (pred (pw p two)) ≐ coeffScale q D p U :=
    (coeff_power_congr q D R S (.eqRefl X) period.eqSymm).eqTrans root
  have sw := congruence_support_period _ _ _ _ _ period
    (projected_omega_support q D I R S d a E hq hD hR hI)
  have sc := congruence_support_period _ _ _ _ _ period
    (projected_chi_support q p D I R S d a E hq hD hR hI)
  have low := jet_dilation_vanish q D (succ d) p Y one lowY
  have van : Γ ⊢[PRAAx] jetVanish q D (succ d) XJ one := jet_vanish_act _ _ _ _ _ _ _ _ low
  have speed := dilated_parameter_euler_at p (d+d) d D I R S X Y a E hp hd (le_add_right d d) hD hR hI dil he change
  have inv := evaluated_omega_mul q D I R S d a E XJ hq hD hR hd he van
  have prod := evaluated_chi_mul q p D I R S d a E XJ hq hD hR hd he van
  have part := dilated_parameter_x_part_at p (d+d) d D I R S X Y a E (pred p) hp hd (le_add_right d d) hD hR hI dil he change
  refine log_second_dilation p (d+d) D R S d U X
    Y W (omegaDigits p D I d W) χ B G
    hp h₃ hh hD hR (le_congr (.eqRefl _) period hI) rel low law sw sc speed inv ?_
  exact prod.eqTrans (jet_scale_congr _ _ _ (.eqRefl _) (part.eqTrans
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _) (congruence_part_period _ _ _ _ _ period))))

#print axioms subst_projectedLogSeries
#print axioms subst_projectedLogSecond
#print axioms projected_log_second

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
