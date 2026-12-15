import IPRADerivations.Algebra.DividedPowers.TranslatedCubic
import IPRADerivations.Algebra.DividedPowers.CurveCoordinate
import IPRADerivations.Algebra.FiniteSeries.CongruenceEvaluation
import IPRADerivations.Algebra.FiniteSeries.CubicInitial
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrigin
import IPRADerivations.Algebra.FiniteSeries.InverseTangent

/-! # Both translated coordinates in the projected parameter

Write T for the degree-one class of the translated Y table. The
inverse iteration acts on the outer change of coordinate, whose
tangent is one. Compose the resulting polynomial with the cubic
iteration to obtain X. Since T has only degrees congruent to one,
any chosen class of X can be selected before substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def projectedY (q D R S d E : PTm n) :=
  inverseIteration q D R S d (jetScale q D (succ d) one E) d
omit [Coefficients] in
ipra_subst projectedY [subst_inverseIteration,subst_jetScale]

def projectedX (q D R S d a E : PTm n) :=
  evalJet q D R S d (succ d) (projectedY q D R S d E) (cubicIteration q D R S d a d)
omit [Coefficients] in
ipra_subst projectedX [subst_evalJet,subst_projectedY,subst_cubicIteration]

theorem projected_y_initial (q D R S d E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two) :
    let V := projectedY q D R S d E
    Γ ⊢[PRAAx] jetVanish q D (succ d) V one ⋏ entry V one ≐ coeffUnit q D R S :=
  inverse_iteration_initial _ _ _ _ _ _ hq hD hR hd (jet_vanish_scale _ _ _ _ _ _ he)

theorem projected_x_initial (q D R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two) :
    Γ ⊢[PRAAx] entry (projectedX q D R S d a E) zero ≐ coeffZero q D := by
  have low := inverse_iteration_vanish q D R S d _ d (jet_vanish_scale _ _ _ one _ _ he)
  exact eval_jet_zero_at_zero _ _ _ _ _ _ _ _ hq
    (jet_vanish_at _ _ _ _ _ zero low (Common.one_le_succ _) (le_refl one))
    (cubic_iteration_initial _ _ _ _ _ _ _ hq)

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem projected_y_polynomial (p k D I R S d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    Γ ⊢[PRAAx] translatedCoordinate p k D R S d a ≐
      evalJet q D R S d (succ d) (curveParameter p k D I R S d a) (projectedY q D R S d E) := by
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  have low := (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁
  have eq := coordinate_generator_inverse _ _ _ _ _ _ _ _ hq hD hR hd fix change
  exact eval_inverse _ _ _ _ _ _ _ _ hq hD hR hd (congruence_part_vanish _ _ _ _ _ _ _ low)
    (congruence_part_action_fixed _ _ _ _ _ _ _ _ _ fix) low (jet_vanish_scale _ _ _ _ _ _ he) eq

theorem projected_x_polynomial (p k D I R S d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    Γ ⊢[PRAAx] translatedX p k D R S d a ≐
      evalJet q D R S d (succ d) (curveParameter p k D I R S d a) (projectedX q D R S d a E) := by
  have inv := projected_y_polynomial p k D I R S d a E hp hq hD hR hd he change
  have low := (curve_parameter_initial p k D I R S d a hp hq hD hR hd).andE₁
  refine (translated_x_polynomial p k D R S d a hp hq hD hR hd).eqTrans ?_
  exact (eval_jet_congr _ _ _ _ _ _ inv (.eqRefl _)).eqTrans
    (eval_jet_comp_same _ _ _ _ _ _ _ _ hq hD hR low).eqSymm

theorem projected_x_part (p k D I R S d a E j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (hI : Γ ⊢[PRAAx] le one I) (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    Γ ⊢[PRAAx] congruencePart q D (succ d) I j (translatedX p k D R S d a) ≐
      evalJet q D R S d (succ d) (curveParameter p k D I R S d a)
        (congruencePart q D (succ d) I j (projectedX q D R S d a E)) := by
  have eq := projected_x_polynomial p k D I R S d a E hp hq hD hR hd he change
  exact (congruence_part_congr _ _ _ _ _ eq).eqTrans
    (congruence_part_eval _ _ _ _ _ _ _ _ _ _ hI (congruence_part_support _ _ _ _ _ _))

#print axioms subst_projectedY
#print axioms subst_projectedX
#print axioms projected_y_initial
#print axioms projected_x_initial
#print axioms projected_y_polynomial
#print axioms projected_x_polynomial
#print axioms projected_x_part

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
