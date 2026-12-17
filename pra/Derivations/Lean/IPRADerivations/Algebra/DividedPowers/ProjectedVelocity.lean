import IPRADerivations.Algebra.DividedPowers.ProjectedCoordinate
import IPRADerivations.Algebra.DividedPowers.TranslatedYVelocity
import IPRADerivations.Algebra.DividedPowers.TableChainRule
import IPRADerivations.Algebra.FiniteSeries.CongruenceStep

/-! # Velocity of the projected parameter

The degree-one class T of the cleared Y coordinate satisfies
T' = p B(T). Evaluate 1 + 3X² − aY on the two outer coordinate
polynomials and keep degrees divisible by I to obtain B. Its
constant term is one. This construction uses the cleared curve
recurrence directly and avoids division by the tangent p. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def projectedVelocity (q D I R S d a E : PTm n) :=
  congruencePart q D (succ d) I zero
    (yVelocity q D R S (succ d) a (projectedX q D R S d a E) (projectedY q D R S d E))
omit [Coefficients] in
ipra_subst projectedVelocity [subst_congruencePart,subst_yVelocity,subst_projectedX,subst_projectedY]

theorem projected_velocity_initial (q D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two) :
    Γ ⊢[PRAAx] entry (projectedVelocity q D I R S d a E) zero ≐ coeffUnit q D R S := by
  have hn := Common.one_le_succ (Γ := Γ) d
  have low := (projected_y_initial q D R S d E hq hD hR hd he).andE₁
  refine (congruence_part_keep _ _ _ _ _ _ zero hn (.eqRefl _)).eqTrans ?_
  exact y_velocity_initial _ _ _ _ _ _ _ _ hq hD hR hn
    (projected_x_initial _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) he)
    (jet_vanish_at _ _ _ _ _ zero low hn (le_refl one))

variable [ModularCoefficients]

theorem translated_velocity_step (p k D R S d a i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hi : Γ ⊢[PRAAx] lt i d) :
    let q := pw p k
    let X := translatedX p k D R S d a
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] coeffScale q D (succ i) (entry Y (succ i)) ≐
      coeffScale q D p (entry (yVelocity q D R S (succ d) a X Y) i) := by
  have next : Γ ⊢[PRAAx] lt (succ i) (succ d) := Common.succ_le_succ hi
  have live := lt_of_lt_of_le hi (le_succ_self d)
  have step := cleared_curve_step p k D R S a (coeffZero (pw p k) D) d i hp hq hD hR
    (scalar_zero_vec _ _ _) hi
  refine (scalar_right_congr _ _ _ (sequence_decode readY next)).eqTrans ?_
  exact ((fst_pair _ _).sndE.eqSymm.eqTrans step.fstE.sndE).eqTrans
    (scalar_right_congr _ _ _ (y_velocity_at _ _ _ _ _ _ _ _ live).eqSymm)

variable [MonicCoefficients] [CoordinateCoefficients]

theorem projected_velocity_eval (p k D I R S d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (hI : Γ ⊢[PRAAx] le one I) (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let X := translatedX p k D R S d a
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] congruencePart q D (succ d) I zero (yVelocity q D R S (succ d) a X Y) ≐
      evalJet q D R S d (succ d) (curveParameter p k D I R S d a) (projectedVelocity q D I R S d a E) := by
  have hx := projected_x_polynomial p k D I R S d a E hp hq hD hR hd he change
  have hy := projected_y_polynomial p k D I R S d a E hp hq hD hR hd he change
  have low := (curve_parameter_initial p k D I R S d a hp hq hD hR hd).andE₁
  refine Prf.eqTrans ?_ (congruence_part_eval _ _ _ _ _ _ _ _ _ _ hI (congruence_part_support _ _ _ _ _ _))
  refine congruence_part_congr _ _ _ _ _ ?_
  refine Prf.eqTrans ?_ (eval_y_velocity _ _ _ _ _ _ _ _ _ _ _ hq hD hR low
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))).eqSymm
  exact jet_add_congr _ _ _
    (jet_add_congr _ _ _ (.eqRefl _) (jet_scale_congr _ _ _ (.eqRefl _) (jet_mul_congr _ _ _ _ _ hx hx)))
    (jet_scale_congr _ _ _ (.eqRefl _) (jet_act_congr _ _ _ _ _ (.eqRefl _) hy))

theorem projected_velocity_step (p k D I R S d a E i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (hI : Γ ⊢[PRAAx] le one I) (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E))
    (hi : Γ ⊢[PRAAx] lt i d) :
    let q := pw p k
    let T := curveParameter p k D I R S d a
    let B := projectedVelocity q D I R S d a E
    Γ ⊢[PRAAx] coeffScale q D (succ i) (entry T (succ i)) ≐
      coeffScale q D p (entry (evalJet q D R S d (succ d) T B) i) := by
  have row := translated_velocity_step p k D R S d a i hp hq hD hR hi
  have ev := projected_velocity_eval p k D I R S d a E hp hq hD hR hd hI he change
  exact (congruence_part_step _ _ _ _ zero _ _ _ _ hI hi row).eqTrans
    (scalar_right_congr _ _ _ (entry_congr ev (.eqRefl i)))

theorem projected_velocity_derivative (p k D I R S d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (hI : Γ ⊢[PRAAx] le one I) (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let T := curveParameter p k D I R S d a
    let B := projectedVelocity q D I R S d a E
    Γ ⊢[PRAAx] polyDerivative q D d T ≐ jetScale q D d p (evalJet q D R S d (succ d) T B) := by
  dsimp only at change ⊢
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hq,hD,hR,hd,hI,he,change] using [subst_prime,subst_jetVanish,subst_curveParameter,
    subst_translatedCoordinate,subst_projectedVelocity,subst_evalJet,subst_coordinateGenerator,pw]
  refine (poly_derivative_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  exact projected_velocity_step _ _ _ _ _ _ _ _ _ _ hp hq hD hR hd hI he change hi

#print axioms subst_projectedVelocity
#print axioms projected_velocity_initial
#print axioms translated_velocity_step
#print axioms projected_velocity_eval
#print axioms projected_velocity_step
#print axioms projected_velocity_derivative

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
