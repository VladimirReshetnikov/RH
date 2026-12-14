import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveResidueEquation
import IPRADerivations.Algebra.FiniteSeries.ShiftDilationAction

/-! # Evaluate projected coordinates at the dilated parameter

Write Y for the divided parameter and J for Y(pz). The shifted
dilation identity gives X J = T(Xz). This identifies both the Euler
velocity of X J and each residue class of the translated X coordinate
after rescaling. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dividedCurveParameter (p d D I R S a : PTm n) :=
  let q := pw p (d+d)
  let T := curveParameter p (d+d) D I R S d a
  dividedParameter q p D d (shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T)
ipra_subst dividedCurveParameter [pw,subst_curveParameter,subst_dividedParameter,subst_shiftRescale,MonicBasis.subst_basis]

def dilatedCurveParameter (p d D I R S a : PTm n) :=
  jetDilation (pw p (d+d)) D (succ d) p (dividedCurveParameter p d D I R S a)
ipra_subst dilatedCurveParameter [pw,subst_jetDilation,subst_dividedCurveParameter]

theorem dilated_parameter_vanish (p d D I R S V a : PTm n)
    (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a) :
    Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) (dilatedCurveParameter p d D I R S a) one :=
  jet_dilation_vanish _ _ _ _ _ _ dil.andE₂.andE₁

theorem dilated_parameter_rescale (p d D I R S V a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    let J := dilatedCurveParameter p d D I R S a
    Γ ⊢[PRAAx] jetAct q D R S (succ d) X J ≐
      jetRescale q D R S (succ d) X (curveParameter p (d+d) D I R S d a) := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have low := (curve_parameter_initial p (d+d) D I R S d a hp hq hD hR hd).andE₁
  exact jet_act_of_shift_dilation _ _ _ _ _ _ _ _ _ hq hD hR low dil.andE₁

theorem dilated_parameter_euler (p d D I R S V a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (hI : Γ ⊢[PRAAx] le one I) (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    let Z := jetAct q D R S (succ d) X (indeterminateJet q D R S (succ d))
    let XJ := jetAct q D R S (succ d) X (dilatedCurveParameter p d D I R S a)
    let B := projectedVelocity q D I R S d a E
    Γ ⊢[PRAAx] jetEuler q D (succ d) XJ ≐
      jetMul q D R S (succ d) (jetScale q D (succ d) p Z) (evalJet q D R S d (succ d) XJ B) := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have eq := dilated_parameter_rescale _ _ _ _ _ _ _ _ hp hd hD hR dil
  refine (jet_euler_congr _ _ _ eq).eqTrans ?_
  refine (projected_velocity_rescale _ _ _ _ _ _ _ _ _ _ hp hq hD hR hd hI he change).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (eval_jet_congr _ _ _ _ _ _ eq.eqSymm (.eqRefl _))

theorem dilated_parameter_x_part (p d D I R S V a E j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (hI : Γ ⊢[PRAAx] le one I) (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    let XJ := jetAct q D R S (succ d) X (dilatedCurveParameter p d D I R S a)
    let G := congruencePart q D (succ d) I j (projectedX q D R S d a E)
    Γ ⊢[PRAAx] evalJet q D R S d (succ d) XJ G ≐ jetRescale q D R S (succ d) X
      (congruencePart q D (succ d) I j (translatedX p (d+d) D R S d a)) := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have eq := dilated_parameter_rescale _ _ _ _ _ _ _ _ hp hd hD hR dil
  have part := projected_x_part p (d+d) D I R S d a E j hp hq hD hR hd hI he change
  refine (eval_jet_congr _ _ _ _ _ _ eq (.eqRefl _)).eqTrans ?_
  exact (jet_rescale_eval _ _ _ _ _ _ _ _ _ hq hD hR).eqSymm.eqTrans
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _) part.eqSymm)

#print axioms subst_dividedCurveParameter
#print axioms subst_dilatedCurveParameter
#print axioms dilated_parameter_vanish
#print axioms dilated_parameter_rescale
#print axioms dilated_parameter_euler
#print axioms dilated_parameter_x_part

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
