import IPRADerivations.Algebra.DividedPowers.ProjectedEuler
import IPRADerivations.Algebra.FiniteSeries.ShiftDilationAction

/-! # Evaluate projected coordinates at the dilated parameter

Write Y for the divided parameter and J for Y(pz). The shifted
dilation identity gives X J = T(Xz). This identifies both the Euler
velocity of X J and each residue class of the translated X coordinate
after rescaling. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [MonicCoefficients] [CoordinateCoefficients] in
theorem dilated_parameter_rescale_at (p k d D I R S X W a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (dil : let q := pw p k
      Γ ⊢[PRAAx] shiftRescale q D R S (succ d) X (curveParameter p k D I R S d a) ≐
        jetDilation q D (succ d) p W) :
    let q := pw p k
    let J := jetDilation q D (succ d) p W
    Γ ⊢[PRAAx] jetAct q D R S (succ d) X J ≐
      jetRescale q D R S (succ d) X (curveParameter p k D I R S d a) := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have low := (curve_parameter_initial p k D I R S d a hp hq hD hR hd).andE₁
  exact jet_act_of_shift_dilation _ _ _ _ _ _ _ _ _ hq hD hR low dil

theorem dilated_parameter_euler_at (p k d D I R S X W a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I)
    (dil : let q := pw p k
      Γ ⊢[PRAAx] shiftRescale q D R S (succ d) X (curveParameter p k D I R S d a) ≐
        jetDilation q D (succ d) p W)
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let Z := jetAct q D R S (succ d) X (indeterminateJet q D R S (succ d))
    let XJ := jetAct q D R S (succ d) X (jetDilation q D (succ d) p W)
    let B := projectedVelocity q D I R S d a E
    Γ ⊢[PRAAx] jetEuler q D (succ d) XJ ≐
      jetMul q D R S (succ d) (jetScale q D (succ d) p Z) (evalJet q D R S d (succ d) XJ B) := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have eq := dilated_parameter_rescale_at p k d D I R S X W a hp hd hk hD hR dil
  refine (jet_euler_congr _ _ _ eq).eqTrans ?_
  refine (projected_velocity_rescale _ _ _ _ _ _ _ _ _ _ hp hq hD hR hd hI he change).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (eval_jet_congr _ _ _ _ _ _ eq.eqSymm (.eqRefl _))

theorem dilated_parameter_x_part_at (p k d D I R S X W a E j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I)
    (dil : let q := pw p k
      Γ ⊢[PRAAx] shiftRescale q D R S (succ d) X (curveParameter p k D I R S d a) ≐
        jetDilation q D (succ d) p W)
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let XJ := jetAct q D R S (succ d) X (jetDilation q D (succ d) p W)
    let G := congruencePart q D (succ d) I j (projectedX q D R S d a E)
    Γ ⊢[PRAAx] evalJet q D R S d (succ d) XJ G ≐ jetRescale q D R S (succ d) X
      (congruencePart q D (succ d) I j (translatedX p k D R S d a)) := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have eq := dilated_parameter_rescale_at p k d D I R S X W a hp hd hk hD hR dil
  have part := projected_x_part p k D I R S d a E j hp hq hD hR hd hI he change
  refine (eval_jet_congr _ _ _ _ _ _ eq (.eqRefl _)).eqTrans ?_
  exact (jet_rescale_eval _ _ _ _ _ _ _ _ _ hq hD hR).eqSymm.eqTrans
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _) part.eqSymm)

#print axioms dilated_parameter_rescale_at
#print axioms dilated_parameter_euler_at
#print axioms dilated_parameter_x_part_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
