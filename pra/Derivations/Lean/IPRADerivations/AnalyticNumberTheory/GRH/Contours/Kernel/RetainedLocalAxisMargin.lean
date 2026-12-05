import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterChartAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedNonrealOrdinateCenter

/-! At the axis the Euler product can always be evaluated in the fixed
height-zero chart. Its lower denominator is independent of the much
larger height of the original report. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalAxisMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open RetainedEulerCenterReadback (center lipschitz stepDenFor step_positive)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareSourceDigit)
open GeneratedCharacterSquareDecision (principalSquare square_cases witness)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (q : PTm n) := maximum (num 4*q) (stepDenFor true q zero zero)

def sourceClock (q o : PTm n) := RetainedRealAxisCenter.centerClock q+
  RetainedNonrealOrdinateCenter.centerClockFor true q o zero zero one zero zero

def targetClock (q o J : PTm n) := sourceClock q o+
  binaryLength (two*RetainedCenterChartAgreement.shift q zero J (denominator q))

def radiusDenominator (q J : PTm n) := two*denominator q*lipschitz q J

theorem denominator_positive (q : PTm n) : Γ ⊢[PRAAx] le one (denominator q) :=
  le_trans (step_positive true q zero zero) (maximum_right _ _)

theorem radius_positive (q J : PTm n) : Γ ⊢[PRAAx] le one (radiusDenominator q J) :=
  positive_product _ _ (positive_product _ _ Common.one_le_two (denominator_positive q)) (le_add_right one _)

private theorem local_lower (q o t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ht : Γ ⊢[PRAAx] le (sourceClock q o) t) :
    Γ ⊢[PRAAx] lower (center t q o zero one zero zero) one (denominator q) := by
  let B := denominator q
  let E := stepDenFor true q zero zero
  let L := lipschitz q zero
  let r := witness q o
  have hB := denominator_positive (Γ := Γ) q
  have hE := step_positive (Γ := Γ) true q zero zero
  have left := le_trans (le_add_right (RetainedRealAxisCenter.centerClock q) _) ht
  have right := le_trans (le_add_left (RetainedNonrealOrdinateCenter.centerClockFor true q o zero zero one zero zero) _) ht
  refine (square_cases q o).orE ?_ ?_
  · let Δ := principalSquare q o :: Γ
    have lo := RetainedRealAxisCenter.center_lower q o zero t (Common.pos_of_one_le hq.wk) ho.wk Prf.hyp0 left.wk
    have caps : Δ ⊢[PRAAx] le (one*(num 8*q)) (two*B) :=
      le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two (maximum_left (num 4*q) E))
    exact PrincipalRawPoleSample.lower_weaken _ one B two (num 8*q) hB.wk
      (positive_product _ _ (Common.one_le_succ (num 7)) hq.wk) caps lo
  · let Δ := (lt r q ⋏ lt one (squareSourceDigit q o r))::Γ
    have nr : Δ ⊢[PRAAx] lt r q ⋏ lt one (squareSourceDigit q o r) := Prf.hyp0
    have lo := RetainedNonrealOrdinateCenter.center_lower_with true t q o r zero zero one zero zero hq.wk ho.wk
      nr.andE₁ nr.andE₂ (le_refl one) (zero_le _) (zero_le _) (le_congr (mul_zero two).eqSymm (.eqRefl _) (zero_le _)) right.wk
    have caps : Δ ⊢[PRAAx] le (one*E) (L*B) :=
      Common.mul_le_mul (le_add_right one _) (maximum_right (num 4*q) E)
    exact PrincipalRawPoleSample.lower_weaken _ one B L E hB.wk hE.wk caps lo

/-- The literal Taylor name on the original chart has a lower bound
whose denominator depends only on the modulus. -/
theorem center_lower (q o J t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ht : Γ ⊢[PRAAx] le (targetClock q o J) t) :
    Γ ⊢[PRAAx] lower (center t q o J one zero zero) one (two*denominator q) :=
  RetainedCenterChartAgreement.center_transfer t q o zero J one zero zero (denominator q) hq ho (le_refl one)
    (zero_le _) (zero_le _) (zero_le _) (denominator_positive q) (le_trans (le_add_left _ _) ht)
    (local_lower q o t hq ho (le_trans (le_add_right _ _) ht))

theorem scaled_lower (q o J t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ht : Γ ⊢[PRAAx] le (targetClock q o J) t) :
    Γ ⊢[PRAAx] lower (center t q o J one zero zero) (lipschitz q J) (radiusDenominator q J) :=
  PrincipalRawPoleSample.lower_weaken _ _ _ _ _ (radius_positive q J)
    (positive_product _ _ Common.one_le_two (denominator_positive q))
    (le_of_eq_add (d := zero) (by unfold radiusDenominator; ipra_ring)) (center_lower q o J t hq ho ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalAxisMargin
