import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedDirectCollarWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalRightJoin

/-! The first integer column reached by the all-character horizontal
collar on the left of one, with the original grid denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportLeftFrontier

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open RetainedAxisReportPrecision (size)
open PrincipalCanonicalCostBound (retainedRate)
open RetainedEulerCenterReadback (stepDen stepDenFor step_positive lipschitz)
open RetainedOffAxisReportCollar (doubledChart)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedReportVertexMinimum (minimumAt)
open CountedGridResolutionTerm (resolutionT)
open PrincipalPoleOrdinateFloor (height)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_left maximum_right maximum_le)
open RetainedOriginalUniformCollar (widthDenominatorFor widthDenominator compactDenominator)
open PrincipalRightGridFormula (denominatorT)
open RetainedReportRightStripScan (excess)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstCovered (q J S : PTm n) := monus S (quo S (widthDenominatorFor true q J))

private theorem width_positive (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (widthDenominatorFor true q J) :=
  le_trans (positive_product _ _ Common.one_le_two (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 15)) hq) (le_add_right one _))) (maximum_left _ _)

/-- The direct collar contains the older cubed-shift collar. -/
theorem width_le_previous (q J : PTm n) :
    Γ ⊢[PRAAx] le (widthDenominatorFor true q J) (widthDenominator q J) := by
  let D := stepDenFor true q J (doubledChart J)
  let C := num 4*compactDenominator q J
  let E := stepDen q J (doubledChart J)
  let R := two*retainedRate q J
  let W := widthDenominator q J
  have small : Γ ⊢[PRAAx] le D E := le_congr (pw_one D) (.eqRefl _)
    (pw_le_pw_exp (step_positive true q J (doubledChart J)) (Common.one_le_succ (num 2)))
  have c : Γ ⊢[PRAAx] le C W := le_trans (maximum_left C (num 4*E)) (maximum_right R _)
  have e : Γ ⊢[PRAAx] le (num 4*E) W := le_trans (maximum_right C (num 4*E)) (maximum_right R _)
  exact maximum_le (maximum_left R _) (maximum_le c (le_trans (mul_le_mul_left (num 4) small) e))

/-- At least the entire original right-strip excess, counted in grid
columns, is also covered to the left of one. -/
theorem clearance_covers_excess (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let S := denominatorT q L H (resolutionT q L H)
    Γ ⊢[PRAAx] le (excess q J L) (quo S (widthDenominatorFor true q J)) := by
  intro J L H S
  have width := le_trans (width_le_previous (Γ := Γ) q J) (RetainedOriginalRightJoin.width_le_rate q y N hq)
  have eq := RetainedReportRightStripScan.denominator_factor q J L hq (QuarticTaylorBudgets.strictBinaryLength_positive _)
  exact Division.le_quo_of_mul_le (Common.pos_of_one_le (width_positive q J hq))
    (le_congr (.eqRefl _) eq.eqSymm (mul_le_mul_right (excess q J L) width))

/-- From the exact first covered column through real part one, the
original retained minimum passes on every ordinate. -/
theorem minimum_from_first (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) :
    let J := reportJT q y
    let H := J+num 8
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le (firstCovered q J S) i) → (Γ ⊢[PRAAx] le i S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro J H hj covered hi
  let B := widthDenominatorFor true q J
  let Q := quo S B
  have src : Γ ⊢[PRAAx] le S (i+Q) := le_trans (Common.le_add_monus S Q)
    (le_congr (.eqRefl _) (add_comm Q i) (add_le_add_left Q covered))
  have read : Γ ⊢[PRAAx] height i S ≐ monus S i := (congrAdd hi (.eqRefl _)).eqTrans (zero_add _)
  have diff := le_congr read.eqSymm (.eqRefl _) (Order.monus_le_of_le_add src)
  have near := Division.mul_le_of_le_quo (Common.pos_of_one_le (width_positive q J hq)) diff
  exact RetainedOriginalUniformCollar.minimum_with true q y N S i j hq hS hj near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportLeftFrontier
