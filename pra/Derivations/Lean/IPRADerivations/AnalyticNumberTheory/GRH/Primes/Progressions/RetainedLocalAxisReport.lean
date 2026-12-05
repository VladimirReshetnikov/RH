import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedLocalAxisBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalUniformCollar

/-! The modulus-only axis margin pays the original selected logarithmic
slot throughout a two-dimensional neighborhood of one. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalAxisReport

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedLocalAxisMargin (radiusDenominator radius_positive targetClock scaled_lower)
open RetainedReportVertexMinimum (minimumAt)
open RetainedAxisGridDistance (withinAxis axisDisplacement distance_to_axis)
open RetainedAxisReportCollar (axisSelected)
open RetainedCenterVertexCollar (vertex_source stored_collar)
open GaussianRootSchedule (binaryLength)
open GaussianRationalHorner (positive_product)
open QuadraticRightBoxGrid (centeredVertex)
open CountedGridResolutionTerm (resolutionT)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open GaussianCoefficientNameBounds (unit)
open RetainedAxisReportPrecision (size)
open ComplexLogarithmRemainder (normSq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def outside (q J S i j : PTm n) : Fm PTm n :=
  let D := num 4*radiusDenominator q J
  lt (S*S) ((D*D)*normSq (axisDisplacement S (J+num 8) i j))

theorem minimum (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] withinAxis S H i j (num 4*radiusDenominator q J)) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j) := by
  intro J L H hj near
  let E := radiusDenominator q J
  let o := axisSelected q J L S i j
  let s := binaryLength (num 8*(two*E))
  let t := targetClock q o J+s
  let k := prescribedStage q J L
  let a := centeredVertex J one zero one zero
  let b := centeredVertex J S H i j
  have hE := radius_positive (Γ := Γ) q J
  have h4 := positive_product _ _ (Common.one_le_succ (num 3)) hE
  apply RetainedOriginalUniformCollar.selected_minimum q J L S i j E hE (RetainedLocalAxisBudget.precision_pays q y N hq)
  intro live hk pay
  have aSource := vertex_source q o J one zero one zero hq.wk live (le_refl _)
    (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 31)))
    (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 3))) (zero_le _) (zero_le _)
  have bSource := vertex_source q o J S H i j hq.wk live hS.wk hl.wk hr.wk hj.wk (le_refl _)
  exact stored_collar q o J a b E s t k aSource bSource hE.wk (le_add_left _ _) hk pay
    (distance_to_axis J S H i j _ hS.wk h4.wk near.wk)
    (scaled_lower q o J t hq.wk live (le_add_right _ _))

/-- The residual point test is only needed strictly outside the new disk. -/
theorem minimum_of_outside (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] outside q J S i j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  intro J H T hj tail
  let D := num 4*radiusDenominator q J
  refine (lt_or_le (S*S) ((D*D)*normSq (axisDisplacement S H i j))).orE (tail.wk.impE Prf.hyp0) ?_
  exact minimum q y N S i j hq.wk hS.wk hl.wk hr.wk hj.wk Prf.hyp0

/-- A simpler polynomial sufficient condition uses only the original
modulus and its report magnitude. -/
theorem polynomial_minimum (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let A := (unit (num 640)*pw (succ q) (num 5))*pw (size q J) (num 5)
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] withinAxis S H i j A) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro J H A hj near
  have d := RetainedLocalAxisBudget.spatial_bound q J hq
  exact minimum q y N S i j hq hS hl hr hj
    (le_trans (mul_le_mul_right (normSq (axisDisplacement S H i j)) (Common.mul_le_mul d d)) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalAxisReport
