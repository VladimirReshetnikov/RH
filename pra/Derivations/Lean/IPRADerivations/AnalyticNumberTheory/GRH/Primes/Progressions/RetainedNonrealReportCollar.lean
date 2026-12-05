import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedDoubledChartBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedHorizontalVertexDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedAxisReportCollar

/-! At every original counted report input the mesh precision pays the
nonprincipal-square center directly, at all ordinates. Only the original
selected square branch and the horizontal width need to be tested. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonrealReportCollar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values)
open GeneratedCharacterSquare (squareSourceDigit)
open GeneratedCharacterSquareDecision (witness principalSquare square_cases)
open RetainedEulerCenterReadback (stepDen lipschitz)
open RetainedNonrealOrdinateCenter (centerClock center_lower)
open RetainedReportVertexMinimum (minimumAt slotScore)
open RetainedAxisReportCollar (axisSelected)
open RetainedOffAxisReportCollar (doubledChart)
open RetainedReportRateFloor (counted_budget_at_radius minimum_of_selected_floor)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit)
open QuadraticRightBoxGrid (centeredVertex)
open PrincipalPoleOrdinateFloor (height)
open OneSidedReportScaleTerms (reportJT reportLT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def widthDenominator (q J : PTm n) := num 4*stepDen q J (doubledChart J)

/-- The actual Horner value at the selected live character has the
desired floor throughout the nonprincipal-square collar. -/
theorem minimum (q J L S i j r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8))))
    (near : Γ ⊢[PRAAx] le (widthDenominator q J*height i S) S)
    (budget : Γ ⊢[PRAAx] RetainedReportRadiusBudget.precisionPays q J L (two*stepDen q J (doubledChart J)))
    (square : Γ ⊢[PRAAx] lt zero (count q) ⟶
      lt r q ⋏ lt one (squareSourceDigit q (axisSelected q J L S i j) r)) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let H := J+num 8
  let J' := doubledChart J
  let o := axisSelected q J L S i j
  let E := stepDen q J J'
  let B := two*E
  let s := binaryLength (num 8*B)
  let k := prescribedStage q J L
  let z := centeredVertex J S H i j
  let t := maximum s (centerClock q o J J' S H j)
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le (Common.one_le_succ _) _
  have hB := positive_product _ _ Common.one_le_two hE
  have hs := (binary_length_correct (Γ := Γ) (num 8*B)).andE₁
  have hk := (counted_budget_at_radius q J L B budget).andE₁
  have pay : Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s) :=
    le_trans (le_of_eq_add (d := num 10*E) (by dsimp only [B]; ipra_ring))
      (le_trans hs (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit s) (le_add_right one _))))
  have cover : Γ ⊢[PRAAx] le (two*H) (J'+num 8) :=
    le_of_eq_add (d := zero) (by dsimp only [J',doubledChart,H]; ipra_ring)
  apply minimum_of_selected_floor q J L S i j s B hB hs budget
  refine .impI ?_
  let Δ := lt zero (count q) :: Γ
  have live : Δ ⊢[PRAAx] lt o (count q) :=
    Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec slotScore _ _)
  have chr := square.wk.impE (Prf.hyp0 (Γ := Γ) (φ := lt zero (count q)))
  have margin := center_lower t q o r J J' S H j hq.wk live chr.andE₁ chr.andE₂ hS.wk hj.wk
    (le_refl _) cover.wk (maximum_right _ _)
  have value := RetainedHorizontalVertexDistance.stored_vertex q o J S H i j E s t k hq.wk live hS.wk
    hl.wk hr.wk hj.wk (le_refl _) hE.wk (maximum_left _ _) hk.wk pay.wk near.wk margin
  have h4 : Δ ⊢[PRAAx] le one (num 4*E) := positive_product _ _ (Common.one_le_succ (num 3)) hE.wk
  have want : Δ ⊢[PRAAx] le (one*(num 4*E)) (lipschitz q J*(two*B)) :=
    le_congr (by dsimp only [B]; ipra_ring) (.eqRefl _) (mul_le_mul_right (two*B) (le_add_right one _))
  exact PrincipalRawPoleSample.lower_weaken (entry (values q J k z) (succ o)) one (two*B)
    (lipschitz q J) (num 4*E) (positive_product _ _ Common.one_le_two hB.wk) h4 want value

/-- The residual has no ordinate or precision condition. -/
def outside (q J L S i j : PTm n) : Fm PTm n :=
  lt S (widthDenominator q J*height i S) ⋎ principalSquare q (axisSelected q J L S i j)

/-- At the actual report scales a vertex needs only the original
remaining test when the selected square is principal or the horizontal
coordinate lies beyond the certified collar. -/
theorem original_minimum (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let L := reportLT N
    let T := minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j
    (Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) → (Γ ⊢[PRAAx] outside q J L S i j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  intro J L T hj other
  let o := axisSelected q J L S i j
  let r := witness q o
  let X := widthDenominator q J*height i S
  let Δ := le X S :: Γ
  have budget := RetainedDoubledChartBudget.original_precision q y N hq
  refine (lt_or_le S X).orE (other.wk.impE (.orI₁ Prf.hyp0)) ?_
  refine (square_cases (Γ := Δ) q o).orE (other.wk.wk.impE (.orI₂ Prf.hyp0)) ?_
  let Θ := (lt r q ⋏ lt one (squareSourceDigit q o r)) :: Δ
  have chr : Θ ⊢[PRAAx] lt r q ⋏ lt one (squareSourceDigit q o r) := Prf.hyp0
  exact minimum q J L S i j r hq.wk.wk hS.wk.wk hl.wk.wk hr.wk.wk hj.wk.wk
    (Prf.hyp0 (Γ := Γ) (φ := le X S)).wk budget.wk.wk (.impI chr.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonrealReportCollar
