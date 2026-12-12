import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrincipalCanonicalCostBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedNonrealReportCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedUniformReportCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedPrincipalSquareMargin
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! At the two original report scales the whole vertical line and a
common two-sided horizontal collar pass the retained logarithmic test.
The original stored precision pays both square-character branches. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOriginalUniformCollar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open GeneratedExponentTables (count)
open RetainedReportVertexMinimum (minimumAt slotScore)
open GeneratedVertexNormSamples (values)
open GeneratedCharacterSquareDecision (principalSquare square_cases witness)
open RetainedEulerCenterReadback (lipschitz)
open GaussianRationalLowerBounds (lower)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedAxisReportCollar (axisSelected)
open RetainedReportRateFloor (counted_budget_at_radius minimum_of_selected_floor)
open RetainedReportRadiusBudget (precisionPays binary_length_le_of_unit)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open CountedGridResolutionTerm (resolutionT)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalPoleOrdinateFloor (height)
open PrincipalCanonicalCostBound (retainedRate shiftFor)
open RetainedCenterVertexCollar (vertex_source stored_collar)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realDenominator (q J : PTm n) := num 4*q*lipschitz q J

def compactDenominator (q J : PTm n) :=
  let H := J+num 8
  shiftFor q (two*H) H (retainedRate q J) (lipschitz q J)

/-- The width is shared by every vertical index and every live
character at the given report modulus and chart. -/
def widthDenominator (q J : PTm n) :=
  maximum (two*retainedRate q J)
    (maximum (num 4*compactDenominator q J) (RetainedNonrealReportCollar.widthDenominator q J))

def widthDenominatorFor (direct : Bool) (q J : PTm n) :=
  maximum (two*retainedRate q J)
    (maximum (num 4*compactDenominator q J) (RetainedNonrealReportCollar.widthDenominatorFor direct q J))

theorem selected_minimum (q J L S i j E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (budget : Γ ⊢[PRAAx] precisionPays q J L (two*E)) :
    let o := axisSelected q J L S i j
    let s := binaryLength (num 8*(two*E))
    let k := prescribedStage q J L
    let z := centeredVertex J S (J+num 8) i j
    let Δ := lt zero (count q) :: Γ
    ((Δ ⊢[PRAAx] lt o (count q)) → (Δ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k) →
      (Δ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s)) →
      (Δ ⊢[PRAAx] lower (entry (values q J k z) (succ o)) (lipschitz q J) (num 4*E))) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j) := by
  intro o s k z Δ produce
  let B := two*E
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos using [B]
  have hlip : Γ ⊢[PRAAx] le one (lipschitz q J) := by ipra_pos using [lipschitz]
  have hs : Γ ⊢[PRAAx] le (num 8*B) (unit s) := (binary_length_correct (Γ := Γ) (num 8*B)).andE₁
  have hk := (counted_budget_at_radius q J L B budget).andE₁
  have pay : Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s) := by ipra_le! with [hs, hlip] using [B, s]
  apply minimum_of_selected_floor q J L S i j s B hB hs budget
  refine .impI ?_
  have live : Δ ⊢[PRAAx] lt o (count q) :=
    Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec slotScore _ _)
  exact PrincipalRawPoleSample.lower_weaken (entry (values q J k z) (succ o)) one (two*B)
    (lipschitz q J) (num 4*E) (by ipra_pos [hB.wk]) (by ipra_pos [hE.wk])
    (by ipra_le! with [hlip.wk] using [B]) (produce live hk.wk pay.wk)

private theorem real_axis (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let R := retainedRate q J
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] principalSquare q (axisSelected q J L S i j)) →
    (Γ ⊢[PRAAx] le (two*R*height i S) S) → (Γ ⊢[PRAAx] le (R*height (two*j) (S*(two*H))) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j) := by
  intro J L H R hj square horiz ord
  let A := realDenominator q J
  let o := axisSelected q J L S i j
  let s := binaryLength (num 8*(two*A))
  let t := maximum s (RetainedRealAxisCenter.centerClock q)
  let k := prescribedStage q J L
  let z := centeredVertex J one zero one zero
  let w := centeredVertex J S H i j
  let Δ := lt zero (count q) :: Γ
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos using [A, realDenominator, lipschitz]
  have h4 : Γ ⊢[PRAAx] le one (num 4*A) := by ipra_pos
  have e : Γ ⊢[PRAAx] R ≐ num 4*A := by dsimp only [R,A,realDenominator,retainedRate]; ipra_ring
  have circle := RetainedReportCollarGeometry.within_axis_of_strip S H i j R horiz ord
  have near : Γ ⊢[PRAAx] RetainedAxisGridDistance.withinAxis S H i j (num 4*A) :=
    le_congr (congrMul (congrMul e e) (.eqRefl _)) (.eqRefl _) circle
  have mono := mul_le_mul_left (num 8) (mul_le_mul_left two (RetainedAxisCenter.denominator_ge (Γ := Γ) q J))
  have bits := binary_length_le_of_unit _ _ (le_trans mono (binary_length_correct _).andE₁)
  have budget : Γ ⊢[PRAAx] precisionPays q J L (two*A) :=
    le_trans (add_le_add_right (num 539) bits) (RetainedAxisReportPrecision.precision_pays q y N hq)
  apply selected_minimum q J L S i j A hA budget
  intro live hk pay
  have center := RetainedRealAxisCenter.center_lower q o J t (Common.pos_of_one_le hq.wk) live square.wk (maximum_right _ _)
  have scaled : Δ ⊢[PRAAx] lower (ap2 RetainedTaylorEvaluationName.nameF t (RetainedRealAxisCenter.centerData q o J))
    (lipschitz q J) A :=
    PrincipalRawPoleSample.lower_weaken _ _ _ _ _ hA.wk (by ipra_pos [hq.wk])
      (by ipra_le! using [A, realDenominator]) center
  have aSource := vertex_source q o J one zero one zero hq.wk live (le_refl _)
    (by ipra_le!) (by ipra_le!) (zero_le _) (zero_le _)
  have bSource := vertex_source q o J S H i j hq.wk live hS.wk hl.wk hr.wk hj.wk (le_refl _)
  exact stored_collar q o J z w A s t k aSource bSource hA.wk (maximum_left _ _) hk pay
    (RetainedAxisGridDistance.distance_to_axis J S H i j (num 4*A) hS.wk h4.wk near.wk) scaled

private theorem real_off_axis (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let R := retainedRate q J
    let E := compactDenominator q J
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] principalSquare q (axisSelected q J L S i j)) →
    (Γ ⊢[PRAAx] le (num 4*E*height i S) S) → (Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*H)))) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j) := by
  intro J L H R E hj square horiz ord
  let o := axisSelected q J L S i j
  let s := binaryLength (num 8*(two*E))
  let k := prescribedStage q J L
  let c := RetainedPrincipalSquareMargin.clock true q o J (two*H) S H j R
  let t := maximum s c
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hR : Γ ⊢[PRAAx] le one R := by ipra_pos using [R, retainedRate, lipschitz]
  apply selected_minimum q J L S i j E hE (PrincipalCanonicalCostBound.retained_precision q y N hq)
  intro live hk pay
  have margin := RetainedPrincipalSquareMargin.center_lower_with true t q o J (two*H) S H j R hq.wk live square.wk hS.wk
    hj.wk (le_refl _) (le_add_right _ _) hR.wk ord.wk (maximum_right _ _)
  exact RetainedHorizontalVertexDistance.stored_vertex q o J S H i j E s t k hq.wk live hS.wk hl.wk hr.wk hj.wk
    (le_refl _) hE.wk (maximum_left _ _) hk pay horiz.wk margin

/-- Every original vertical coordinate passes in the same two-sided
collar at the actual report precision. No supplemental length, radius,
branch or nonzero-height hypothesis is needed. -/
theorem minimum_with (direct : Bool) (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le (widthDenominatorFor direct q J*height i S) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j) := by
  intro J L H hj horiz
  let R := retainedRate q J
  let E := compactDenominator q J
  let D := RetainedNonrealReportCollar.widthDenominatorFor direct q J
  let x := height i S
  let ht := height (two*j) (S*(two*H))
  let o := axisSelected q J L S i j
  have axis : Γ ⊢[PRAAx] le (two*R*x) S := le_trans (mul_le_mul_right x (maximum_left _ _)) horiz
  have band : Γ ⊢[PRAAx] le (num 4*E*x) S := le_trans (mul_le_mul_right x
    (le_trans (maximum_left _ D) (maximum_right _ _))) horiz
  have nonreal : Γ ⊢[PRAAx] le (D*x) S := le_trans (mul_le_mul_right x
    (le_trans (maximum_right (num 4*E) D) (maximum_right _ _))) horiz
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  ipra_rcases RetainedUniformReportCollar.chart_of_quarter_width S i
    (by ipra_le! with [hE, band] using [E, x]) as ⟨c1, c2⟩
  ipra_rcases square_cases q o as hsq | hchr with *
  · ipra_rcases lt_or_le (R*ht) S as hlt | hle with *
    · exact real_axis q y N S i j hq hS c1 c2 hj hsq axis (le_of_lt hlt)
    · exact real_off_axis q y N S i j hq hS c1 c2 hj hsq band hle
  · exact RetainedNonrealReportCollar.minimum_with direct q J L S i j (witness q o) hq hS c1 c2 hj
      nonreal (RetainedNonrealReportCollar.precision_for direct q y N hq) (.impI hchr.wk)

theorem minimum (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le (widthDenominator q J*height i S) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j) :=
  minimum_with false q y N S i j hq hS

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOriginalUniformCollar
