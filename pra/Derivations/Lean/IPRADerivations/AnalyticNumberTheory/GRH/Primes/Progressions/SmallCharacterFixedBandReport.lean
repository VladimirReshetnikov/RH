import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedTwoResidueFixedBand
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallCharacterPeriods
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedLocalAxisBudget

/-! Moduli three, four and six have a common height-independent
near-real band at every active column of the two original reports. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterFixedBandReport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open GaussianRationalLowerBounds (lower_congr)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT)
open PrincipalPoleOrdinateFloor (height)
open RetainedNearRealAxisReport (width)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open RetainedReportVertexMinimum (minimumAt)
open TwoResidueCharacterAxis (periodLaw)
open RetainedAxisReportCollar (axisSelected)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open GeneratedVertexNormSamples (values_succ)
open GeneratedExponentTables (count)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem width_bound (q : PTm n) : Γ ⊢[PRAAx] le (width q zero) (unit (num 132)*succ q) := by
  have fit := (RetainedLocalAxisBudget.fixed_chart_caps (Γ := Γ) q).1
  have cap : Γ ⊢[PRAAx] le (RetainedEulerCenterReadback.lipschitz q zero) (unit (num 126)*succ q) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (pw_one _)) fit
  have scale : Γ ⊢[PRAAx] num 64*unit (num 126) ≐ unit (num 132) :=
    (congrMul (pw_numeral 2 6).eqSymm (.eqRefl _)).eqTrans
      ((pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
  exact le_congr (.eqRefl _) ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul scale (.eqRefl _))) (mul_le_mul_left (num 64) cap)

theorem small_width_bound (q : PTm n) (small : Γ ⊢[PRAAx] le (succ q) (num 8)) :
    Γ ⊢[PRAAx] le (width q zero) (unit (num 135)) := by
  have bound := le_trans (width_bound q) (mul_le_mul_left (unit (num 132)) small)
  have bits : Γ ⊢[PRAAx] unit (num 132)*num 8 ≐ unit (num 135) :=
    (congrMul (.eqRefl _) (pw_numeral 2 3).eqSymm).eqTrans
      ((pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
  exact le_congr (.eqRefl _) bits bound

theorem minimum (q r : ℕ) (period : periodLaw q r)
    (hq : Γ ⊢[PRAAx] le one (num q : PTm n)) (hr : Γ ⊢[PRAAx] le two (num r : PTm n))
    (y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) (half : Γ ⊢[PRAAx] le S (two*i))
    (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let Q : PTm n := num q
    let J := reportJT Q y
    let H := J+num 8
    let L := reportLT N
    (Γ ⊢[PRAAx] le (width Q zero*height j (S*H)) S) →
    (Γ ⊢[PRAAx] minimumAt Q J (resolutionT Q L H) S H i j) := by
  intro Q J H L band
  let s : PTm n := num 10
  let o := axisSelected Q J L S i j
  let k := prescribedStage Q J L
  let z := centeredVertex J S H i j
  have enough := RetainedAxisReportPrecision.precision_pays_with_slack Q y N s hq
    (le_of_eq_add (d := num 140) (by dsimp only [s]; ipra_ring))
  have stage : Γ ⊢[PRAAx] le (s+num 539) (precisionExponentT Q L H) := le_trans
    (le_of_eq_add (d := binaryLength (num 8*(two*RetainedNonrealAxisCenter.shift Q J J))) (by ipra_ring)) enough
  have radius : Γ ⊢[PRAAx] le (num 8*num 64 : PTm n) (unit s) :=
    le_congr (.eqRefl _) (pw_numeral 2 10).eqSymm (le_of_eq_add (d := num 512) (by ipra_ring))
  have paid := (RetainedReportRateFloor.counted_budget Q J L s (num 64) radius stage).andE₁
  apply RetainedReportRateFloor.minimum_of_selected_floor Q J L S i j s (num 64) (Common.one_le_succ (num 63)) radius stage
  refine .impI ?_
  let Δ := lt zero (count Q) :: Γ
  have live : Δ ⊢[PRAAx] lt o (count Q) := Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  have floor := RetainedTwoResidueFixedBand.stored q r period hq.wk hr.wk o J k S H i j live paid.wk hS.wk half.wk right.wk band.wk
  exact lower_congr (values_succ Q J k z o live).eqSymm (.eqRefl _) (by ipra_ring) floor

/-- The same dyadic width 2^(-135) applies to all three moduli,
irrespective of either report cutoff or the report height. -/
theorem common_band (q r : ℕ) (period : periodLaw q r)
    (hq : Γ ⊢[PRAAx] le one (num q : PTm n)) (hr : Γ ⊢[PRAAx] le two (num r : PTm n))
    (small : Γ ⊢[PRAAx] le (succ (num q) : PTm n) (num 8))
    (y N i j : PTm n) :
    let Q : PTm n := num q
    let J := reportJT Q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT Q L H
    let S := denominatorT Q L H D
    (Γ ⊢[PRAAx] le (firstT Q L H D) i) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le (unit (num 135)*height j (S*H)) S) → (Γ ⊢[PRAAx] minimumAt Q J D S H i j) := by
  intro Q J H L D S first right band
  have covers := le_trans (mul_le_mul_right (height j (S*H)) (small_width_bound Q small)) band
  have pos := PrincipalRightGridFormula.denominator_positive Q L H D hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (GaussianCoefficientNameBounds.unit_positive _)
  exact minimum q r period hq hr y N S i j pos (PrincipalRightGridFormula.denominator_le_of_active Q L H D i first) right covers

/-- On the original integer mesh, a displacement of up to 2^400
rows still belongs to the common near-real band. -/
theorem grid_budget (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT q L H
    Γ ⊢[PRAAx] le (unit (num 135)*unit (num 400)) (denominatorT q L H D) := by
  intro J H L D
  have precision := RetainedAxisReportPrecision.precision_pays_with_slack q y N zero hq (zero_le (num 150))
  have bits : Γ ⊢[PRAAx] le (num 135+num 400 : PTm n) (precisionExponentT q L H) :=
    le_trans (le_of_eq_add (d := binaryLength (num 8*(two*RetainedNonrealAxisCenter.shift q J J))+num 4)
      (by ipra_ring)) precision
  have sub : Γ ⊢[PRAAx] le (unit (num 135)*unit (num 400)) D :=
    le_congr (pw_add two (num 135) (num 400)) (.eqRefl _) (GaussianExponentialReference.unit_monotone (le_trans bits (le_succ_self _)))
  have scale : Γ ⊢[PRAAx] denominatorT q L H D ≐ D*denominatorT q L H one := by
    have factor (a b : PTm n) : Γ ⊢[PRAAx] (num 8*D*a)*b ≐ D*((num 8*one*a)*b) := by ipra_ring
    exact factor _ _
  have size := PrincipalRightGridFormula.denominator_positive q L H one hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (le_refl one)
  exact le_trans sub (le_congr (Common.mul_one_right D) scale.eqSymm (mul_le_mul_left D size))

theorem first_rows (q r : ℕ) (period : periodLaw q r)
    (hq : Γ ⊢[PRAAx] le one (num q : PTm n)) (hr : Γ ⊢[PRAAx] le two (num r : PTm n))
    (small : Γ ⊢[PRAAx] le (succ (num q) : PTm n) (num 8))
    (y N i j : PTm n) :
    let Q : PTm n := num q
    let J := reportJT Q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT Q L H
    let S := denominatorT Q L H D
    (Γ ⊢[PRAAx] le (firstT Q L H D) i) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le (height j (S*H)) (unit (num 400))) → (Γ ⊢[PRAAx] minimumAt Q J D S H i j) := by
  intro Q J H L D S first right row
  exact common_band q r period hq hr small y N i j first right
    (le_trans (mul_le_mul_left (unit (num 135)) row) (grid_budget Q y N hq))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterFixedBandReport
