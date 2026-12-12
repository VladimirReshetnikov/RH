import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallOrdinateRawFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallCharacterExactWidth

/-! Read the fixed short raw observation at the signed coordinate of the
original Taylor query, using a height-one local chart. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateReport
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open PrincipalPoleOrdinateFloor (height)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (scheduled clock)
open RetainedLowOrdinateCoordinates (localRow row_bounds vertex_recenter)
open GeneratedExponentTables (count)
open SmallOrdinateRawFloor (realPrefix signed_raw_wide)
open PrincipalRightGridFormula (denominatorT firstT)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open RetainedReportVertexMinimum (minimumAt)
open RetainedAxisReportCollar (axisSelected)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open GeneratedVertexNormSamples (values_succ)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weaken_width (h S : PTm n)
    (paid : Γ ⊢[PRAAx] le (unit (num 94)*h) S) :
    Γ ⊢[PRAAx] le (unit (num 70)*h) S :=
  le_trans (mul_le_mul_right h (by ipra_pow_le)) paid

theorem stored_wide (m : ℕ) (real : realPrefix m) (mpos : 1≤m) (small : m≤12)
    (o J k S H i j : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num m)))
    (hk : Γ ⊢[PRAAx] le (clock (num 12)) k) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S))
    (band : Γ ⊢[PRAAx] le (unit (num 70)*height j (S*H)) S) :
    Γ ⊢[PRAAx] lower (scheduled (num m) o J k (centeredVertex J S H i j)) one (num 512) := by
  let q : PTm n := num m
  let s : PTm n := num 12
  let r : PTm n := num 36
  let W := unit (num 70 : PTm n)
  let d := height j (S*H)
  let j' := localRow S H one j
  have hq : Γ ⊢[PRAAx] le one q := Foundations.NumeralPrimes.num_le mpos
  have delta : Γ ⊢[PRAAx] le d (S * one) := by
    ipra_le! with [band, mul_le_mul_right d (unit_positive (num 70))] using [d]
  have lo : Γ ⊢[PRAAx] le (S * H) (j + S * one) := by
    ipra_le! with [Common.le_add_monus (S * H) j, delta] using [d, height]
  have hi : Γ ⊢[PRAAx] le j (S * H + S * one) := by
    ipra_le! with [Common.le_add_monus j (S * H), delta] using [d, height]
  ipra_rcases row_bounds S H one j lo hi as ⟨rEq, rBnd⟩
  have same : Γ ⊢[PRAAx] d ≐ height j' (S * one) := Foundations.GapDecision.zabs_congr
    (ZT.toZ_eq (show Γ ⊢[PRAAx] ZT.eq (⟨j, S * H⟩ : ZT n) (⟨j', S * one⟩ : ZT n) from rEq))
  let z := centeredVertex J S one i j'
  let X := scheduled q o J k z
  let data := RetainedTaylorEvaluationName.data q o J z
  let raw := RawCharacterGrowingWeightName.data q o i S j' (S * one) S one
  let A := ap2 RetainedTaylorEvaluationName.nameF s data
  let B := ap2 RawCharacterGrowingWeightName.nameF r raw
  have floor : Γ ⊢[PRAAx] lower B one (num 256) := signed_raw_wide m real mpos small o i S j' (S * one) S ho hS half hS
    (le_congr (congrMul (.eqRefl W) same) (.eqRefl _) band)
  have chart : Γ ⊢[PRAAx] le one (J + num 8) := by ipra_pos
  have ag := RetainedReportVertexAgreement.cross_agreement_at_vertex q o J S one i j' hq ho hS half right rBnd chart
  have cross := GaussianNameEquivalence.cross_at RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
    data raw s r ag
  have near : Γ ⊢[PRAAx] distanceBounded A B two (unit s) := by
    ipra_radius_mono cross with [mul_le_mul_left (unit s) (by ipra_pow_le : Γ ⊢[PRAAx] le (unit s) (unit r))]
  have src := RetainedCenterVertexCollar.vertex_source q o J S one i j' hq ho hS (by ipra_le! with [half])
    right rBnd chart
  have later : Γ ⊢[PRAAx] distanceBounded X A one (unit s) :=
    distance_congr (.eqRefl _) (RetainedTaylorEvaluationName.sample_at s q o J z).eqSymm (.eqRefl _) (.eqRefl _)
      (RetainedTaylorEvaluationName.later_observation s k q o J z src hk)
  have entire : Γ ⊢[PRAAx] distanceBounded B X (num 3) (unit s) := by ipra_metric_chain [near, later]
  have close : Γ ⊢[PRAAx] distanceBounded B X (one * one) (two * num 256) := by
    ipra_radius_mono entire with [show Γ ⊢[PRAAx] unit s ≐ num 4096 from pw_numeral 2 12]
  have actual := lower_after_relative_error B X one (num 256) one (by ipra_pos) (le_refl one) floor close
  have sameVertex : Γ ⊢[PRAAx] scheduled q o J k (centeredVertex J S H i j) ≐ X := by
    ipra_congr (scheduled (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl o, .eqRefl J, .eqRefl k, vertex_recenter J S H one i j j' hS rEq]
      using [RetainedTaylorEvaluationName.subst_scheduled]
  exact lower_congr sameVertex.eqSymm (.eqRefl _) (by ipra_ring) actual

theorem stored (m : ℕ) (real : realPrefix m) (mpos : 1≤m) (small : m≤12)
    (o J k S H i j : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num m)))
    (hk : Γ ⊢[PRAAx] le (clock (num 12)) k) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S))
    (band : Γ ⊢[PRAAx] le (unit (num 94)*height j (S*H)) S) :
    Γ ⊢[PRAAx] lower (scheduled (num m) o J k (centeredVertex J S H i j)) one (num 512) :=
  stored_wide m real mpos small o J k S H i j ho hk hS half right (weaken_width _ _ band)

theorem minimum_wide (m : ℕ) (real : realPrefix m) (mpos : 1≤m) (small : m≤12)
    (y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let q : PTm n := num m
    let J := reportJT q y
    let H := J+num 8
    (Γ ⊢[PRAAx] le (unit (num 70)*height j (S*H)) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro q J H band
  let L := reportLT N
  let k := prescribedStage q J L
  let z := centeredVertex J S H i j
  let o := axisSelected q J L S i j
  have hq : Γ ⊢[PRAAx] le one q := Foundations.NumeralPrimes.num_le mpos
  have enough := RetainedAxisReportPrecision.precision_pays_with_slack q y N (num 12) hq (by ipra_le!)
  have stage : Γ ⊢[PRAAx] le (num 12 + num 539) (precisionExponentT q L H) := by ipra_le! with [enough]
  have radius : Γ ⊢[PRAAx] le (num 8 * num 256 : PTm n) (unit (num 12)) := by
    ipra_le! with [show Γ ⊢[PRAAx] unit (num 12) ≐ num 4096 from pw_numeral 2 12]
  have paid := (RetainedReportRateFloor.counted_budget q J L (num 12) (num 256) radius stage).andE₁
  refine RetainedReportRateFloor.minimum_of_selected_floor q J L S i j (num 12) (num 256)
    (by ipra_pos) radius stage (.impI ?_)
  have live : lt zero (count q) :: Γ ⊢[PRAAx] lt o (count q) :=
    Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  exact lower_congr (values_succ q J k z o live).eqSymm (.eqRefl _) (by ipra_ring)
    (stored_wide m real mpos small o J k S H i j live paid.wk hS.wk half.wk right.wk band.wk)

theorem minimum (m : ℕ) (real : realPrefix m) (mpos : 1≤m) (small : m≤12)
    (y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let q : PTm n := num m
    let J := reportJT q y
    let H := J+num 8
    (Γ ⊢[PRAAx] le (unit (num 94)*height j (S*H)) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro q J H band
  exact minimum_wide m real mpos small y N S i j hS half right (weaken_width _ _ band)

theorem first_rows (m : ℕ) (real : realPrefix m) (mpos : 1≤m) (small : m≤12) (y N i j : PTm n) :
    let q : PTm n := num m
    let J := reportJT q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (firstT q L H D) i) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le (height j (S*H)) (unit (num 441))) → (Γ ⊢[PRAAx] minimumAt q J D S H i j) := by
  intro q J H L D S left right row
  have hq : Γ ⊢[PRAAx] le one q := Foundations.NumeralPrimes.num_le mpos
  have pos := PrincipalRightGridFormula.denominator_positive q L H D hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two * N)) (unit_positive _)
  exact minimum m real mpos small y N S i j pos (PrincipalRightGridFormula.denominator_le_of_active q L H D i left) right
    (le_trans (mul_le_mul_left (unit (num 94)) row)
      (le_congr (by ipra_pow_eq) (.eqRefl _) (SmallCharacterExactWidth.grid_budget q y N hq)))

theorem first_rows_wide (m : ℕ) (real : realPrefix m) (mpos : 1≤m) (small : m≤12) (y N i j : PTm n) :
    let q : PTm n := num m
    let J := reportJT q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (firstT q L H D) i) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le (height j (S*H)) (unit (num 465))) → (Γ ⊢[PRAAx] minimumAt q J D S H i j) := by
  intro q J H L D S left right row
  have hq : Γ ⊢[PRAAx] le one q := Foundations.NumeralPrimes.num_le mpos
  have pos := PrincipalRightGridFormula.denominator_positive q L H D hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two * N)) (unit_positive _)
  exact minimum_wide m real mpos small y N S i j pos
    (PrincipalRightGridFormula.denominator_le_of_active q L H D i left) right
    (le_trans (mul_le_mul_left (unit (num 70)) row)
      (le_congr (by ipra_pow_eq) (.eqRefl _) (SmallCharacterExactWidth.grid_budget q y N hq)))
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateReport
