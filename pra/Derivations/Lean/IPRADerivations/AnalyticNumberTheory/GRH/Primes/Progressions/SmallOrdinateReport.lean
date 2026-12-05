import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallOrdinateRawFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallCharacterExactWidth

/-! Read the fixed short raw observation at the signed coordinate of the
original Taylor query, using a height-one local chart. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateReport
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open PrincipalPoleOrdinateFloor (height)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (scheduled clock)
open RetainedLowOrdinateCoordinates (localRow row_bounds vertex_recenter)
open GeneratedExponentTables (count)
open SmallOrdinateRawFloor (realPrefix signed_raw_wide)
open GaussianRootSchedule (binaryLength)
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
  le_trans (mul_le_mul_right h
    (unit_monotone (Foundations.NumeralPrimes.num_le (a := 70) (b := 94) (by decide)))) paid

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
  have delta : Γ ⊢[PRAAx] le d (S*one) := le_congr (one_mul _) (Common.mul_one_right S).eqSymm
    (le_trans (mul_le_mul_right d (unit_positive (num 70))) band)
  have lo := le_trans (Common.le_add_monus (S*H) j) (add_le_add_left j (le_trans (le_add_left _ _) delta))
  have hi := le_trans (Common.le_add_monus j (S*H)) (add_le_add_left (S*H) (le_trans (le_add_right _ _) delta))
  have rows := row_bounds S H one j lo hi
  have same : Γ ⊢[PRAAx] d ≐ height j' (S*one) := Foundations.GapDecision.zabs_congr
    (ZT.toZ_eq (show Γ ⊢[PRAAx] ZT.eq (⟨j,S*H⟩ : ZT n) (⟨j',S*one⟩ : ZT n) from rows.andE₁))
  let z := centeredVertex J S one i j'
  let X := scheduled q o J k z
  let data := RetainedTaylorEvaluationName.data q o J z
  let raw := RawCharacterGrowingWeightName.data q o i S j' (S*one) S one
  let A := ap2 RetainedTaylorEvaluationName.nameF s data
  let B := ap2 RawCharacterGrowingWeightName.nameF r raw
  have floor : Γ ⊢[PRAAx] lower B one (num 256) := signed_raw_wide m real mpos small o i S j' (S*one) S ho hS half hS
    (le_congr (congrMul (.eqRefl W) same) (.eqRefl _) band)
  have chart : Γ ⊢[PRAAx] le one (J+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have ag := RetainedReportVertexAgreement.cross_agreement_at_vertex q o J S one i j' hq ho hS half right rows.andE₂ chart
  have cross := GaussianNameEquivalence.cross_at RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
    data raw s r ag
  have u := unit_positive (Γ := Γ) s
  have v := unit_positive (Γ := Γ) r
  have fit : Γ ⊢[PRAAx] le ((unit s+unit r)*unit s) (two*(unit s*unit r)) := by
    have h := mul_le_mul_left (unit s) (unit_monotone (Γ := Γ) (Foundations.NumeralPrimes.num_le (a := 12) (b := 36) (by decide)))
    ipra_le sl h
  have near : Γ ⊢[PRAAx] distanceBounded A B two (unit s) :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ u v) u fit cross
  have hl : Γ ⊢[PRAAx] le S (num 32*i) := by ipra_le sl half + 30*sl (zero_le i)
  have src := RetainedCenterVertexCollar.vertex_source q o J S one i j' hq ho hS hl right rows.andE₂ chart
  have later : Γ ⊢[PRAAx] distanceBounded X A one (unit s) :=
    distance_congr (.eqRefl _) (RetainedTaylorEvaluationName.sample_at s q o J z).eqSymm (.eqRefl _) (.eqRefl _)
      (RetainedTaylorEvaluationName.later_observation s k q o J z src hk)
  have entire := distance_triangle_same B A X two one (unit s) u (distance_symmetric _ _ _ _ u near)
    (distance_symmetric _ _ _ _ u later)
  have denom := positive_product (Γ := Γ) two (num 256) Common.one_le_two (Common.one_le_succ (num 255))
  have room : Γ ⊢[PRAAx] le ((two+one)*(two*num 256)) ((one*one)*unit s) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl (one*one)) (pw_numeral 2 12)).eqSymm
      (le_of_eq_add (d := num 2560) (by ipra_ring))
  have actual := lower_after_relative_error B X one (num 256) one (Common.one_le_succ (num 255)) (le_refl one)
    floor (distance_radius_mono _ _ _ _ _ _ u denom room entire)
  have sameVertex : Γ ⊢[PRAAx] scheduled q o J k (centeredVertex J S H i j) ≐ X := by
    ipra_congr (scheduled (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,.eqRefl o,.eqRefl J,.eqRefl k,vertex_recenter J S H one i j j' hS rows.andE₁]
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
  have enough := RetainedAxisReportPrecision.precision_pays_with_slack q y N (num 12) hq
    (Foundations.NumeralPrimes.num_le (by decide))
  have stage : Γ ⊢[PRAAx] le (num 12+num 539) (precisionExponentT q L H) := le_trans
    (le_of_eq_add (d := binaryLength (num 8*(two*RetainedNonrealAxisCenter.shift q J J))) (by ipra_ring)) enough
  have radius : Γ ⊢[PRAAx] le (num 8*num 256 : PTm n) (unit (num 12)) :=
    le_congr (.eqRefl _) (pw_numeral 2 12).eqSymm (le_of_eq_add (d := num 2048) (by ipra_ring))
  have paid := (RetainedReportRateFloor.counted_budget q J L (num 12) (num 256) radius stage).andE₁
  apply RetainedReportRateFloor.minimum_of_selected_floor q J L S i j (num 12) (num 256)
    (Common.one_le_succ (num 255)) radius stage
  refine .impI ?_
  let Δ := lt zero (count q) :: Γ
  have live : Δ ⊢[PRAAx] lt o (count q) := Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  have result := stored_wide m real mpos small o J k S H i j live paid.wk hS.wk half.wk right.wk band.wk
  exact lower_congr (values_succ q J k z o live).eqSymm (.eqRefl _) (by ipra_ring) result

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
  have e : Γ ⊢[PRAAx] unit (num 94)*unit (num 441) ≐ unit (num 127)*unit (num 408) :=
    (pw_add two _ _).eqSymm.eqTrans ((congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two _ _))
  have budget := le_congr e.eqSymm (.eqRefl _) (SmallCharacterExactWidth.grid_budget q y N hq)
  have pos := PrincipalRightGridFormula.denominator_positive q L H D hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (unit_positive _)
  exact minimum m real mpos small y N S i j pos (PrincipalRightGridFormula.denominator_le_of_active q L H D i left) right
    (le_trans (mul_le_mul_left (unit (num 94)) row) budget)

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
  have e : Γ ⊢[PRAAx] unit (num 70)*unit (num 465) ≐ unit (num 127)*unit (num 408) :=
    (pw_add two _ _).eqSymm.eqTrans ((congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two _ _))
  have budget := le_congr e.eqSymm (.eqRefl _) (SmallCharacterExactWidth.grid_budget q y N hq)
  have pos := PrincipalRightGridFormula.denominator_positive q L H D hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (unit_positive _)
  exact minimum_wide m real mpos small y N S i j pos (PrincipalRightGridFormula.denominator_le_of_active q L H D i left) right
    (le_trans (mul_le_mul_left (unit (num 70)) row) budget)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateReport
