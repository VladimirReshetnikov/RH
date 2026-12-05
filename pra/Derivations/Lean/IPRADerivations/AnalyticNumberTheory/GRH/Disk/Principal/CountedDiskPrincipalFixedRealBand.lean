import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.PrincipalRealChartBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.PrincipalRealChartCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedChartComparison

/-! The height-zero chart supplies a modulus-only near-real neighborhood
for every original principal contour and both prescribed Taylor stages. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFixedRealBand

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (against_source precision eligible_node_comparison raw_floor_from_source rawSample)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den norm_from_distance_same distance_symmetric)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product qadd_canonical)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (innerNumerator valueCap scheduled_distance)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap centered_vertex_three_eighths_gap)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open RetainedWideVertexAgreement (query_eq_vertex)

open CountedDiskPrincipalAllModuliRealBand (rawDenominator marginDenominator widthDenominator reserve)
open CountedDiskPrincipalSplitChart (source_value)
open GeneratedVertexNormSamples (principalValue)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw_positive (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (rawDenominator q) :=
  positive_product _ _ (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 3)) hq) hq) hq

private theorem eight_le_margin (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 8) (marginDenominator q) := by
  have cube := Common.mul_le_mul (Common.mul_le_mul hq hq) hq
  have x := mul_le_mul_left (num 16) cube
  exact le_trans (le_of_eq_add (d := num 8) (by ipra_ring))
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] num 16*(one*one*one) ≐ num 16)
      (by unfold marginDenominator; ipra_ring) x)

/-- The height-zero derivative only pays the selected real margin, so
a sharper real floor gives a wider band on every chart of that modulus. -/
theorem stored_with_floor (q J L a b u v R C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b)
    (hR : Γ ⊢[PRAAx] le one R)
    (c8 : Γ ⊢[PRAAx] le (num 8) C)
    (floorFits : Γ ⊢[PRAAx] le (num 4*R) C)
    (chartFits : Γ ⊢[PRAAx] le C (marginDenominator q))
    (raw : Γ ⊢[PRAAx] lower (rawSample q zero L a b zero (b*zero) b) one R)
    (band : Γ ⊢[PRAAx] le ((C*succ (valueCap q zero))*height u v) b) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredQuery J a b u v b))
      (num 3) (two*C) := by
  let D := C*succ (valueCap q zero)
  let Y := height u v
  let localZ := centeredQuery zero a b u v b
  let reportZ := centeredQuery J a b u v b
  let W := centeredVertex zero b zero a zero
  let k := succ (reportSplitStage q zero L)
  let k' := succ (reportSplitStage q J L)
  have hc := le_trans (Common.one_le_succ (num 7)) c8
  have dd : Γ ⊢[PRAAx] le C D := le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left C (Common.one_le_succ _))
  have hd := le_trans hc dd
  have y8 := le_trans (mul_le_mul_right Y (le_trans c8 dd)) band
  have y1 := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right Y hd)) band
  have hlocal := PrincipalRealChartCoordinates.coordinate_bounds zero a b u v hb (le_of_lt right) y1
  have hreport := PrincipalRealChartCoordinates.coordinate_bounds J a b u v hb (le_of_lt right) y1
  have cen := CountedDiskPrincipalUnityRealBand.center_with_budget q zero L a b R C
    hq hL hb half right hR hc
    (le_congr (by ipra_ring) (one_mul _).eqSymm floorFits)
    (le_trans (mul_le_mul_left two chartFits) (reserve q zero L hq)) raw
  have localFloor := CountedDiskPrincipalUnityRealBand.stored_with_budget q zero L a b localZ C hq hb half right
    (GaussianRationalMetric.qsub_canonical _ _) c8
    (distance_radius_mono localZ W Y b one D hb hd (le_congr (mul_comm _ _) (one_mul b).eqSymm band)
      (PrincipalRealChartCoordinates.vertical zero a b u v hb)) cen
  have c2 := positive_product (Γ := Γ) two C Common.one_le_two hc
  have c4 := positive_product (Γ := Γ) (num 4) C (Common.one_le_succ _) hc
  have cmp := PrincipalPrescribedChartComparison.prescribed q zero J L L a b u v b (num 4*C)
    hq hL hL hb hb half c4 hlocal.andE₁ hlocal.andE₂
    (PrincipalRealChartCoordinates.admitted zero a b u v hb half (le_of_lt right) y8)
    hreport.andE₁ hreport.andE₂ (PrincipalRealChartCoordinates.admitted J a b u v hb half (le_of_lt right) y8)
    (le_trans (mul_le_mul_left _ (mul_le_mul_left _ chartFits)) (PrincipalRealChartBudget.paid q zero L hq))
    (le_trans (mul_le_mul_left _ (mul_le_mul_left _ chartFits)) (PrincipalRealChartBudget.paid q J L hq))
  have transfer := GaussianRationalDistanceOrder.distance_congr (source_value q zero L localZ).eqSymm
    (source_value q J L reportZ).eqSymm (.eqRefl _) (.eqRefl _) cmp
  exact lower_after_error _ _ (num 3) one (two*C) (le_refl one) c2
    (lower_weaken _ (num 3+one) (two*C) two C c2 hc
      (le_of_eq_add (d := zero) (by ipra_ring)) localFloor)
    (distance_radius_mono _ _ two (num 4*C) one (two*C) c4 c2
      (le_of_eq_add (d := zero) (by ipra_ring)) transfer)

/-- The stored principal value in every chart is bounded away from zero
throughout the same modulus-only band. -/
theorem stored (q J L a b u v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b)
    (band : Γ ⊢[PRAAx] le (widthDenominator q zero*height u v) b) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredQuery J a b u v b))
      (num 3) (two*marginDenominator q) := by
  have ha := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hb half)) (.eqRefl (two*a)))
  exact stored_with_floor q J L a b u v (rawDenominator q) (marginDenominator q) hq hL hb half right
    (raw_positive q hq) (eight_le_margin q hq)
    (le_of_eq_add (d := zero) (by unfold rawDenominator marginDenominator; ipra_ring)) (le_refl _)
    (PrincipalRealAllModuliMargin.scheduled_lower q zero L a b zero (b*zero) hq ha right half (mul_zero b).eqSymm) band

/-- Sharper real margins transfer to the actual signed mesh nodes in the
wider height-zero band, with the original raw evaluator and clock. -/
theorem node_with_floor (q J L S H i j u R C : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hR : Γ ⊢[PRAAx] le one R)
    (c8 : Γ ⊢[PRAAx] le (num 8) C)
    (floorFits : Γ ⊢[PRAAx] le (num 4*R) C)
    (chartFits : Γ ⊢[PRAAx] le C (marginDenominator q)) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b (two*a)) → (Γ ⊢[PRAAx] lt a b) →
    (Γ ⊢[PRAAx] lower (rawSample q zero L a b zero (b*zero) b) one R) →
    (Γ ⊢[PRAAx] le ((C*succ (valueCap q zero))*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a meshNear left right raw band
  have read := CountedDiskPrincipalBoundaryCoordinates.chart_readback J S H j u hS hH hj hu
  have here := stored_with_floor q J L a b (imaginaryPositive z) (imaginaryNegative z) R C hq hL
    read.andE₁ left right hR c8 floorFits chartFits raw band
  let W := unit (meshExponent q J L+two)
  have c2 := positive_product (Γ := Γ) two C Common.one_le_two (le_trans (Common.one_le_succ (num 7)) c8)
  have fit : Γ ⊢[PRAAx] le (num 3*(two*C)) (num 3*W) := mul_le_mul_left (num 3) (le_trans (mul_le_mul_left two chartFits) (reserve q J L hq))
  exact raw_floor_from_source q J L _ _
    (lower_weaken _ (num 3) W (num 3) (two*C) (unit_positive _) c2 fit
      (lower_congr (evaluate_congr (.eqRefl _) read.andE₂.andE₂) (.eqRefl _) (.eqRefl _) here))
    (eligible_node_comparison q J L S H i j u hq hL hS hH hl hr hj hu meshNear)

/-- The actual signed raw query clears its original floor throughout
the modulus-only band, independently of the report height. -/
theorem node_floor (q J L S H i j u : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b (two*a)) → (Γ ⊢[PRAAx] lt a b) →
    (Γ ⊢[PRAAx] le (widthDenominator q zero*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a meshNear left right band
  have ha := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) left)) (.eqRefl (two*a)))
  exact node_with_floor q J L S H i j u (rawDenominator q) (marginDenominator q)
    hq hL hS hH hl hr hj hu (raw_positive q hq) (eight_le_margin q hq)
    (le_of_eq_add (d := zero) (by unfold rawDenominator marginDenominator; ipra_ring)) (le_refl _)
    meshNear left right
    (PrincipalRealAllModuliMargin.scheduled_lower q zero L a b zero (b*zero) hq ha right left (mul_zero b).eqSymm) band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFixedRealBand
