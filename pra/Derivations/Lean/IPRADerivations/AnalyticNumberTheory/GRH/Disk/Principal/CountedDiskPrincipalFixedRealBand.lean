import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.PrincipalRealChartBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.PrincipalRealChartCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedChartComparison
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The height-zero chart supplies a modulus-only near-real neighborhood
for every original principal contour and both prescribed Taylor stages. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFixedRealBand

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (eligible_node_comparison raw_floor_from_source rawSample)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (evaluate)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalTranslation (evaluate_congr)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (valueCap)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)

open CountedDiskPrincipalAllModuliRealBand (rawDenominator marginDenominator widthDenominator reserve)
open CountedDiskPrincipalSplitChart (source_value)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw_positive (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (rawDenominator q) := by ipra_pos using [rawDenominator]

private theorem eight_le_margin (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 8) (marginDenominator q) := by
  have hq3 : Γ ⊢[PRAAx] le one (q*q*q) := by ipra_pos
  ipra_le! using [marginDenominator]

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
  have hc : Γ ⊢[PRAAx] le one C := by ipra_le!
  have dd : Γ ⊢[PRAAx] le C D := by ipra_le! using [D]
  have hd := le_trans hc dd
  have y8 := le_trans (mul_le_mul_right Y (le_trans c8 dd)) band
  have y1 := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right Y hd)) band
  ipra_rcases PrincipalRealChartCoordinates.coordinate_bounds zero a b u v hb (le_of_lt right) y1 as ⟨hloc1, hloc2⟩
  ipra_rcases PrincipalRealChartCoordinates.coordinate_bounds J a b u v hb (le_of_lt right) y1 as ⟨hrep1, hrep2⟩
  have cen := CountedDiskPrincipalUnityRealBand.center_with_budget q zero L a b R C
    hq hL hb half right hR hc (by ipra_le!)
    (le_trans (mul_le_mul_left two chartFits) (reserve q zero L hq)) raw
  have localFloor := CountedDiskPrincipalUnityRealBand.stored_with_budget q zero L a b localZ C hq hb half right
    (GaussianRationalMetric.qsub_canonical _ _) c8
    (distance_radius_mono localZ W Y b one D hb hd (by ipra_le! using [D, Y])
      (PrincipalRealChartCoordinates.vertical zero a b u v hb)) cen
  have c2 : Γ ⊢[PRAAx] le one (two*C) := by ipra_pos
  have c4 : Γ ⊢[PRAAx] le one (num 4*C) := by ipra_pos
  have cmp := PrincipalPrescribedChartComparison.prescribed q zero J L L a b u v b (num 4*C)
    hq hL hL hb hb half c4 hloc1 hloc2
    (PrincipalRealChartCoordinates.admitted zero a b u v hb half (le_of_lt right) y8)
    hrep1 hrep2 (PrincipalRealChartCoordinates.admitted J a b u v hb half (le_of_lt right) y8)
    (le_trans (mul_le_mul_left _ (mul_le_mul_left _ chartFits)) (PrincipalRealChartBudget.paid q zero L hq))
    (le_trans (mul_le_mul_left _ (mul_le_mul_left _ chartFits)) (PrincipalRealChartBudget.paid q J L hq))
  have transfer := GaussianRationalDistanceOrder.distance_congr (source_value q zero L localZ).eqSymm
    (source_value q J L reportZ).eqSymm (.eqRefl _) (.eqRefl _) cmp
  exact lower_after_error _ _ (num 3) one (two*C) (le_refl one) c2
    (lower_weaken _ (num 3+one) (two*C) two C c2 hc (by ipra_le!) localFloor)
    (distance_radius_mono _ _ two (num 4*C) one (two*C) c4 c2 (by ipra_le!) transfer)

/-- The stored principal value in every chart is bounded away from zero
throughout the same modulus-only band. -/
theorem stored (q J L a b u v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b)
    (band : Γ ⊢[PRAAx] le (widthDenominator q zero*height u v) b) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredQuery J a b u v b))
      (num 3) (two*marginDenominator q) := by
  have ha : Γ ⊢[PRAAx] le one a := by ipra_pos [le_trans hb half]
  exact stored_with_floor q J L a b u v (rawDenominator q) (marginDenominator q) hq hL hb half right
    (raw_positive q hq) (eight_le_margin q hq)
    (by ipra_le! using [rawDenominator, marginDenominator]) (le_refl _)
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
  ipra_rcases CountedDiskPrincipalBoundaryCoordinates.chart_readback J S H j u hS hH hj hu as ⟨hb, _, hread⟩
  have here := stored_with_floor q J L a b (imaginaryPositive z) (imaginaryNegative z) R C hq hL
    hb left right hR c8 floorFits chartFits raw band
  let W := unit (meshExponent q J L+two)
  have hc : Γ ⊢[PRAAx] le one C := by ipra_le!
  exact raw_floor_from_source q J L _ _
    (lower_weaken _ (num 3) W (num 3) (two*C) (unit_positive _) (by ipra_pos)
      (mul_le_mul_left (num 3) (le_trans (mul_le_mul_left two chartFits) (reserve q J L hq)))
      (lower_congr (evaluate_congr (.eqRefl _) hread) (.eqRefl _) (.eqRefl _) here))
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
  have ha : Γ ⊢[PRAAx] le one a := by ipra_pos [raw_den_positive z]
  exact node_with_floor q J L S H i j u (rawDenominator q) (marginDenominator q)
    hq hL hS hH hl hr hj hu (raw_positive q hq) (eight_le_margin q hq)
    (by ipra_le! using [rawDenominator, marginDenominator]) (le_refl _)
    meshNear left right
    (PrincipalRealAllModuliMargin.scheduled_lower q zero L a b zero (b*zero) hq ha right left (mul_zero b).eqSymm) band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFixedRealBand
