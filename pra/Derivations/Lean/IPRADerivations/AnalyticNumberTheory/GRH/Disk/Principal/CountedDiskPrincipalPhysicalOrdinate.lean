import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalOrdinateBand
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPhysicalCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUniformPole

/-! A vertical strip for the principal comparator on the entire moving
report contour. Each node uses its own imaginary coordinate. Near zero
the uniform pole collar covers the same strip. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPhysicalOrdinate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (positive_product qadd_canonical)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalL1 (raw_den_positive rawDen)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (eligible_node_comparison raw_floor_from_source)
open CountedDiskPrincipalOrdinateBand (width rate stored_lower_extended original_payment)
open CountedDiskPrincipalPhysicalCoordinates (row row_coordinates chart_height horizontal_distance)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open PrincipalPoleOrdinateFloor (height)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedAxisGridDistance (axisDisplacement distance_to_axis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stripDenominator (q J H : PTm n) :=
  width q J (H+num 4) (rate q J) + rate q J

private theorem axis_at_row (J b H j R : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hR : Γ ⊢[PRAAx] le one R)
    (small : Γ ⊢[PRAAx] le (R*height j (b*H)) b) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J b H b j) (centeredVertex J one zero one zero) one R := by
  have norm : Γ ⊢[PRAAx] normSq (axisDisplacement b H b j) ≐ height j (b*H)*height j (b*H) := by
    apply deriveNat
    dsimp only [axisDisplacement,height]
    rw [normSq_code (Γ := Γ),zabs_sq (⟨j,b*H⟩ : ZT n)]
    dsimp only [ZT.toZ]
    ring
  apply distance_to_axis J b H b j R hb hR
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (R*height j (b*H))*(R*height j (b*H)) ≐
    (R*R)*(height j (b*H)*height j (b*H))).eqTrans (congrMul (.eqRefl _) norm.eqSymm)) (.eqRefl _)
    (Common.mul_le_mul small small)

/-- At its original signed mesh comparison every sample close enough to
the vertical line through one attains the raw comparator floor. The
integer budget is uniform in the original ordinate and mesh denominator. -/
theorem node_floor (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    let E := denominator q J (H+num 4) (rate q J)
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*E) (unit (prescribedStage q J L))) →
    (Γ ⊢[PRAAx] le (stripDenominator q J H*height a b) b) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a E meshNear pay strip
  let R := rate q J
  let T := H+num 4
  let X := height a b
  let tp := imaginaryPositive z
  let tn := imaginaryNegative z
  let Y := height tp tn
  let v := row b T tp tn
  let w := centeredVertex J b T b v
  let D := width q J T R
  let P := centeredVertex J one zero one zero
  let C := CountedDiskPrincipalUniformPole.denominator q J
  have hb := raw_den_positive (Γ := Γ) z
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hC : Γ ⊢[PRAAx] le one C := positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hq) (Common.one_le_succ _)
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hq) (Common.one_le_succ _)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hE) (Common.one_le_succ _)
  have bound := chart_height J S H j u hS hH hj hu
  have rowData := row_coordinates b T tp tn bound
  have dist := horizontal_distance J T z (chart_query_radius J S H j u hS hH hj hu) bound
  have hxR : Γ ⊢[PRAAx] le (X*R) (one*b) := le_congr (mul_comm _ _) (one_mul b).eqSymm
    (le_trans (mul_le_mul_right X (le_add_left R D)) strip)
  have hxD : Γ ⊢[PRAAx] le (X*D) (one*b) := le_congr (mul_comm _ _) (one_mul b).eqSymm
    (le_trans (mul_le_mul_right X (le_add_right D R)) strip)
  have nearW := distance_radius_mono z w X b one D hb hD hxD dist
  have wide : Γ ⊢[PRAAx] le T (J+num 12) := by dsimp only [T]; ipra_le sl hH
  refine (le_total (R*Y) b).orE ?_ ?_
  · have ysmall := le_congr (Γ := le (R*Y) b :: Γ) (congrMul (.eqRefl R) rowData.andE₂.andE₂.eqSymm.wk) (.eqRefl b) Prf.hyp0
    have vertical := axis_at_row J b T v R hb.wk hR.wk ysmall
    have horizontal := distance_radius_mono (Γ := le (R*Y) b :: Γ) z w X b one R hb.wk hR.wk hxR.wk dist.wk
    have near := distance_radius_mono z P (one+one) R one C hR.wk hC.wk
      (le_of_eq_add (d := zero) (by dsimp only [R,C,rate,CountedDiskPrincipalUniformPole.denominator]; ipra_ring))
      (distance_triangle_same z w P one one R hR.wk horizontal vertical)
    refine (CountedDiskPrincipalUniformPole.node_floor_or_outside q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk meshNear.wk).orE Prf.hyp0 ?_
    exact not_succ_le_self _ _ (le_trans Prf.hyp0 near.wk)
  · have far := le_congr (Γ := le b (R*Y) :: Γ) (.eqRefl b) (congrMul (.eqRefl R) rowData.andE₂.andE₂.eqSymm.wk) Prf.hyp0
    have floor := stored_lower_extended q J L b T v R z hq.wk hL.wk hb.wk hR.wk rowData.andE₁.wk wide.wk far pay.wk
      (qadd_canonical _ _) nearW.wk
    let U := unit (meshExponent q J L+two)
    have fit := original_payment q J L T R hq pay
    exact raw_floor_from_source q J L _ _
      (lower_weaken _ (num 3) U (num 3) E (unit_positive _) hE.wk (mul_le_mul_left (num 3) fit.wk) floor)
      (eligible_node_comparison q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk meshNear.wk)

/-- The original stored precision and the physical horizontal numerator
are the only comparisons in this remaining-strip predicate. -/
def outsideStrip (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let E := denominator q J (H+num 4) (rate q J)
  lt (unit (prescribedStage q J L)) (PrincipalPrescribedCofinalComparison.cost q J*E) ⋎
    lt b (stripDenominator q J H*height a b)

theorem floor_or_outside (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsideStrip q J L S H j u) := by
  intro M B meshNear
  let E := denominator q J (H+num 4) (rate q J)
  let z := chartPoint (vertexCenter J S H j) u
  let b := rawDen z
  let a := realNumerator (anchor J) z
  refine (lt_or_le (unit (prescribedStage q J L)) (PrincipalPrescribedCofinalComparison.cost q J*E)).orE
    (.orI₂ (.orI₁ Prf.hyp0)) ?_
  refine (lt_or_le b (stripDenominator q J H*height a b)).orE (.orI₂ (.orI₂ Prf.hyp0)) ?_
  exact .orI₁ (node_floor q J L S H i j u hq.wk.wk hL.wk.wk hS.wk.wk hH.wk.wk
    hl.wk.wk hr.wk.wk hj.wk.wk hu.wk.wk meshNear.wk.wk Prf.hyp1 Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPhysicalOrdinate
