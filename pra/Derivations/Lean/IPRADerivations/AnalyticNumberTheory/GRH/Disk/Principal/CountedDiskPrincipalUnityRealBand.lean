import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRealCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftMargin

/-! A positive-width neighborhood of the real interval from one half to
one, at the original principal comparator for the trivial modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalUnityRealBand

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The inverse width depends only on the common principal chart. -/
def widthAt (q J : PTm n) := num 128*succ (valueCap q J)

def widthDenominator (J : PTm n) := widthAt one J

private theorem reserve (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) : Γ ⊢[PRAAx] le (num 256) (unit (meshExponent q J L+two)) := by
  let v := num 13+num 11*(GaussianRootSchedule.binaryLength (num 128*L)+num 5)
  have hv : Γ ⊢[PRAAx] le one v := le_trans (Common.one_le_succ (num 12)) (le_add_right _ _)
  have h := (majorant_caps (Γ := Γ) q J hq).andE₁
  have hm : Γ ⊢[PRAAx] le (num 8) (meshExponent q J L) := le_trans
    (le_trans (le_of_eq_add (d := num 10) (by ipra_ring)) h)
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (majorantBits q J) hv))
  exact le_congr (pw_numeral 2 8) (.eqRefl _) (unit_monotone (le_trans hm (le_add_right _ _)))

/-- Transfer a raw 1/R floor to three units on the denominator C when
the original report pays its center approximation at that denominator. -/
theorem center_with_budget (q J L a b R C : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b)
    (hR : Γ ⊢[PRAAx] le one R) (hC : Γ ⊢[PRAAx] le one C)
    (ratio : Γ ⊢[PRAAx] le ((num 3+one)*R) (one*C))
    (paid : Γ ⊢[PRAAx] le (two*C) (unit (meshExponent q J L+two)))
    (start : Γ ⊢[PRAAx] lower (rawSample q J L a b zero (b*zero) b) one R) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredVertex J b zero a zero))
      (num 3) C := by
  let P := source q J (succ (reportSplitStage q J L))
  let r := rawSample q J L a b zero (b*zero) b
  let U := unit (precision q J L)
  have h4 : Γ ⊢[PRAAx] le a (num 4*b) := le_trans (le_of_lt right) (le_of_eq_add (d := num 3*b) (by ipra_ring))
  have qv := query_eq_vertex J b zero a zero hb
  have quarter := bound_congr qv.eqSymm (quarter_numerator J) (.eqRefl _)
    (centered_vertex_quarter_gap J b zero a zero hb left h4 (zero_le _) (zero_le _))
  have dist := against_source q J L a b zero (b*zero) b hq hL hb hb quarter
  have hU : Γ ⊢[PRAAx] le (two*C) (one*U) := le_congr (.eqRefl _) (one_mul U).eqSymm
    (le_trans paid (unit_monotone (add_le_add_right two (le_succ_self (meshExponent q J L)))))
  have floor := lower_weaken r (num 3+one) C one R hC hR ratio start
  exact lower_congr (evaluate_congr (.eqRefl P) qv) (.eqRefl _) (.eqRefl _)
    (lower_after_error _ _ (num 3) one C (le_refl one) hC floor
      (distance_radius_mono _ _ two U one C (unit_positive _) hC hU dist))

/-- Transport a three-unit real center margin to two units at every
sample within the explicit inverse derivative width. -/
theorem stored_with_budget (q J L a b z C : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b) (cz : Γ ⊢[PRAAx] canonical z)
    (hC : Γ ⊢[PRAAx] le (num 8) C)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J b zero a zero) one (C*succ (valueCap q J)))
    (ref : Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredVertex J b zero a zero)) (num 3) C) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) z) two C := by
  let A := anchor J
  let V := valueCap q J
  let D := C*succ (valueCap q J)
  let w := centeredVertex J b zero a zero
  let k := succ (reportSplitStage q J L)
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ _
  have positive := le_trans h8 hC
  have hd : Γ ⊢[PRAAx] le (num 8) D := le_trans hC (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left C (Common.one_le_succ V)))
  have hD := le_trans h8 hd
  have wr := CountedDiskPrincipalRealCoordinates.half_gap J a b hb left (le_of_lt right)
  have h4 : Γ ⊢[PRAAx] le (num 4) (num 8*A) := le_trans (le_of_eq_add (d := num 4) (by ipra_ring))
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 8) (anchor_positive J)))
  have room : Γ ⊢[PRAAx] one+monus (num 8*A) (num 4) ≐ innerNumerator J := by
    have e4 := natEq (eq_add_of_le h4)
    have e3 := natEq (eq_add_of_le (PrincipalTaylorActiveRadius.three_le_eight_anchor (Γ := Γ) J))
    apply deriveNat
    dsimp only [A,innerNumerator] at e4 ⊢
    ipra_simps
    linear_combination e3-e4
  have inside := bound_congr (.eqRefl z) room (.eqRefl _) (norm_from_distance_same h8 (distance_radius_mono_den h8 hd near) wr)
  have hR : Γ ⊢[PRAAx] le a (num 4*b) := le_trans (le_of_lt right) (le_of_eq_add (d := num 3*b) (by ipra_ring))
  have inW := centered_vertex_three_eighths_gap J b zero a zero hb left hR (zero_le _) (zero_le _)
  have cw : Γ ⊢[PRAAx] canonical w := canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb)
  have dist := scheduled_distance q J k z w D hq inside inW cz cw hD (distance_symmetric _ _ _ _ hD near)
  have pay : Γ ⊢[PRAAx] le (V*C) (one*D) := by dsimp only [D,V]; ipra_le sl (zero_le C)
  exact lower_after_error _ _ two one C (le_refl one) positive
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) ref)
    (distance_radius_mono _ _ V D one C hD positive pay dist)

/-- The signed raw node comparison holds wherever its real projected
floor, derivative width and report denominator meet the stated bounds. -/
theorem node_with_budget (q J L S H i j u R C : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hR : Γ ⊢[PRAAx] le one R) (hC : Γ ⊢[PRAAx] le (num 8) C)
    (ratio : Γ ⊢[PRAAx] le ((num 3+one)*R) (one*C))
    (paid : Γ ⊢[PRAAx] le (two*C) (unit (meshExponent q J L+two))) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b (two*a)) → (Γ ⊢[PRAAx] lt a b) →
    (Γ ⊢[PRAAx] le ((C*succ (valueCap q J))*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] lower (rawSample q J L a b zero (b*zero) b) one R) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a meshNear left right band start
  let Y := height (imaginaryPositive z) (imaginaryNegative z)
  let D := C*succ (valueCap q J)
  let W := unit (meshExponent q J L+two)
  have hb := raw_den_positive (Γ := Γ) z
  have hC1 := le_trans (Common.one_le_succ (num 7)) hC
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hC1 (Common.one_le_succ _)
  have near := distance_radius_mono z (centeredVertex J b zero a zero) Y b one D hb hD
    (le_congr (mul_comm _ _) (one_mul b).eqSymm band)
    (CountedDiskPrincipalRealCoordinates.vertical_distance J z (chart_query_radius J S H j u hS hH hj hu))
  have floor := stored_with_budget q J L a b z C hq hb left right (qadd_canonical _ _) hC near
    (center_with_budget q J L a b R C hq hL hb left right hR hC1 ratio paid start)
  have fit : Γ ⊢[PRAAx] le (num 3*C) (two*W) := by ipra_le 2*sl paid+sl (zero_le C)
  exact raw_floor_from_source q J L _ _ (lower_weaken _ (num 3) W two C (unit_positive _)
    hC1 fit floor) (eligible_node_comparison q J L S H i j u hq hL hS hH hl hr hj hu meshNear)

/-- A 1/32 raw floor at a real vertex transfers to a 3/128 floor for the
scheduled polynomial at the same vertex and any positive modulus. -/
theorem center_lower_of_raw (q J L a b : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b)
    (start : Γ ⊢[PRAAx] lower (rawSample q J L a b zero (b*zero) b) one (num 32)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredVertex J b zero a zero))
      (num 3) (num 128) := by
  exact center_with_budget q J L a b (num 32) (num 128) hq hL hb left right
    (Common.one_le_succ _) (Common.one_le_succ _) (le_of_eq_add (d := zero) (by ipra_ring))
    (le_congr (by ipra_ring) (.eqRefl _) (reserve q J L hq)) start

/-- The same prescribed polynomial has margin 2/128 in the full band,
uniformly in the denominator of the physical real coordinate. -/
theorem stored_lower_of_center (q J L a b z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b) (cz : Γ ⊢[PRAAx] canonical z)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J b zero a zero) one (widthAt q J))
    (ref : Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredVertex J b zero a zero)) (num 3) (num 128)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) z) two (num 128) := by
  exact stored_with_budget q J L a b z (num 128) hq hb left right cz
    (le_of_eq_add (d := num 120) (by ipra_ring)) near ref

/-- The signed raw node test holds throughout the near-real band in the
critical strip. All evaluation and comparison stages are the original ones. -/
theorem node_floor_of_raw (q J L S H i j u : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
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
    (Γ ⊢[PRAAx] le (widthAt q J*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] lower (rawSample q J L a b zero (b*zero) b) one (num 32)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  exact node_with_budget q J L S H i j u (num 32) (num 128) hq hL hS hH hl hr hj hu
    (Common.one_le_succ _) (le_of_eq_add (d := num 120) (by ipra_ring))
    (le_of_eq_add (d := zero) (by ipra_ring)) (le_congr (by ipra_ring) (.eqRefl _) (reserve q J L hq))

/-- The real center floor for the trivial modulus. -/
theorem center_lower (J L a b : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lower (evaluate (source one J (succ (reportSplitStage one J L))) (centeredVertex J b zero a zero))
      (num 3) (num 128) := by
  have ha := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hb left)) (.eqRefl (two*a)))
  exact center_lower_of_raw one J L a b (le_refl one) hL hb left right
    (PrincipalRealLeftMargin.scheduled_lower J L a b zero (b*zero) ha right
      (le_trans left (le_of_eq_add (d := num 14*a) (by ipra_ring))) (mul_zero b).eqSymm)

/-- The stored neighborhood floor for the trivial modulus. -/
theorem stored_lower (J L a b z : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] lt a b) (cz : Γ ⊢[PRAAx] canonical z)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J b zero a zero) one (widthDenominator J)) :
    Γ ⊢[PRAAx] lower (evaluate (source one J (succ (reportSplitStage one J L))) z) two (num 128) := by
  exact stored_lower_of_center one J L a b z (le_refl one) hb left right cz near (center_lower J L a b hL hb left right)

/-- The signed report node floor for the trivial modulus. -/
theorem node_floor (J L S H i j u : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh one J (succ (reportSplitStage one J L)) (clearanceDenominator one J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b (two*a)) → (Γ ⊢[PRAAx] lt a b) →
    (Γ ⊢[PRAAx] le (widthDenominator J*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] nodeFloor one J L S H j u) := by
  intro M B z b a meshNear left right band
  have ha := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) left)) (.eqRefl (two*a)))
  exact node_floor_of_raw one J L S H i j u (le_refl one) hL hS hH hl hr hj hu meshNear left right band
    (PrincipalRealLeftMargin.scheduled_lower J L a b zero (b*zero) ha right
      (le_trans left (le_of_eq_add (d := num 14*a) (by ipra_ring))) (mul_zero b).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalUnityRealBand
