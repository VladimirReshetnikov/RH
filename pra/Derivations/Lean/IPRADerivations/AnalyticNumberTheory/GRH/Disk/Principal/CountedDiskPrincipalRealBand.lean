import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPhysicalOrdinate
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalOrdinateBand
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUniformPole
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalCofinalFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPoleCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStripSplitMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalThreeHalvesReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalFiveFourthsReport

/-! A neighborhood of the positive real axis in the principal report. Its
width is proportional to the distance from the pole, using the Lipschitz
bound for the scheduled polynomial. It contains the uniform band from 3/2
to 2. The Euler reciprocal pays all report nodes with real part at least
5/4 for a positive report length. On the literal signed grid the cofinal
Euler comparison pays every real part at least 1+1/R, with
R=2^floor((meshExponent−10)/2), independently of the height. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRealBand

open_ipra
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalBoundaryPhase (chart_query_anchor)
open CountedDiskPrincipalClearanceGrid (lip mesh source_distance)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator precision against_source eligible_node_comparison raw_floor_from_source)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap)
open PrincipalTaylorCommonCutoff (report_integral_radius_at)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery subst_centeredQuery)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def center (J a b : PTm n) : PTm n := centeredQuery J a b zero zero b

def widthDenominator (q J L : PTm n) : PTm n :=
  num 8*succ (lip q J (succ (reportSplitStage q J L)))

private theorem center_radius (J a b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (hr : Γ ⊢[PRAAx] le a (num 4*b)) :
    Γ ⊢[PRAAx] bounded (center J a b) (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4) := by
  have hl : Γ ⊢[PRAAx] le b (two*a) := le_trans ha (by ipra_le sl (zero_le a))
  have h := centered_vertex_quarter_gap (Γ := Γ) J b zero a zero hb hl hr (zero_le _) (zero_le _)
  have tz : Γ ⊢[PRAAx] center J a b ≐ centeredQuery J a b zero (b*zero) b := by
    change Γ ⊢[PRAAx] centeredQuery J a b zero zero b ≐ centeredQuery J a b zero (b*zero) b
    ipra_congr (centeredQuery (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,(mul_zero _).eqSymm,.eqRefl _] using [subst_centeredQuery]
  exact bound_congr (tz.eqTrans (query_eq_vertex J b zero a zero hb)).eqSymm (quarter_numerator J) (.eqRefl _) h

private theorem reserve (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 4) (meshExponent q J L) := by
  let v := num 13+num 11*(GaussianRootSchedule.binaryLength (num 128*L)+num 5)
  have hv : Γ ⊢[PRAAx] le one v := le_trans (Common.one_le_succ (num 12)) (le_add_right _ _)
  have h := (majorant_caps (Γ := Γ) q J hq).andE₁
  exact le_trans (le_trans (le_of_eq_add (d := num 14) (by ipra_ring)) h)
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (majorantBits q J) hv))

/-- At distance `δ = (a-b)/b` from the pole, a report point may move by
`δ / (4(1+Lip(C)))` from the real center. -/
def relativeDenominator (q J L b : PTm n) : PTm n :=
  (num 4*b)*succ (lip q J (succ (reportSplitStage q J L)))

/-- The comparison and the two positive margin transfers have room when
the real distance from the pole is at least four mesh floor units. -/
def centerClearance (q J L a b : PTm n) : Fm PTm n :=
  le (num 8*b) (monus a b*unit (meshExponent q J L+two))

private theorem positive_gap (q J L a b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (clear : Γ ⊢[PRAAx] centerClearance q J L a b) : Γ ⊢[PRAAx] le one (monus a b) := by
  let x := monus a b
  let W := unit (meshExponent q J L+two)
  have pos : Γ ⊢[PRAAx] le one (x*W) := le_trans (positive_product (num 8) b (Common.one_le_succ _) hb) clear
  exact Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le pos) (mul_comm x W))

private theorem stored_center_relative (q J L a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (clear : Γ ⊢[PRAAx] centerClearance q J L a b) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (center J a b))
      (num 3*monus a b) (num 4*b) := by
  let x := monus a b
  let G := num 4*b
  let U := unit (precision q J L)
  let W := unit (meshExponent q J L+two)
  let r := rawSample q J L a b zero zero b
  let C := source q J (succ (reportSplitStage q J L))
  have hG : Γ ⊢[PRAAx] le one G := positive_product _ _ (Common.one_le_succ _) hb
  have e := against_source q J L a b zero zero b hq hL hb hb (center_radius J a b hb ha hr)
  have f : Γ ⊢[PRAAx] le W U := unit_monotone (add_le_add_right two (le_succ_self (meshExponent q J L)))
  have paid : Γ ⊢[PRAAx] le (two*G) (x*U) :=
    le_trans (le_congr (by dsimp [G]; ipra_ring) (.eqRefl _) clear) (mul_le_mul_left x f)
  have err := distance_radius_mono r (evaluate C (center J a b)) two U x G (unit_positive _) hG paid e
  have start := lower_weaken r (num 3*x+x) G x b hG hb
    (le_of_eq_add (d := zero) (by dsimp [G]; ipra_ring))
    (PrincipalRealAxisMargin.scheduled_lower q J L a b zero zero hq hb (.eqRefl _) ha)
  exact lower_after_error _ _ (num 3*x) x G (positive_gap q J L a b hb clear) hG start err

/-- The width varies with the real center's distance from the pole and
uses the stored coefficient bound of the scheduled polynomial. -/
theorem stored_lower_relative (q J L a b z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (clear : Γ ⊢[PRAAx] centerClearance q J L a b)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (near : Γ ⊢[PRAAx] distanceBounded (center J a b) z (monus a b) (relativeDenominator q J L b)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) z)
      (num 3) (unit (meshExponent q J L+two)) := by
  let K := succ (reportSplitStage q J L)
  let A := lip q J K
  let x := monus a b
  let G := num 4*b
  let R := relativeDenominator q J L b
  let W := unit (meshExponent q J L+two)
  have hG : Γ ⊢[PRAAx] le one G := positive_product _ _ (Common.one_le_succ _) hb
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ hG (Common.one_le_succ A)
  have c := report_integral_radius_at (Γ := Γ) 3 J (center J a b) (center_radius J a b hb ha hr)
  have diff := source_distance q J K (center J a b) z x R c hz hR near
  have pay : Γ ⊢[PRAAx] le ((A*x)*G) (x*R) :=
    le_congr (by ipra_ring) (by change Γ ⊢[PRAAx] (x*G)*succ A ≐ x*(G*succ A); ipra_ring)
      (mul_le_mul_left (x*G) (le_succ_self A))
  have err := distance_radius_mono _ _ _ _ x G hR hG pay diff
  have lo := lower_after_error _ _ (two*x) x G (positive_gap q J L a b hb clear) hG
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (stored_center_relative q J L a b hq hL hb ha hr clear)) err
  have bound : Γ ⊢[PRAAx] le (num 3*G) ((two*x)*W) := by
    change Γ ⊢[PRAAx] le (num 8*b) (x*W) at clear
    change Γ ⊢[PRAAx] le (num 3*(num 4*b)) ((two*x)*W)
    ipra_le 2*sl clear+4*sl (zero_le b)
  exact lower_weaken _ (num 3) W (two*x) G (unit_positive _) hG bound lo

/-- From 3/2 onward the relative-width neighborhood contains the uniform
band of width `1/(8(1+Lip(C)))`. -/
theorem stored_lower (q J L a b z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (half : Γ ⊢[PRAAx] le b (two*monus a b))
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (near : Γ ⊢[PRAAx] distanceBounded (center J a b) z one (widthDenominator q J L)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) z)
      (num 3) (unit (meshExponent q J L+two)) := by
  let x := monus a b
  let W := unit (meshExponent q J L+two)
  let U := succ (lip q J (succ (reportSplitStage q J L)))
  have h16 : Γ ⊢[PRAAx] le (num 16) W := le_congr (pw_numeral 2 4) (.eqRefl _)
    (unit_monotone (le_trans (reserve q J L hq) (le_add_right _ _)))
  have clear : Γ ⊢[PRAAx] centerClearance q J L a b := le_trans
    (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 8*(two*monus a b) ≐ x*num 16)
      (mul_le_mul_left (num 8) half)) (mul_le_mul_left x h16)
  have d₁ : Γ ⊢[PRAAx] le one (widthDenominator q J L) := positive_product _ _ (Common.one_le_succ _) (Common.one_le_succ _)
  have d₂ : Γ ⊢[PRAAx] le one (relativeDenominator q J L b) := positive_product _ _
    (positive_product _ _ (Common.one_le_succ _) hb) (Common.one_le_succ _)
  apply stored_lower_relative q J L a b z hq hL hb ha hr clear hz
  apply distance_radius_mono _ _ _ _ _ _ d₁ d₂ _ near
  change Γ ⊢[PRAAx] le (one*((num 4*b)*U)) (x*(num 8*U))
  exact le_congr (by ipra_ring) (by change Γ ⊢[PRAAx] (two*monus a b)*(num 4*U) ≐ monus a b*(num 8*U); ipra_ring)
    (mul_le_mul_right (num 4*U) half)

/-- The report's signed mesh node has its raw floor throughout that band. -/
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
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b a) → (Γ ⊢[PRAAx] le a (num 4*b)) →
    (Γ ⊢[PRAAx] le b (two*monus a b)) →
    (Γ ⊢[PRAAx] distanceBounded (center J a b) z one (widthDenominator q J L)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a meshNear ha h4 half near
  exact raw_floor_from_source q J L _ _
    (stored_lower q J L a b z hq hL (raw_den_positive z) ha h4 half
      (chart_query_anchor J S H j u hS hH hj hu) near)
    (eligible_node_comparison q J L S H i j u hq hL hS hH hl hr hj hu meshNear)

/-- The report's signed mesh node has its raw floor throughout that band. -/
theorem node_floor_relative (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b a) → (Γ ⊢[PRAAx] le a (num 4*b)) →
    (Γ ⊢[PRAAx] centerClearance q J L a b) →
    (Γ ⊢[PRAAx] distanceBounded (center J a b) z (monus a b) (relativeDenominator q J L b)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a meshNear ha h4 clear near
  exact raw_floor_from_source q J L _ _
    (stored_lower_relative q J L a b z hq hL (raw_den_positive z) ha h4 clear
      (chart_query_anchor J S H j u hS hH hj hu) near)
    (eligible_node_comparison q J L S H i j u hq hL hS hH hl hr hj hu meshNear)

def outsideAxis (q J L z : PTm n) : Fm PTm n :=
  let a := realNumerator (anchor J) z
  let d := rawDen z
  neg (imaginaryPositive z ≐ imaginaryNegative z) ⋎ (lt a d ⋎ lt (monus a d*floorDenominator q J L) d)

private theorem floor_or_outside (q J L S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let z := chartPoint (vertexCenter J S H j) u
    Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsideAxis q J L z := by
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let d := rawDen z
  let X := monus a d*floorDenominator q J L
  refine (eq_or_ne (imaginaryPositive z) (imaginaryNegative z)).orE ?_ (.orI₂ (.orI₁ Prf.hyp0))
  refine (lt_or_le a d).orE (.orI₂ (.orI₂ (.orI₁ Prf.hyp0))) ?_
  refine (lt_or_le X d).orE (.orI₂ (.orI₂ (.orI₂ Prf.hyp0))) ?_
  exact .orI₁ (PrincipalRealAxisMargin.scheduled_floor q J L a d _ _ hq.wk.wk.wk (raw_den_positive z)
    hyp2 Prf.hyp1 Prf.hyp0)

/-- The point is outside the specified region if one of its three closed
coordinate bounds fails or it misses the real-center distance test. -/
def outsideBand (q J L z : PTm n) : Fm PTm n :=
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let size := GaussianRationalMetric.qnormSq (GaussianRationalMetric.qsub (center J a b) z)
  let cut := GaussianRationalMetric.squaredTolerance (monus a b) (relativeDenominator q J L b)
  lt a b ⋎ (lt (num 4*b) a ⋎ (lt (monus a b*unit (meshExponent q J L+two)) (num 8*b) ⋎ lt (RationalArgmin.left cut size) (RationalArgmin.left size cut)))

private theorem floor_or_outside_band (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsideBand q J L z) := by
  intro M B z meshNear
  let a := realNumerator (anchor J) z
  let b := rawDen z
  let cut := GaussianRationalMetric.squaredTolerance (monus a b) (relativeDenominator q J L b)
  let size := GaussianRationalMetric.qnormSq (GaussianRationalMetric.qsub (center J a b) z)
  refine (lt_or_le a b).orE (.orI₂ (.orI₁ Prf.hyp0)) ?_
  refine (lt_or_le (num 4*b) a).orE (.orI₂ (.orI₂ (.orI₁ Prf.hyp0))) ?_
  refine (lt_or_le (monus a b*unit (meshExponent q J L+two)) (num 8*b)).orE (.orI₂ (.orI₂ (.orI₂ (.orI₁ Prf.hyp0)))) ?_
  refine (lt_or_le (RationalArgmin.left cut size) (RationalArgmin.left size cut)).orE
    (.orI₂ (.orI₂ (.orI₂ (.orI₂ Prf.hyp0)))) ?_
  exact .orI₁ (node_floor_relative q J L S H i j u hq.wk.wk.wk.wk hL.wk.wk.wk.wk hS.wk.wk.wk.wk hH.wk.wk.wk.wk
    hl.wk.wk.wk.wk hr.wk.wk.wk.wk hj.wk.wk.wk.wk hu.wk.wk.wk.wk meshNear.wk.wk.wk.wk hyp2.wk hyp2 Prf.hyp1 Prf.hyp0)

/-- A disk about each report center on the line Re(s)=2, including the
rows with nonzero or large height. -/
def edgeDenominator (q J L : PTm n) : PTm n :=
  num 16*succ (lip q J (succ (reportSplitStage q J L)))

theorem edge_lower (q J L S H j z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hz : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (near : Γ ⊢[PRAAx] distanceBounded (vertexCenter J S H j) z one (edgeDenominator q J L)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) z) (num 3) (unit (meshExponent q J L+two)) := by
  let K := succ (reportSplitStage q J L)
  let A := lip q J K
  let R := edgeDenominator q J L
  let W := unit (meshExponent q J L+two)
  have hi : Γ ⊢[PRAAx] le (two*S) (num 4*S) := by ipra_le 2*sl (zero_le S)
  have row := PrincipalRightStripSplitMargin.strip_evaluator_data q J L S H (two*S) j hq hL hS (le_refl _) hi
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm H S)) hj) hH
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ _
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ h16 (Common.one_le_succ _)
  have diff := source_distance q J K (vertexCenter J S H j) z one R row.andE₂.andE₁ hz hR near
  have pay : Γ ⊢[PRAAx] le ((A*one)*num 16) (one*R) := by
    change Γ ⊢[PRAAx] le ((A*one)*num 16) (one*(num 16*succ A))
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 16) (le_succ_self A))
  have err := distance_radius_mono _ _ _ _ one (num 16) hR h16 pay diff
  have start := lower_weaken _ (one+one) (num 16) one (num 8) h16 (Common.one_le_succ _)
    (le_of_eq_add (d := zero) (by ipra_ring)) row.andE₂.andE₂.andE₁
  have lo := lower_after_error _ _ one one (num 16) (le_refl one) h16 start err
  have exp : Γ ⊢[PRAAx] le (num 6) (meshExponent q J L+two) := by
    have r := reserve q J L hq
    ipra_le sl r
  have w64 : Γ ⊢[PRAAx] le (num 64) W := le_congr (pw_numeral 2 6) (.eqRefl _) (unit_monotone exp)
  exact lower_weaken _ (num 3) W one (num 16) (unit_positive _) h16
    (le_congr (.eqRefl _) (one_mul W).eqSymm (le_trans (le_of_eq_add (d := num 16) (by ipra_ring)) w64)) lo

def outsideEdge (q J L S H j u : PTm n) : Fm PTm n :=
  let c := vertexCenter J S H j
  let size := GaussianRationalMetric.qnormSq (GaussianRationalMetric.qsub c (chartPoint c u))
  let cut := GaussianRationalMetric.squaredTolerance one (edgeDenominator q J L)
  lt (RationalArgmin.left cut size) (RationalArgmin.left size cut)

private theorem floor_or_outside_edge (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsideEdge q J L S H j u) := by
  intro M B meshNear
  let c := vertexCenter J S H j
  let z := chartPoint c u
  let size := GaussianRationalMetric.qnormSq (GaussianRationalMetric.qsub c z)
  let cut := GaussianRationalMetric.squaredTolerance one (edgeDenominator q J L)
  refine (lt_or_le (RationalArgmin.left cut size) (RationalArgmin.left size cut)).orE (.orI₂ Prf.hyp0) ?_
  have e := edge_lower q J L S H j z hq.wk hL.wk hS.wk hH.wk hj.wk (chart_query_anchor J S H j u hS.wk hH.wk hj.wk hu.wk) Prf.hyp0
  exact .orI₁ (raw_floor_from_source q J L _ _ e
    (eligible_node_comparison q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk meshNear.wk))

/-- Every raw mesh node on or right of Re(s)=3/2 clears the literal
report threshold, independently of its height or its mesh index. -/
theorem node_floor_three_halves (q J L S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] le (num 3*rawDen z) (two*realNumerator (anchor J) z)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro z hg
  exact PrincipalThreeHalvesReport.scheduled_floor q J L _ _ (imaginaryPositive z) (imaginaryNegative z)
    hq (raw_den_positive z) hg

/-- The actual report geometry has positive length, so every signed raw
node with Re(s)≥5/4 is paid at every height. -/
theorem node_floor_five_fourths (q J L S H j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) :
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] le (num 5*rawDen z) (num 4*realNumerator (anchor J) z)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro z hg
  exact PrincipalFiveFourthsReport.scheduled_floor q J L _ _ (imaginaryPositive z) (imaginaryNegative z)
    hq hL (raw_den_positive z) hg

private def fixedStripNode (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  lt (num 4*realNumerator (anchor J) z) (num 5*rawDen z) ⟶ CountedDiskPrincipalPoleCollar.outsidePole q J L z ⟶
    outsideAxis q J L z ⟶ outsideBand q J L z ⟶ outsideEdge q J L S H j u ⟶ nodeFloor q J L S H j u

private theorem fixedStrip_payment : CountedDiskPrincipalRawReport.paysNodeFloor (@fixedStripNode n) := by
  unfold CountedDiskPrincipalRawReport.paysNodeFloor
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B meshNear remaining
  apply CountedDiskPrincipalPoleCollar.node_floor_of_remaining_test q J L S H i j u hq hL hS hH hl hr hj hu meshNear
  refine .impI (.impI ?_)
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let d := rawDen z
  refine (lt_or_le (num 4*a) (num 5*d)).orE ?_ ?_
  · let Ω := lt (num 4*a) (num 5*d) :: CountedDiskPrincipalPoleCollar.outsidePole q J L z :: lt a (two*d) :: Δ
    have rest : Ω ⊢[PRAAx] outsideAxis q J L z ⟶ outsideBand q J L z ⟶ outsideEdge q J L S H j u ⟶ nodeFloor q J L S H j u :=
      (remaining.wk.wk.wk.impE Prf.hyp0).impE Prf.hyp1
    have axis := floor_or_outside q J L S H j u hq
    have band := floor_or_outside_band q J L S H i j u hq hL hS hH hl hr hj hu meshNear
    have edge := floor_or_outside_edge q J L S H i j u hq hL hS hH hl hr hj hu meshNear
    exact axis.wk.wk.wk.orE Prf.hyp0 (band.wk.wk.wk.wk.orE Prf.hyp0
      (edge.wk.wk.wk.wk.wk.orE Prf.hyp0 (((rest.wk.wk.wk.impE hyp2).impE Prf.hyp1).impE Prf.hyp0)))
  · exact node_floor_five_fourths q J L S H j u hq.wk.wk.wk
      (le_trans (Common.one_le_succ (num 7)) hL.wk.wk.wk) Prf.hyp0

/-- A strict-right query can still need testing if its computed real-part
margin exceeds the report's bit budget. -/
def outsideRate (q J L z : PTm n) : Fm PTm n :=
  let b := rawDen z
  let a := realNumerator (anchor J) z
  le a b ⋎ lt (meshExponent q J L) (PrincipalEulerReportBudget.bits (PrincipalEulerQueryRate.rate a b)+num 7)

theorem floor_or_outside_rate (q J L S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let z := chartPoint (vertexCenter J S H j) u
    Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsideRate q J L z := by
  intro z
  let b := rawDen z
  let a := realNumerator (anchor J) z
  let bits := PrincipalEulerReportBudget.bits (PrincipalEulerQueryRate.rate a b)+num 7
  refine (lt_or_le b a).orE ?_ (.orI₂ (.orI₁ Prf.hyp0))
  refine (lt_or_le (meshExponent q J L) bits).orE (.orI₂ (.orI₂ Prf.hyp0)) ?_
  exact .orI₁ (PrincipalEulerQueryRate.scheduled_floor q J L a b (imaginaryPositive z) (imaginaryNegative z)
    hq.wk.wk (raw_den_positive z) Prf.hyp1 Prf.hyp0)

/-- The strict upper bound on the real part left over from cofinal Euler
transport on this exact report grid. -/
def outsideCofinalStrip (q J L z : PTm n) : Fm PTm n :=
  let R := CountedDiskPrincipalCofinalFloor.rate q J L
  lt (R*realNumerator (anchor J) z) (succ R*rawDen z)

def remainingNode (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  outsideCofinalStrip q J L z ⟶ outsideRate q J L z ⟶ fixedStripNode q J L S H j u

private theorem remaining_payment : CountedDiskPrincipalRawReport.paysNodeFloor (@remainingNode n) := by
  unfold CountedDiskPrincipalRawReport.paysNodeFloor
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B meshNear remaining
  let R := CountedDiskPrincipalCofinalFloor.rate q J L
  let z := chartPoint (vertexCenter J S H j) u
  refine (lt_or_le (R*realNumerator (anchor J) z) (succ R*rawDen z)).orE ?_ ?_
  · have rest := remaining.wk.impE Prf.hyp0
    refine (floor_or_outside_rate q J L S H j u hq.wk).orE Prf.hyp0 ?_
    exact fixedStrip_payment q J L S H i j u hq.wk.wk hL.wk.wk hS.wk.wk hH.wk.wk hl.wk.wk hr.wk.wk
      hj.wk.wk hu.wk.wk meshNear.wk.wk (rest.wk.impE Prf.hyp0)
  · exact CountedDiskPrincipalCofinalFloor.strip q J L S H j u hq.wk hS.wk hH.wk hj.wk hu.wk Prf.hyp0

def remainingReport (q N y : PTm n) : Fm PTm n := CountedDiskPrincipalRawReport.reportTest remainingNode q N y

theorem left_certificate_of_remaining_report (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (tested : Γ ⊢[PRAAx] remainingReport q N y) :
    Γ ⊢[PRAAx] CountedDiskPrincipalGridCertificate.leftCertificateBit q N y ≐ one :=
  CountedDiskPrincipalRawReport.left_certificate_of_test remainingNode remaining_payment q N y hq hN tested

theorem two_cutoff_certificates_of_remaining (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (tested : Γ ⊢[PRAAx] remainingReport q N N ⋏ remainingReport q N (two*N)) :
    Γ ⊢[PRAAx] (CountedDiskPrincipalGridCertificate.leftCertificateBit q N N ≐ one) ⋏
      (CountedDiskPrincipalGridCertificate.leftCertificateBit q N (two*N) ≐ one) :=
  .andI (left_certificate_of_remaining_report q N N hq hN tested.andE₁)
    (left_certificate_of_remaining_report q N (two*N) hq hN tested.andE₂)

/-- The original remaining node test is needed only beyond the uniform pole radius. -/
def remainingNodeOutsideUniformPole (q J L S H j u : PTm n) : Fm PTm n :=
  CountedDiskPrincipalUniformPole.outsidePole q J (chartPoint (vertexCenter J S H j) u) ⟶
    remainingNode q J L S H j u

private theorem uniform_pole_payment : CountedDiskPrincipalRawReport.paysNodeFloor (@remainingNodeOutsideUniformPole n) := by
  unfold CountedDiskPrincipalRawReport.paysNodeFloor
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B meshNear remaining
  refine (CountedDiskPrincipalUniformPole.node_floor_or_outside q J L S H i j u
    hq hL hS hH hl hr hj hu meshNear).orE Prf.hyp0 ?_
  exact remaining_payment q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk meshNear.wk
    (remaining.wk.impE Prf.hyp0)

/-- The literal principal report with the uniform pole neighborhood discharged. -/
def remainingReportOutsideUniformPole (q N y : PTm n) : Fm PTm n :=
  CountedDiskPrincipalRawReport.reportTest remainingNodeOutsideUniformPole q N y

/-- The two original principal grid bits follow from their restricted tests. -/
theorem two_cutoff_certificates_outside_uniform_pole (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (tested : Γ ⊢[PRAAx] remainingReportOutsideUniformPole q N N ⋏ remainingReportOutsideUniformPole q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (CountedDiskPrincipalRawReport.left_certificate_of_test remainingNodeOutsideUniformPole uniform_pole_payment
    q N N hq hN tested.andE₁)
    (CountedDiskPrincipalRawReport.left_certificate_of_test remainingNodeOutsideUniformPole uniform_pole_payment
      q N (two*N) hq hN tested.andE₂)

/-- The additional remaining test excludes qualifying nodes close to a
nonzero ordinate at real part one, on top of the original pole test. -/
def remainingNodeOutsideOrdinateBand (q J L S H j u : PTm n) : Fm PTm n :=
  CountedDiskPrincipalOrdinateBand.outsideBand q J L S H j u ⟶ remainingNodeOutsideUniformPole q J L S H j u

private theorem ordinate_band_payment : CountedDiskPrincipalRawReport.paysNodeFloor (@remainingNodeOutsideOrdinateBand n) := by
  unfold CountedDiskPrincipalRawReport.paysNodeFloor
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B near test
  refine (CountedDiskPrincipalOrdinateBand.floor_or_outside q J L S H i j u hq hL hS hH hl hr hj hu near).orE Prf.hyp0 ?_
  exact uniform_pole_payment q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk near.wk
    (test.wk.impE Prf.hyp0)

def remainingReportOutsideOrdinateBand (q N y : PTm n) : Fm PTm n :=
  CountedDiskPrincipalRawReport.reportTest remainingNodeOutsideOrdinateBand q N y

/-- Both original principal bits follow after the pole and nonzero
ordinate tests have been discharged at their respective report cutoffs. -/
theorem two_cutoff_certificates_outside_ordinate_band (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (tested : Γ ⊢[PRAAx] remainingReportOutsideOrdinateBand q N N ⋏ remainingReportOutsideOrdinateBand q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (CountedDiskPrincipalRawReport.left_certificate_of_test remainingNodeOutsideOrdinateBand ordinate_band_payment
    q N N hq hN tested.andE₁)
    (CountedDiskPrincipalRawReport.left_certificate_of_test remainingNodeOutsideOrdinateBand ordinate_band_payment
      q N (two*N) hq hN tested.andE₂)

/-- Only nodes outside the paid vertical strip through real part one
need the earlier principal report test. -/
def remainingNodeOutsidePhysicalStrip (q J L S H j u : PTm n) : Fm PTm n :=
  CountedDiskPrincipalPhysicalOrdinate.outsideStrip q J L S H j u ⟶ remainingNodeOutsideOrdinateBand q J L S H j u

private theorem physical_strip_payment : CountedDiskPrincipalRawReport.paysNodeFloor (@remainingNodeOutsidePhysicalStrip n) := by
  unfold CountedDiskPrincipalRawReport.paysNodeFloor
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B near test
  refine (CountedDiskPrincipalPhysicalOrdinate.floor_or_outside q J L S H i j u hq hL hS hH hl hr hj hu near).orE Prf.hyp0 ?_
  exact ordinate_band_payment q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk near.wk
    (test.wk.impE Prf.hyp0)

def remainingReportOutsidePhysicalStrip (q N y : PTm n) : Fm PTm n :=
  CountedDiskPrincipalRawReport.reportTest remainingNodeOutsidePhysicalStrip q N y

/-- The remaining physical-strip tests at N and 2N give both
original principal certificate bits, including the full signed sweep. -/
theorem two_cutoff_certificates_outside_physical_strip (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (tested : Γ ⊢[PRAAx] remainingReportOutsidePhysicalStrip q N N ⋏ remainingReportOutsidePhysicalStrip q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (CountedDiskPrincipalRawReport.left_certificate_of_test remainingNodeOutsidePhysicalStrip physical_strip_payment
    q N N hq hN tested.andE₁)
    (CountedDiskPrincipalRawReport.left_certificate_of_test remainingNodeOutsidePhysicalStrip physical_strip_payment
      q N (two*N) hq hN tested.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRealBand
