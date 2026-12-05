import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRawRight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPoleSample

/-! The literal principal verifier has an unconditional quantitative
neighborhood of the physical point one. The positive floor at the
pole is transported by the Horner constant of the exact scheduled
polynomial, with both raw-to-polynomial comparison errors paid. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPoleCollar

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalBoundaryPhase (chart_query_anchor)
open CountedDiskPrincipalClearanceGrid (lip mesh source_distance)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator precision eligible_node_comparison raw_floor_from_source)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open CountedDiskPrincipalRawReport (nodeFloor reportTest paysNodeFloor left_certificate_of_test)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qnormSq qsub squaredTolerance)
open GaussianRationalReciprocal (bound_congr)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open PrincipalRawPoleSample (lower_weaken scheduled_pole_lower)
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

/-- The coordinate of physical s = 1 in the original anchor chart. -/
def polePoint (J : PTm n) : PTm n := centeredQuery J one one zero zero one

/-- The physical collar has radius 1 / (8q(1 + Lip(C))), where C is
the scheduled source used in the original principal report. -/
def collarDenominator (q J L : PTm n) : PTm n :=
  (num 8*q)*succ (lip q J (succ (reportSplitStage q J L)))

private theorem pole_radius (J : PTm n) :
    Γ ⊢[PRAAx] bounded (polePoint J) (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4) := by
  have h := centered_vertex_quarter_gap (Γ := Γ) J one zero one zero (le_refl one) (by ipra_le 1)
    (by ipra_le 3) (zero_le _) (zero_le _)
  have tz : Γ ⊢[PRAAx] polePoint J ≐ centeredQuery J one one zero (one*zero) one := by
    change Γ ⊢[PRAAx] centeredQuery J one one zero zero one ≐ centeredQuery J one one zero (one*zero) one
    ipra_congr (centeredQuery (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl J,.eqRefl one,.eqRefl one,.eqRefl zero,(by ipra_ring),.eqRefl one] using [subst_centeredQuery]
  have v := tz.eqTrans (query_eq_vertex J one zero one zero (le_refl one))
  exact bound_congr v.eqSymm (quarter_numerator J) (.eqRefl _) h

/-- The counted dyadic floor has room for the uniform inverse-modulus pole bound. -/
theorem precision_budget (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 16*q) (floorDenominator q J L) := by
  let b := majorantBits q J
  let m := GaussianRootSchedule.binaryLength (num 128*L)
  let E := meshExponent q J L
  have caps := majorant_caps q J hq
  have hb : Γ ⊢[PRAAx] le (num 4) b :=
    le_trans (le_of_eq_add (d := num 14) (by ipra_ring)) caps.andE₁
  have h2 : Γ ⊢[PRAAx] le two (num 13+num 11*(m+num 5)) :=
    le_trans (le_of_eq_add (d := num 11) (by ipra_ring)) (le_add_right _ _)
  have room : Γ ⊢[PRAAx] le (b+num 4) (succ E) :=
    le_trans (by ipra_le sl hb : Γ ⊢[PRAAx] le (b+num 4) (b*two))
      (le_trans (mul_le_mul_left b h2) (le_succ_self E))
  have qbound := le_trans (le_succ_self q) caps.andE₂.andE₂
  exact le_trans (mul_le_mul_left (num 16) qbound)
    (le_congr (((pw_add two b (num 4)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 4))).eqTrans
      (mul_comm _ _)) (.eqRefl _) (unit_monotone room))

/-- The stored polynomial has a 3/(8q) floor at s = 1. -/
theorem stored_pole_lower (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (polePoint J))
      (num 3) (num 8*q) := by
  let G := num 8*q
  let U := unit (precision q J L)
  let F := floorDenominator q J L
  let r := rawSample q J L one one zero zero one
  let C := source q J (succ (reportSplitStage q J L))
  have hG : Γ ⊢[PRAAx] le one G := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have e := CountedDiskPrincipalMeshComparator.against_source q J L one one zero zero one hq hL
    (le_refl one) (le_refl one) (pole_radius J)
  have ft : Γ ⊢[PRAAx] le F U := unit_monotone (le_add_right (succ (meshExponent q J L)) two)
  have pay : Γ ⊢[PRAAx] le (two*G) (one*U) :=
    le_congr (by dsimp only [G]; ipra_ring) (one_mul U).eqSymm (le_trans (precision_budget q J L hq) ft)
  have err := distance_radius_mono r (evaluate C (polePoint J)) two U one G (unit_positive _) hG pay e
  have start := lower_weaken r (num 3+one) G one (two*q) hG (positive_product _ _ Common.one_le_two hq)
    (le_of_eq_add (d := zero) (by dsimp only [G]; ipra_ring)) (scheduled_pole_lower q J L hq)
  exact lower_after_error _ _ (num 3) one G (le_refl one) hG start err

/-- A closed ball around the pole has the physical wider-box floor
required by the raw comparator, provably in iPRA. -/
theorem stored_lower_in_collar (q J L z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hz : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (near : Γ ⊢[PRAAx] distanceBounded (polePoint J) z one (collarDenominator q J L)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) z)
      (num 3) (unit (meshExponent q J L+two)) := by
  let K := succ (reportSplitStage q J L)
  let C := source q J K
  let A := lip q J K
  let G := num 8*q
  let R := collarDenominator q J L
  let E := meshExponent q J L
  let W := unit (E+two)
  have hG : Γ ⊢[PRAAx] le one G := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ hG (Common.one_le_succ A)
  have hp := report_integral_radius_at (Γ := Γ) 3 J (polePoint J) (pole_radius J)
  have diff := source_distance q J K (polePoint J) z one R hp hz hR near
  have pay : Γ ⊢[PRAAx] le ((A*one)*G) (one*R) :=
    le_congr (by ipra_ring) (by change Γ ⊢[PRAAx] succ A*G ≐ one*(G*succ A); ipra_ring)
      (mul_le_mul_right G (le_succ_self A))
  have err := distance_radius_mono _ _ (A*one) R one G hR hG pay diff
  have margin := lower_after_error _ _ two one G (le_refl one) hG
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (stored_pole_lower q J L hq hL)) err
  have powFit : Γ ⊢[PRAAx] le (succ E) (E+two) := by ipra_le 1
  have hw : Γ ⊢[PRAAx] le (num 16*q) W := le_trans (precision_budget q J L hq) (unit_monotone powFit)
  apply lower_weaken _ _ W two G (unit_positive _) hG _ margin
  change Γ ⊢[PRAAx] le (num 3*(num 8*q)) (two*W)
  ipra_le 2*sl hw+8*sl (zero_le q)

/-- At every eligible signed node in the collar, the original
raw observation meets the principal report's dyadic floor. -/
theorem node_floor_in_collar (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] distanceBounded (polePoint J) z one (collarDenominator q J L)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z meshNear poleNear
  exact raw_floor_from_source q J L _ _
    (stored_lower_in_collar q J L z hq hL (chart_query_anchor J S H j u hS hH hj hu) poleNear)
    (eligible_node_comparison q J L S H i j u hq hL hS hH hl hr hj hu meshNear)

/-- The strict complement of the closed pole collar as a cleared
integer comparison for the signed mesh observation. -/
def outsidePole (q J L z : PTm n) : Fm PTm n :=
  let size := qnormSq (qsub (polePoint J) z)
  let threshold := squaredTolerance one (collarDenominator q J L)
  lt (RationalArgmin.left threshold size) (RationalArgmin.left size threshold)

theorem node_floor_of_remaining_test (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] lt (realNumerator (anchor J) z) (two*rawDen z) ⟶ outsidePole q J L z ⟶
       nodeFloor q J L S H j u) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z meshNear remaining
  apply CountedDiskPrincipalRawRight.node_floor_of_left_test q J L S H j u hq
  refine .impI ?_
  let size := qnormSq (qsub (polePoint J) z)
  let threshold := squaredTolerance one (collarDenominator q J L)
  refine (lt_or_le (RationalArgmin.left threshold size) (RationalArgmin.left size threshold)).orE
    ((remaining.wk.wk.impE Prf.hyp1).impE Prf.hyp0) ?_
  exact node_floor_in_collar q J L S H i j u hq.wk.wk hL.wk.wk hS.wk.wk hH.wk.wk hl.wk.wk hr.wk.wk
    hj.wk.wk hu.wk.wk meshNear.wk.wk Prf.hyp0

/-- At a remaining node the real part is strictly below two and
the distance to the physical pole strictly exceeds the collar radius. -/
def remainingNode (q J L S H j u : PTm n) : Fm PTm n :=
  let z := chartPoint (vertexCenter J S H j) u
  lt (realNumerator (anchor J) z) (two*rawDen z) ⟶ outsidePole q J L z ⟶ nodeFloor q J L S H j u

private theorem remaining_payment : paysNodeFloor (@remainingNode n) := by
  unfold paysNodeFloor
  intro Δ q J L S H i j u hq hL hS hH hl hr hj hu M B meshNear remaining
  exact node_floor_of_remaining_test q J L S H i j u hq hL hS hH hl hr hj hu meshNear remaining

/-- The original three-index mesh scan restricted to the unresolved
strict-left region outside the closed pole collar. -/
def remainingReport (q N y : PTm n) : Fm PTm n := reportTest remainingNode q N y

theorem left_certificate_of_remaining_report (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (tested : Γ ⊢[PRAAx] remainingReport q N y) :
    Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one :=
  left_certificate_of_test remainingNode remaining_payment q N y hq hN tested

/-- The two literal principal bits for the retained Perron receiver
follow from just the remaining node tests at their own two meshes. -/
theorem two_cutoff_certificates_of_remaining (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (tested : Γ ⊢[PRAAx] remainingReport q N N ⋏ remainingReport q N (two*N)) :
    Γ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) :=
  .andI (left_certificate_of_remaining_report q N N hq hN tested.andE₁)
    (left_certificate_of_remaining_report q N (two*N) hq hN tested.andE₂)

theorem two_cutoff_certificates_of_remaining_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (let q := var 0
     let N := var 1
     le one q ⟶ le (num 100) N ⟶ remainingReport q N N ⋏ remainingReport q N (two*N) ⟶
       (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one)) :=
  closeUniv 2 (.impI (.impI (.impI (two_cutoff_certificates_of_remaining _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPoleCollar
