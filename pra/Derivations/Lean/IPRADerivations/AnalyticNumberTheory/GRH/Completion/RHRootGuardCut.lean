import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalReportCenterBound

/-!
# The crossed-root cut of the principal split, and the right fold from it

Notation, for a modulus `q`, a scale `n₀` and a cutoff `y`: `h = reportHT y`, `J = reportJT q y`,
`T = reportLT n₀`, `R = principalRoots q J T` the root list returned by the split of the stored
Taylor table of the principal function at the report stage, `(S, X, U)` the mesh denominator and
the two marks of the report rectangle computed from `R` (the left mark `a` found by
`RetainedLeftMarkAggregate.findMark`, the height mark `b` by `RetainedHorizontalMarkSearch.findMark`).
A root `r` of the list is crossed when `crossingBit J S X U r = 1`: its real part lies between
`X/S` and `2` and its imaginary part between `−U/S` and `U/S`.

* `markedCut n₀ y q` is the formula

    `∀ i < length R, crossingBit J S X U R_i = 1 → realCut J T R_i`,

  where `realCut J T r` is `16 T · x ≤ (8 T + 1) · d` for the abscissa `x / d` of `r` measured from
  the Taylor anchor: every crossed root has real part at most `1/2 + 1/(16 T)`.
* `cut_of_certificate`: the left certificate bit `leftCertificateBit q n₀ y = 1` gives
  `markedCut n₀ y q` (this is `RetainedPrincipalMarkedCut.principal_marked_cut_of_certificate`).
* `principal_right_paid_of_cut`: the statement of
  `RetainedPrincipalReportCenterBound.principal_right_paid_from_center_at`, with the hypothesis
  `leftCertificateBit q n₀ y = 1` replaced by `markedCut n₀ y q`. The proof is the same: the
  certificate bit enters that theorem only through the cut.

Not proved: `markedCut n₀ y q`. It is the hypothesis `hcut` of `principal_right_paid_of_cut`.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardCut

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open CharacterMachinFullTurnName (fullTurnName)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalReciprocal (bound_congr bounded_negative reciprocal)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalPoleContourGuards (pole)
open PrincipalRightCorrectedFold (principalRightFold principal_right_fold_corrected_contour)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedContourAppendPoint (appendPoint)
open RetainedCrossedRootBin (realCut)
open RetainedCrossedRootNativeBudget (rounded_native_root_radius)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive)
open RetainedHorizontalMarkSearch (findMark)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedInteriorRegularTolerance (regularPrecision precision_paid)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftGeneratedReportBound (report_height_positive)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData weightedChargeMass)
open RetainedPerronTurnNormalization (normalizeContour)
open RetainedPrincipalCircleCap (actual_principal_mark)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedPrincipalMarkedResidue (principal_marked_residue_at_later_clock residueReportDenominator
  residue_report_denominator_positive)
open RetainedPrincipalPoleCenter (center)
open RetainedPrincipalReportRightBudget (principal_right_distance_at_report_clocks)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleResidueSampling (residueFold)
open RetainedRectangleRootSelection (crossingBit heightNumerator leftNumerator meshDenominator)
open RetainedReportContourSideBudget (report_contour_side_paid)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRootPhaseSchedule (clock refinement_positive)
open RetainedScheduledOccurrenceContour (kernelPrecision sampleClock sampleClockAt scaleFactor meshFactor)
open RetainedSelectedSignedRectangleClock (selected_height_window)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedUniformRootPhaseCaps (capOfRoots)
open scoped Fm
open RetainedPrincipalMarkedCut (principal_marked_cut_of_certificate)
open RetainedPrincipalReportCenterBound (principal_right_distance_from_center_at)
open scoped Fm

open private phase_budget_at_sample_clock from
  IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalReportCenterBound

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The crossed-root cut.** Every root of the principal split that lies in the closed report
rectangle (`crossingBit = 1`) has real part at most `1/2 + 1/(16 T)`. -/
def markedCut (n₀ y q : PTm n) : Fm PTm n :=
  let h := reportHT y
  let J := reportJT q y
  let T := reportLT n₀
  let R := principalRoots q J T
  let N := reportLeftDivisions R J y h
  let M := reportHeightDivisions R
  let lo := computedBinTable J R false
  let hi := computedBinTable J R true
  let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
    (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
  let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
  let S := meshDenominator N M
  let X := leftNumerator N M a
  let U := heightNumerator J N M b
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let z := entry (s R) i
  let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
  .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z))

/-- The left certificate bit gives the crossed-root cut. -/
theorem cut_of_certificate (n₀ y q : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hcert : Γ ⊢[PRAAx] leftCertificateBit q n₀ y ≐ one) :
    Γ ⊢[PRAAx] markedCut n₀ y q :=
  principal_marked_cut_of_certificate n₀ y q hn hq hcert

/-- The crossed-root cut gives the integer-scale error bound for the pole-corrected right fold at
any paid common grid and clocks. -/
theorem principal_right_paid_of_cut (z n₀ y q H D F K t : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hqn : Γ ⊢[PRAAx] le q n₀)
    (hcut : Γ ⊢[PRAAx] markedCut n₀ y q) :
    let h := reportHT y
    let J := reportJT q y
    let T := reportLT n₀
    let R := principalRoots q J T
    let N := reportLeftDivisions R J y h
    let Q := reportHeightDivisions R
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N Q
    let U := heightNumerator J N Q b
    let P := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U P
    let D' := residueReportDenominator D n₀ y q
    let V := succ ((length P+two)*two*D')
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator P) H V
    let A := F*commonDenominator P
    let right := principalRightFold K y h q J T (A*S) H (A*U)
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V P) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V P S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] le (sampleClock C p B H J y h V P S) K) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right) (center y h)
      (num 5635*(succ (isqrt y)*(T*T))) one) := by
  intro h J T R N Q b S U P B C D' V p A right hF hK hTurn hOld
  let k := succ T
  let d := (two*h)*unit K
  let E := chargeDenominator*(unit k*weightDenominator J)
  let L := ceilingNumerator k y*(num 2304*(weightedChargeMass chargeBody J h q+weightedChargeMass chargeBody J h q))
  let W := (D'*d)*(num 6*E)
  let Aerr := (one*d+phaseBudget y h*D')*(num 6*E)+(E+L)*(D'*d)
  let Rerr := num 323*(T*T)*succ (isqrt y)
  let g := succ (isqrt y)*(T*T)
  have hy := le_trans hn₀ hny
  have hD' : Γ ⊢[PRAAx] le one D' := residue_report_denominator_positive D n₀ y q
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive J))
  have h2h := positive_product _ _ Common.one_le_two (report_smoothing_guards y hy).andE₁
  have hW : Γ ⊢[PRAAx] le one W := positive_product _ _
    (positive_product _ _ hD' (positive_product _ _ h2h (unit_positive K)))
    (positive_product _ _ (Common.one_le_succ (num 5)) hE)
  have ht := (RetainedCrossedRootReportScale.report_dyadic_guards n₀ y hy hyn).andE₁
  have hg : Γ ⊢[PRAAx] le one g := positive_product _ _ (Common.one_le_succ (isqrt y))
    (positive_product _ _ ht ht)
  have hp : Γ ⊢[PRAAx] le (phaseBudget y h) (unit K) :=
    le_trans (phase_budget_at_sample_clock C y h (safetyDenominator R+commonDenominator P) H V J P S
      (le_trans (common_denominator_positive P) (le_add_left _ _)) (Common.one_le_succ _))
      (unit_monotone hOld)
  have side : Γ ⊢[PRAAx] le (E+L) ((num 5310*g)*(num 6*E)) :=
    report_contour_side_paid q n₀ y J hn₀ hy hyn hq hqn
  refine distance_radius_mono _ _ _ _ _ _ hW (le_refl one) ?_
    (principal_right_distance_from_center_at z k n₀ y q H D F K t hn₀ hny hyn hq hWin hH hqn
      hF hK hTurn hOld hcut)
  ipra_le 2 * Groth.ι (LeanProofs.IPRA.Q.mk Γ W) * sl hg +
      Groth.ι (LeanProofs.IPRA.Q.mk Γ (D'*d)) * sl side +
      6 * Groth.ι (LeanProofs.IPRA.Q.mk Γ E) *
        (Groth.ι (LeanProofs.IPRA.Q.mk Γ d) * sl hD' +
          Groth.ι (LeanProofs.IPRA.Q.mk Γ D') *
            (Groth.ι (LeanProofs.IPRA.Q.mk Γ (unit K)) * sl h2h + sl hp))
    using (dsimp only [Aerr, Rerr, W, d, g, E, L, D', h, J, T]; ipra_simps; ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardCut
