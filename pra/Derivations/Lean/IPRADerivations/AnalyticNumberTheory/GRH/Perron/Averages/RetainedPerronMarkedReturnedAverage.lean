import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronPrimeAverageError
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedNonprincipalCircleCap
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronReturnedClock
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronScheduledAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronCommonClosureMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronTurnNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerFold
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedSignedRectangleClock
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Compare the original marked right contour to the sampled prime-power average. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMarkedReturnedAverage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength)
open RetainedPerronPrimeAverageError (sampled_average_against_literal_primes)
open RetainedPerronPrimeCutoff (sampledPrimeSum)
open GaussianRationalHorner (qadd_canonical)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedNonprincipalCircleCap (actual_nonprincipal_mark)
open RetainedPerronCommonClosureMesh (commonClosureRefinement)
open RetainedPerronCommonCutoffClocks (commonTurnPrecision commonRefinementBudgetAtHeight)
open RetainedPerronComputedCutoffRows (refinementAtHeight refined_window_geometry_at_height_with_refinement)
open RetainedPerronMixedGeometry (closingPrecisionAtHeight)
open RetainedPerronMixedPayments (closingHeight closingWindingIndex)
open RetainedPerronReturnedClock (returnedMarkedObservation returned_marked_observation_paid)
open RetainedPerronScheduledAverage (scheduled_perron_average_at_height_with_clocks)
open RetainedPerronTurnNormalization (normalizeContour normalize_contour_distance)
open RetainedPrimePowerEulerName (shell)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleMeshCap (sizeBase)
open RetainedRectangleRootSelection (meshDenominator heightNumerator)
open RetainedRightContourIntegration (quotientSample)
open RetainedRightContourRootSum (retained_right_height)
open RetainedRightContourValueTransfer (valueClock)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedRightReturnedEulerFold (returned_root_window_euler_error_at)
open RetainedRightReturnedEulerQuotient (comparisonStage original_split_floor)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem original_mesh_positive (R J y h : PTm n) :
    Γ ⊢[PRAAx] le one (meshDenominator (reportLeftDivisions R J y h) (reportHeightDivisions R)) := by
  unfold meshDenominator reportLeftDivisions reportHeightDivisions safetyDenominator sizeBase
  ipra_metric_pos

/-- Compare the normalized root quotient to the sampled prime-power average on
a paid mesh and at the supplied row-weight and full-turn precisions.
The selected height is that of the computed mark on the original successful split. -/
theorem computed_marked_right_average_with_clocks (v y h q o z K F t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let k := comparisonStage (succ (succ (valueClock v' y h H))) q J
    let C := entry (block q) o
    let R := roots (sndT C) q (fstT C) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M mark
    let T := closingWindingIndex s v'
    let p := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let A := commonClosureRefinement J J S₀ U₀ F
    (Γ ⊢[PRAAx] le p K) →
    (Γ ⊢[PRAAx] le (commonRefinementBudgetAtHeight p y h G J J S₀ U₀ H T (dyadic (shell s))) F) →
    (Γ ⊢[PRAAx] le (commonTurnPrecision p y h G J J S₀ H T (dyadic (shell s))) t) →
    (Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample K y h q o J k (A*S₀) H (A*U₀)))
      (sampledAverage s y h q o) one (unit v)) := by
  intro v' b s J H k C R N M mark S₀ U₀ T p G A hK hF ht
  let r := succ (succ (valueClock v' y h H))
  let S := A*S₀
  let U := A*U₀
  have hk := original_split_floor r q J k (le_succ_self (Γ := Γ) k)
  have status := split_success q o J k hq ho hk
  have marks : Γ ⊢[PRAAx] le mark M := (actual_nonprincipal_mark q o J k hq ho hk).andE₁
  have band := selected_height_interval J N M mark marks
  have hS₀ : Γ ⊢[PRAAx] le one S₀ := original_mesh_positive R J y h
  have hH : Γ ⊢[PRAAx] le H (J+num 8) := by
    dsimp only [H]
    ipra_le!
  have geo := refined_window_geometry_at_height_with_refinement s p y h G J J S₀ U₀ H T F hS₀ band.andE₂ hF
  have time := returned_marked_observation_paid (Γ := Γ) b y h v'
  have root := returned_root_window_euler_error_at v' s K y h q o J k S H U hy hh hq ho
    geo.andE₁ hH geo.andE₂ status time.andE₂ (le_succ_self k)
  have read := retained_right_height K y h q o J k S H U hq ho geo.andE₁ hH hk geo.andE₂ status
  have sample := scheduled_perron_average_at_height_with_clocks s y h q o J S₀ U₀ H v' z K F t
    hq ho hy hh hS₀ time.andE₁ band.andE₁ band.andE₂ band.andE₂ hK hF ht
  have canonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (sampledAverage s y h q o) := by
    unfold sampledAverage RetainedPrimeAverageUnsmoothing.smoothed
    exact qadd_canonical _ _
  refine normalize_contour_distance t z (quotientSample K y h q o J k S H U) (sampledAverage s y h q o)
    one (unit v) (unit_positive v) canonical ?_
  have _h2 : Γ ⊢[PRAAx] unit v' ≐ unit v*two := pw_succ two v
  ipra_metric_chain [read.eqSymm, root, sample] with [_h2]

theorem computed_marked_right_average_with_refinement (v y h q o z K F : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let k := comparisonStage (succ (succ (valueClock v' y h H))) q J
    let C := entry (block q) o
    let R := roots (sndT C) q (fstT C) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M mark
    let T := closingWindingIndex s v'
    let p := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let A := commonClosureRefinement J J S₀ U₀ F
    let t := commonTurnPrecision p y h G J J S₀ H T (dyadic (shell s))
    (Γ ⊢[PRAAx] le p K) →
    (Γ ⊢[PRAAx] le (commonRefinementBudgetAtHeight p y h G J J S₀ U₀ H T (dyadic (shell s))) F) →
    (Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample K y h q o J k (A*S₀) H (A*U₀)))
      (sampledAverage s y h q o) one (unit v)) := by
  intro v' b s J H k C R N M mark S₀ U₀ T p G A t hK hF
  exact computed_marked_right_average_with_clocks v y h q o z K F t hq ho hy hh hK hF (le_refl _)

/-- The computed original horizontal mark on the actual successful split
gives a normalized right quotient within the requested dyadic tolerance
of the sampled smoothed prime-power average. -/
theorem computed_marked_right_average (v y h q o z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let k := comparisonStage (succ (succ (valueClock v' y h H))) q J
    let C := entry (block q) o
    let R := roots (sndT C) q (fstT C) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M mark
    let T := closingWindingIndex s v'
    let p := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let A := refinementAtHeight s p y h G J J S₀ U₀ H T
    let t := commonTurnPrecision p y h G J J S₀ H T (dyadic (shell s))
    Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample p y h q o J k (A*S₀) H (A*U₀)))
      (sampledAverage s y h q o) one (unit v) :=
  computed_marked_right_average_with_refinement v y h q o z _ _ hq ho hy hh
    (le_refl _) (le_refl _)

/-- Read the same marked right edge against the original literal prime sum.
The error includes the finite unsmoothing and proper-power contributions. -/
theorem computed_marked_right_prime_sum (v y h q o z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let k := comparisonStage (succ (succ (valueClock v' y h H))) q J
    let C := entry (block q) o
    let R := roots (sndT C) q (fstT C) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M mark
    let T := closingWindingIndex s v'
    let p := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let A := refinementAtHeight s p y h G J J S₀ U₀ H T
    let t := commonTurnPrecision p y h G J J S₀ H T (dyadic (shell s))
    let L := binaryLength y
    let P := h*(num 65*binaryLength (y+h))+(succ (succ (isqrt y)*succ L))*(num 65*L)
    Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample p y h q o J k (A*S₀) H (A*U₀)))
      (sampledPrimeSum s y q o) (num 64+P*unit v) (unit v*num 64) := by
  let b := pw (y+h) (num 3)+pw y (num 3)
  let s := returnedMarkedObservation b y h (succ v)
  have marked := computed_marked_right_average v y h q o z hq ho hy hh
  have primes := sampled_average_against_literal_primes s y h q o hq ho hh
  ipra_metric_chain [marked, primes]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMarkedReturnedAverage
