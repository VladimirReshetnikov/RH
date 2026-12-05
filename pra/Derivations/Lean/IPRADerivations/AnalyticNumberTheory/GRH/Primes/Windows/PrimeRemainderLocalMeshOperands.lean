import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSignedLocalMean
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTaylorMeanRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerMeanAlignment

/-! The local chart point, the strict-right rational vertex, and the
two independently scheduled observations use the same physical node. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalMeshOperands

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate positive_product qadd)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open GeneratedExponentTables (count)
open PrimeRemainderChartCenter (retainedTable)
open PrimeRemainderOriginalGermJet (principalStage)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage)
open PrimeRemainderRetainedRealChart (vertex)
open PrimeRemainderTaylorMeanRows (pole_shift_at_vertex)
open QuarticTaylorBudgets (termCountFor)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def meshBase (a S : PTm n) : PTm n := pw a (num 3)*S
def meshIncrement (a g S j : PTm n) : PTm n := g*S+j*pw a (num 3)

ipra_subst meshBase
ipra_subst meshIncrement

theorem mesh_base_positive (a S : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (meshBase a S) :=
  positive_product _ _ (pw_one_le ha (num 3)) hS

theorem mesh_increment_positive (a g S j : PTm n) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (meshIncrement a g S j) :=
  le_trans (positive_product _ _ hg hS) (le_add_right _ _)

theorem physical_point_at_ratio (a g S j : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] physicalPoint a g S j ≐ radiusPoint (meshIncrement a g S j) (meshBase a S) := by
  let M := pw a (num 3)
  have hM := pw_one_le ha (num 3)
  exact (qadd_congr (radius_rescale g M S hM hS).eqSymm
    ((radius_rescale j S M hS hM).eqSymm.eqTrans (radius_congr (.eqRefl _) (mul_comm S M)))).eqTrans
    (radius_add_same (g*S) (j*M) (meshBase a S) (mesh_base_positive a S ha hS))

theorem physical_point_at_vertex (J a g S j : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    let b := meshBase a S
    let u := meshIncrement a g S j
    Γ ⊢[PRAAx] qadd (polePoint J) (physicalPoint a g S j) ≐ vertex J (b+u) b :=
  (qadd_congr (.eqRefl _) (physical_point_at_ratio a g S j ha hS)).eqTrans
    (pole_shift_at_vertex J (meshBase a S) (meshIncrement a g S j) (mesh_base_positive a S ha hS))

def chartLogDerivative (C z : PTm n) : PTm n :=
  quotient (GaussianRationalHornerDerivative.evaluate C z) (evaluate C z)

ipra_subst chartLogDerivative

theorem chart_log_derivative_congr (C : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] chartLogDerivative C x ≐ chartLogDerivative C y := by
  ipra_congr (chartLogDerivative (var 0) (var 1) : PTm 2) with [.eqRefl C,h]
    using [subst_chartLogDerivative]

/-- The original stage of the local retained chart is the numerical
stage used by the strict-right logarithmic-derivative report. -/
theorem retained_mesh_log_derivative (q o J s a g S j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    let b := meshBase a S
    let u := meshIncrement a g S j
    Γ ⊢[PRAAx] chartLogDerivative (retainedTable s q o J) (qadd (polePoint J) (physicalPoint a g S j)) ≐
      PrimeRemainderRetainedRealLogDerivative.logDerivative q o J (clock s) (b+u) b :=
  chart_log_derivative_congr (retainedTable s q o J) (physical_point_at_vertex J a g S j ha hS)

/-- Choosing the principal Taylor length by its original report clock
gives the exact regularized principal operand at the same vertex. -/
theorem principal_mesh_log_derivative (q J u a g S j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    let C := PrincipalTaylorSplit.source q J (principalStage q J (reportLength u))
    Γ ⊢[PRAAx] chartLogDerivative C (qadd (polePoint J) (physicalPoint a g S j)) ≐
      PrimeRemainderPrincipalRealLogDerivative.logDerivative q J (reportStage q J u) (b+m) b :=
  chart_log_derivative_congr _ (physical_point_at_vertex J a g S j ha hS)

private theorem chart_at_pole (C d J : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] chartLogDerivative C (polePoint J) ≐ PrimeRemainderChartCenter.logDerivativeAtOne C d J := by
  have derivative := PrincipalRightRawDerivative.derivative_eq_quotient_at_base C (polePoint J) d hC
  unfold chartLogDerivative PrimeRemainderChartCenter.logDerivativeAtOne GaussianRationalFirstOrderPolynomial.slope
  exact qmul_congr derivative (.eqRefl _)

theorem retained_mesh_center (q o J s : PTm n) :
    Γ ⊢[PRAAx] chartLogDerivative (retainedTable s q o J) (polePoint J) ≐
      PrimeRemainderRetainedLogDerivative.logDerivativeAtOne s q o J :=
  (chart_at_pole _ _ J (PrimeRemainderChartCenter.retained_length s q o J)).eqTrans
    (PrimeRemainderRetainedLogDerivative.logarithmic_derivative_readback s q o J).eqSymm

theorem principal_mesh_center (q J u : PTm n) :
    let C := PrincipalTaylorSplit.source q J (principalStage q J (reportLength u))
    Γ ⊢[PRAAx] chartLogDerivative C (polePoint J) ≐
      PrimeRemainderPrincipalLogDerivative.logDerivativeAtOne q J (reportStage q J u) :=
  (chart_at_pole _ _ J (PrincipalTaylorSplit.source_length q J (reportStage q J u))).eqTrans
    (PrimeRemainderPrincipalLogDerivative.logarithmic_derivative_readback q J (reportStage q J u)).eqSymm

private theorem negative_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] qnegative x ≐ qnegative y := by
  ipra_congr (qnegative (var 0) : PTm 1) with [h]

/-- The negative shifted retained logarithmic derivative is compared
with the independently sampled strict-right progression quotient. -/
theorem retained_mesh_against_progression (r p q o J s a g S j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (h3 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 3*meshBase a S))
    (hs : Γ ⊢[PRAAx] le (PrimeRemainderRetainedRealLogDerivative.taylorStage r q o J
      (meshBase a S+meshIncrement a g S j) (meshBase a S)) (clock s))
    (hp : Γ ⊢[PRAAx] le (PrimeRemainderRetainedRealLogDerivative.progressionPrecision r q o
      (meshBase a S+meshIncrement a g S j) (meshBase a S)) p) :
    let x := qadd (polePoint J) (physicalPoint a g S j)
    Γ ⊢[PRAAx] distanceBounded (qnegative (chartLogDerivative (retainedTable s q o J) x))
      (PrimeRemainderRealMeanRows.retained p q o (meshBase a S) (meshIncrement a g S j)) one (unit r) := by
  intro x
  have read := negative_congr (retained_mesh_log_derivative q o J s a g S j ha hS)
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (PrimeRemainderTaylorMeanRows.retained_against_progression r p (clock s) q o J
      (meshBase a S) (meshIncrement a g S j) hq (mesh_base_positive a S ha hS)
      (mesh_increment_positive a g S j hg hS) h3 ho hs hp)

/-- The actual principal shifted operand is compared with the
independently sampled Euler moment and its exact pole subtraction. -/
theorem principal_mesh_against_named_euler (r p q J u a g S j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hS : Γ ⊢[PRAAx] le one S)
    (hNear : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalRealLogDerivative.collarScale q J*meshIncrement a g S j) (meshBase a S))
    (hp : Γ ⊢[PRAAx] le (PrimeRemainderEulerMeanAlignment.principalPrecision r q (meshBase a S)) p)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderEulerMeanAlignment.principalReport r q J
      (meshBase a S) (meshIncrement a g S j)) u) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    let C := PrincipalTaylorSplit.source q J (principalStage q J (reportLength u))
    Γ ⊢[PRAAx] distanceBounded (chartLogDerivative C (qadd (polePoint J) (physicalPoint a g S j)))
      (qsub (radiusPoint b m) (ap2 PrincipalRightVaryingMomentName.nameF p
        (PrincipalRightVaryingMomentName.input q (b+m) b zero zero b zero))) one (unit r) := by
  intro b m C
  exact distance_congr (principal_mesh_log_derivative q J u a g S j ha hS).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (PrimeRemainderPrincipalEulerAlignment.report_against_principal_euler r p q J u b m
      hq (mesh_base_positive a S ha hS) (mesh_increment_positive a g S j hg hS) hNear hp hu)

/-- The physical retained chart's pole term can be replaced by the
separately sampled retained center at its own comparison clock. -/
theorem retained_center_against_observation (r s c q o J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (PrimeRemainderRetainedLogDerivative.quotientClock r q o J) s)
    (hc : Γ ⊢[PRAAx] le (PrimeRemainderRetainedLogDerivative.quotientClock r q o J)
      (PrimeRemainderRetainedLogDerivative.quotientClock c q o J)) :
    Γ ⊢[PRAAx] distanceBounded (chartLogDerivative (retainedTable s q o J) (polePoint J))
      (PrimeRemainderCenterObservation.retainedObservation c q o J) one (unit r) :=
  distance_congr (retained_mesh_center q o J s).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (PrimeRemainderRetainedLogDerivative.logarithmic_derivatives_at_precision r q o J s _ hq ho hs hc)

/-- The center of the scheduled principal chart can be replaced by
the separately sampled principal center at its own report clock. -/
theorem principal_center_against_observation (r u c q J : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock r q J) u)
    (hc : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock r q J)
      (PrimeRemainderPrincipalLogDerivative.quotientClock c q J)) :
    let C := PrincipalTaylorSplit.source q J (principalStage q J (reportLength u))
    Γ ⊢[PRAAx] distanceBounded (chartLogDerivative C (polePoint J))
      (PrimeRemainderCenterObservation.principalObservation c q J) one (unit r) :=
  distance_congr (principal_mesh_center q J u).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (PrimeRemainderPrincipalLogDerivative.logarithmic_derivatives_at_precision r q J u _ hq hu hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalMeshOperands
