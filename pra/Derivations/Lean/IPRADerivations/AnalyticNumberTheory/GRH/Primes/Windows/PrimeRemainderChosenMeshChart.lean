import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeshRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeshStageRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCorrectedLeadingBound

/-! Choose the original corrected chart and its leading coefficient
budget using the fine mesh, before any coarse geometric denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChosenMeshChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate)
open GaussianNamedNaturalScale (scaled_bound)
open GaussianRationalL1 (baseBound initial_bounded)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (natScale)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderCenterClock (comparisonClock)
open PrimeRemainderCenterName (source)
open PrimeRemainderCorrectedLeadingBound (chartLeadingCap corrected_leading_bound)
open PrimeRemainderCorrectedLocalPolynomial (correctedPolynomial corrected_polynomial_length)
open PrimeRemainderCorrectedNamedChart (nameClock)
open PrimeRemainderEulerMeanAlignment (principalPrecision)
open PrimeRemainderFineMeshChartClock (meshStage)
open PrimeRemainderFineMeshCorrectedChart (degree_paid named_mean_against_corrected_polynomial_at_mesh)
open PrimeRemainderFineMeshPrincipalClock (principalMeshStage)
open PrimeRemainderFineMeshRadius (chart_center_floors coarseFloor fineFloor radius_floors_at_mesh)
open PrimeRemainderFineMeshStageRetiming (retimingPrecision transformed_observation_against_chart_stage)
open PrimeRemainderFineNamedMean (namedTarget)
open PrimeRemainderFixedGapMesh (meshPrecision logClock)
open PrimeRemainderLocalMeshOperands (meshBase)
open PrimeRemainderLocalPolynomialClock (localCenterStage ordinals_ready_at_stage)
open PrimeRemainderOriginalGermJet (principalStage)
open PrimeRemainderPrincipalLogDerivative (reportLength report_length_large report_stage_late)
open PrimeRemainderSignedLocalMean (tailCost)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrimeRemainderVariableFiniteTransform (transformedObservation workingPrecision)
open PrincipalRightVaryingMomentName (momentClock)
open RetainedTaylorEvaluationName (clock clock_cofinal)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localChartClock (q d J a g Q K : PTm n) : PTm n :=
  meshStage (nameClock q a Q K) q d J a g Q (succ K)+(localCenterStage q d J+K)

def chartReportClock (q J a g Q K : PTm n) : PTm n :=
  principalMeshStage (nameClock q a Q K) q J a g Q (succ K)+K

/-- The error after retiming is paid at denominator Q^(K+1). -/
def retimingFloor (q a Q K : PTm n) : PTm n :=
  retimingPrecision (succ (binaryLength (pw Q (succ K)))) q a

def namedRetainedClock (q d J a g Q K : PTm n) : PTm n :=
  meshStage (nameClock q a Q K) q d J a g Q (succ K)+retimingFloor q a Q K

def namedPrincipalClock (q a Q K : PTm n) : PTm n :=
  principalPrecision (nameClock q a Q K) q (meshBase a Q)+retimingFloor q a Q K

def centerClock (q J a Q K : PTm n) : PTm n := comparisonClock (nameClock q a Q K) q J

def chart (q d J a g Q K : PTm n) : PTm n :=
  let u := chartReportClock q J a g Q K
  let s := localChartClock q d J a g Q K
  correctedPolynomial q d J (reportLength u) s s a g K

theorem chart_length (q d J a g Q K : PTm n) :
    Γ ⊢[PRAAx] length (chart q d J a g Q K) ≐ succ K :=
  corrected_polynomial_length _ _ _ _ _ _ _ _ _

/-- The original numerical leading bound is determined together with
the chosen chart, with no coarse-grid data. -/
theorem leading_bound (q d J a g Q K : PTm n) :
    let z := natScale (fact K) (entry (chart q d J a g Q K) zero)
    let L := baseBound z
    Γ ⊢[PRAAx] bounded z (positivePart (numeratorOf L)) (denominatorOf L) :=
  initial_bounded _

/-- The actual chosen chart's moment coefficient has a bound fixed
before the physical scale and either mesh denominator are chosen. -/
theorem uniform_leading_bound (q d J a g Q K : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (centerPaid : Γ ⊢[PRAAx] le (coarseFloor q d J g) (pw a (num 3))) :
    Γ ⊢[PRAAx] bounded (natScale (fact K) (entry (chart q d J a g Q K) zero))
      (fact K*chartLeadingCap q d J K) one := by
  let u := chartReportClock q J a g Q K
  let s := localChartClock q d J a g Q K
  let L := reportLength u
  dsimp only [source] at hSrc
  ipra_rcases hSrc as ⟨qPositive, dPrime, hdPar, hCoprime⟩
  have qdPositive : Γ ⊢[PRAAx] le one (q*d) := by ipra_le! with [qPositive, mul_le_mul_left q dPrime.andE₁]
  have stageCenter : Γ ⊢[PRAAx] le (localCenterStage q d J) s := by ipra_le! using [s, localChartClock]
  ipra_rcases ordinals_ready_at_stage q d J s s qPositive dPrime hdPar hCoprime stageCenter stageCenter as
    ⟨ord1, ord2⟩
  have orderS : Γ ⊢[PRAAx] le K s := by ipra_le! using [s, localChartClock]
  have principalOrder := degree_paid q J (principalStage q J L) K
    (le_trans (le_add_left _ _) (report_stage_late q J u qPositive))
  have baseOrder := degree_paid q J (clock s) K (le_trans orderS (clock_cofinal s))
  have twistOrder := degree_paid (q*d) J (clock s) K (le_trans orderS (clock_cofinal s))
  ipra_rcases chart_center_floors q d J a g centerPaid as ⟨c1, c2, c3⟩
  have leading := corrected_leading_bound q d J L s s a g K qPositive (Common.pos_of_one_le qPositive)
    (Common.pos_of_one_le qdPositive) (report_length_large u) ha principalOrder baseOrder twistOrder
    (by ipra_le! with [c1]) (by ipra_le! with [c2]) (by ipra_le! with [c3]) ord1 ord2
  exact scaled_bound (fact K) (entry (chart q d J a g Q K) zero) (chartLeadingCap q d J K) leading

/-- The fixed named stages attached to the chosen chart give its exact
corrected polynomial comparison at every vertex through order K. -/
theorem named_against_chart_at_vertex (q d J a g Q K j : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hQ : Γ ⊢[PRAAx] le one Q) (hj : Γ ⊢[PRAAx] le j K)
    (hA : Γ ⊢[PRAAx] le (coarseFloor q d J g) (pw a (num 3)))
    (hFine : Γ ⊢[PRAAx] le (fineFloor q d J K) Q) :
    let s := namedRetainedClock q d J a g Q K
    let v := namedPrincipalClock q a Q K
    let c := centerClock q J a Q K
    Γ ⊢[PRAAx] distanceBounded (namedTarget s v c q d J a g Q j)
      (evaluate (chart q d J a g Q K) (radiusPoint j Q))
      (one+(tailCost q d J K K+pw K (succ K))) (pw Q (succ K)) := by
  intro s v c
  let r := nameClock q a Q K
  let N := principalMeshStage r q J a g Q (succ K)
  let u := chartReportClock q J a g Q K
  let t := localChartClock q d J a g Q K
  dsimp only [source] at hSrc
  ipra_rcases hSrc as ⟨hq, hd, hpar, hcop⟩
  ipra_rcases radius_floors_at_mesh q d J a g Q K j hq hj hA hFine as ⟨r1, r2, r3⟩
  have clockBase : Γ ⊢[PRAAx] le (meshStage r q d J a g Q (succ K)) t := by ipra_le! using [t, localChartClock]
  have clockCenter : Γ ⊢[PRAAx] le (localCenterStage q d J) t := by ipra_le! using [t, localChartClock]
  have degreeBase : Γ ⊢[PRAAx] le K t := by ipra_le! using [t, localChartClock]
  exact named_mean_against_corrected_polynomial_at_mesh r s v c q d J u t t a g Q K j K
    hq hd hpar hcop ha hg hQ hj r1 r2 r3 clockBase clockBase (le_add_right _ _) (le_add_right _ _)
    (le_add_right N K) (le_refl c) clockCenter clockCenter (le_add_left K N) degreeBase degreeBase (le_refl r)

/-- A separately scheduled fixed-gap finite Euler observation reaches
the chosen chart after both names have been retimed. -/
theorem finite_against_chart_at_vertex (q d J a g Q K j X floor p s v : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hQ : Γ ⊢[PRAAx] le one Q) (hj : Γ ⊢[PRAAx] le j K)
    (hA : Γ ⊢[PRAAx] le (coarseFloor q d J g) (pw a (num 3)))
    (hFine : Γ ⊢[PRAAx] le (fineFloor q d J K) Q)
    (hs : Γ ⊢[PRAAx] le (meshPrecision (workingPrecision (succ (binaryLength (pw Q (succ K)))) a) q d a g Q (succ K)) s)
    (hsLater : Γ ⊢[PRAAx] le (retimingFloor q a Q K) s) (hv : Γ ⊢[PRAAx] le s v)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (pw a (num 3))) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (pw a (num 3)) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s a Q X) p) :
    Γ ⊢[PRAAx] distanceBounded (transformedObservation q d J a g Q j X floor p (centerClock q J a Q K))
      (evaluate (chart q d J a g Q K) (radiusPoint j Q))
      (one+(one+(tailCost q d J K K+pw K (succ K)))) (pw Q (succ K)) := by
  let D := pw Q (succ K)
  let r := binaryLength D
  let c := centerClock q J a Q K
  let pChart := namedRetainedClock q d J a g Q K
  let vChart := namedPrincipalClock q a Q K
  have original := named_against_chart_at_vertex q d J a g Q K j hSrc ha hg hQ hj hA hFine
  have finite := transformed_observation_against_chart_stage r q d J a g Q (succ K) j X floor p c s v pChart vChart
    hSrc ha hg hQ (Order.lt_succ_of_le hj) hs hX hf hp hv hsLater (le_add_left _ _) (le_add_left _ _)
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos [hQ] using [D]
  exact distance_triangle_same _ _ _ _ _ _ hD
    (distance_radius_mono _ _ _ _ _ _ (by ipra_pos) hD (mul_le_mul_left one (binary_length_correct D).andE₁)
      finite) original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChosenMeshChart
