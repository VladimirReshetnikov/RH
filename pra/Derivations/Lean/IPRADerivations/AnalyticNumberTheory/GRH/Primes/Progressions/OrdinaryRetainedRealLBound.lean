import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryRealLLogBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowFixedConductorGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Core.OrderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealLogDerivative

/-! Uniform real-axis bounds for the literal retained strided value
used by the nonprincipal factorial Euler product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryRetainedRealLBound

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (zeroCode)
open GaussianRationalHorner
  (qzero qadd canonical canonical_congr canonical_unique ofGaussian_canonical
    ofGaussian ofGaussian_represents zero_represents positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalSyntheticDivision (qone qadd_congr qsub_congr qadd_sub_cancel qzero_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one radius_bounded)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one bounded_radius_mono_den)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QuadraticRightBoxGrid (centeredVertex)
open GeneratedExponentTables (count)
open RawCharacterWeightedPhaseAgreement (ordinate coordinate displacement)
open RetainedLocalEvaluatorAgreement (centeredQuery subst_centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open PrimeRemainderPrincipalRealLogDerivative (center_on_mesh from_pole_increment)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open RetainedTaylorEvaluationName (scheduled clock)
open PrimeWindowFixedConductorGuard (threshold uniformStage scheduled_guard stage_le_uniform)
open PrimeWindowNearOneRawBound (growthRadius growthCap name_bound)
open RawCharacterPrunedSampling (stridedComparisonCost)
open OrdinaryRealLLogBounds (logCap log_bounded)
open CountedDiskMercatorRadialTelescope (logSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ordinate_zero (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] ordinate zero zero B ≐ qzero := by
  change Γ ⊢[PRAAx] ofGaussian zeroCode B ≐ qzero
  exact canonical_unique _ _ _ B (ofGaussian_canonical _ _ hB) qzero_canonical hB
    (ofGaussian_represents _ _ hB) (zero_represents B)

private theorem real_displacement (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] displacement one (succ B) B zero zero B ≐ radiusPoint one B := by
  have coord : Γ ⊢[PRAAx] coordinate (succ B) B zero zero B ≐ radiusPoint (succ B) B :=
    (qadd_congr (.eqRefl _) (ordinate_zero B hB)).eqTrans (qadd_zero_right _ (ofGaussian_canonical _ _ hB))
  have same : Γ ⊢[PRAAx] radiusPoint B B ≐ qone :=
    (radius_congr (one_mul B).eqSymm (one_mul B).eqSymm).eqTrans
      ((radius_rescale one one B (le_refl _) hB).eqTrans radius_one)
  have sum : Γ ⊢[PRAAx] qadd qone (radiusPoint one B) ≐ radiusPoint (succ B) B :=
    (qadd_congr same.eqSymm (.eqRefl _)).eqTrans
      ((radius_add_same B one B hB).eqTrans (radius_congr (succ_eq_add_one B).eqSymm (.eqRefl _)))
  have oneRead : Γ ⊢[PRAAx] GaussianRationalNaturalScale.naturalPoint one ≐ qone :=
    GaussianRationalNaturalScale.natural_point_one
  exact (qsub_congr (coord.eqTrans sum.eqSymm) oneRead).eqTrans
    (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hB))

private theorem real_vertex (J B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] centeredQuery J (succ B) B zero zero B ≐ centeredVertex J B zero (succ B) zero := by
  have read : Γ ⊢[PRAAx] centeredQuery J (succ B) B zero (B*zero) B ≐ centeredQuery J (succ B) B zero zero B := by
    ipra_congr (centeredQuery (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [Prf.eqRefl J, Prf.eqRefl (succ B), Prf.eqRefl B, Prf.eqRefl zero, mul_zero B, Prf.eqRefl B]
      using [subst_centeredQuery]
  exact read.eqSymm.eqTrans (query_eq_vertex J B zero (succ B) zero hB)

private theorem real_vertex_near (J B X : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hX : Γ ⊢[PRAAx] le one X) (hXB : Γ ⊢[PRAAx] le X B) :
    Γ ⊢[PRAAx] distanceBounded (centeredQuery J (succ B) B zero zero B)
      (centeredVertex J one zero one zero) one X := by
  have step : Γ ⊢[PRAAx] centeredVertex J B zero (succ B) zero ≐ centeredVertex J B zero (B+one) zero := by
    ipra_congr (centeredVertex (var 0) (var 1) zero (var 2) zero : PTm 3)
      with [Prf.eqRefl J, Prf.eqRefl B, succ_eq_add_one B]
  have center := (pole_point_eq_vertex (Γ := Γ) J).eqSymm.eqTrans (center_on_mesh J B hB)
  have read : Γ ⊢[PRAAx] qsub (centeredQuery J (succ B) B zero zero B) (centeredVertex J one zero one zero) ≐
      radiusPoint one B :=
    (qsub_congr ((real_vertex J B hB).eqTrans step) center).eqTrans (from_pole_increment J B one hB)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_den hX hXB (radius_bounded one B hB))

private theorem real_raw_source (q o B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] RawCharacterStridedName.source q o (succ B) B zero zero B one (num 16) := by
  have coeff := vertex_ordinate_bound B zero zero hB (zero_le _)
  have read : Γ ⊢[PRAAx] ComplexPhase.coefficient zero (B*zero) B ≐ ComplexPhase.coefficient zero zero B := by
    ipra_congr (ComplexPhase.coefficient (var 0) (var 1) (var 2) : PTm 3)
      with [Prf.eqRefl zero, mul_zero B, Prf.eqRefl B] using [ComplexPhase.subst_coefficient]
  exact .andI hq (.andI ho (.andI hB (.andI (by ipra_le!) (.andI hB
    (.andI (bound_congr read (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one (zero_le one) coeff)) (by ipra_le!))))))

def rawClock (q X : PTm n) :=
  binaryLength (num 6*X)+binaryLength (stridedComparisonCost q one (num 16))

def rawValue (s q o B : PTm n) :=
  ap2 RawCharacterStridedName.nameF s (RetainedFullReportEvaluatorAgreement.rawData q o (succ B) B zero zero B one)

/-- At every late raw observation the retained value at (1+1/B)
has the same reciprocal and magnitude margins, independent of B. -/
theorem value_bounds (s q o J B X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hX : Γ ⊢[PRAAx] le one X) (hThreshold : Γ ⊢[PRAAx] le (threshold q J) X)
    (hXB : Γ ⊢[PRAAx] le X B) (hGrowth : Γ ⊢[PRAAx] le (growthRadius q one) B)
    (hs : Γ ⊢[PRAAx] le (rawClock q X) s) :
    Γ ⊢[PRAAx] lower (rawValue s q o B) one (two*X) ⋏
      bounded (rawValue s q o B) (growthCap q one) one := by
  let r := binaryLength (num 6*X)
  let k := uniformStage q+clock r
  let w := centeredQuery J (succ B) B zero zero B
  let z := scheduled q o J k w
  let y := rawValue s q o B
  have hB := le_trans hX hXB
  have raw := real_raw_source q o B hq ho hB
  have vertex := RetainedCenterVertexCollar.vertex_source q o J B zero (succ B) zero hq ho hB
    (by ipra_le!) (by ipra_le! with [hB]) (zero_le _) (zero_le _)
  have e := real_vertex J B hB
  have disk := bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) vertex.andE₂.andE₂.andE₂
  have taylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J w :=
    .andI vertex.andE₁ (.andI vertex.andE₂.andE₁
      (.andI (canonical_congr e vertex.andE₂.andE₂.andE₁) disk))
  have agreement := RetainedFullReportEvaluatorAgreement.cross_agreement q o J (succ B) B zero zero B one (.andI raw disk)
  have low := (scheduled_guard q o J k w X taylor hThreshold
    (le_trans (stage_le_uniform q o ho) (le_add_right _ _)) (real_vertex_near J B X hB hX hXB)).andE₁
  have later : Γ ⊢[PRAAx] le r s := le_trans (le_add_right _ _) hs
  have comparison := RetainedFullReportEvaluatorAgreement.scheduled_against_raw r s q o J k w _
    taylor agreement later (le_add_left _ _)
  have hD := positive_product _ _ Common.one_le_two hX
  have pay : Γ ⊢[PRAAx] le (num 3*(two*X)) (one*unit r) :=
    le_congr (by ipra_ring) (one_mul _).eqSymm (binary_length_correct (num 6*X)).andE₁
  have dist : Γ ⊢[PRAAx] distanceBounded z y one (two*X) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive r) hD pay comparison
  have base := PrincipalRawPoleSample.lower_weaken z (one+one) (two*X) one X hD hX
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) low
  have margin := lower_after_error z y one one (two*X) (le_refl _) hD base dist
  have displacementBound : Γ ⊢[PRAAx]
      bounded (displacement one (succ B) B zero zero B) one (growthRadius q one) :=
    bound_congr (real_displacement B hB).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_den (Common.one_le_succ _) hGrowth (radius_bounded one B hB))
  have upper := name_bound s q o (succ B) B zero zero B one (num 16) raw
    (by ipra_le!) displacementBound (le_trans (le_add_left _ _) hs)
  exact .andI margin upper

/-- Both signs of the nonprincipal logarithm are paid by one uniform
cap depending only on the conductor and the fixed guard threshold. -/
theorem retained_log_bounded (p s q o J B X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hX : Γ ⊢[PRAAx] le one X) (hThreshold : Γ ⊢[PRAAx] le (threshold q J) X)
    (hXB : Γ ⊢[PRAAx] le X B) (hGrowth : Γ ⊢[PRAAx] le (growthRadius q one) B)
    (hs : Γ ⊢[PRAAx] le (rawClock q X) s) :
    Γ ⊢[PRAAx] bounded (logSample p (rawValue s q o B)) (logCap (growthCap q one) (two*X)) one := by
  have bounds := value_bounds s q o J B X hq ho hX hThreshold hXB hGrowth hs
  exact log_bounded p _ _ _ (positive_product _ _ Common.one_le_two hX) bounds.andE₁ bounds.andE₂

#print axioms retained_log_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryRetainedRealLBound
