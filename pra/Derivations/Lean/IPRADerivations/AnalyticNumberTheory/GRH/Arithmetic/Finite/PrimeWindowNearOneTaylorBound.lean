import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneRawBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement

/-! The raw near-one logarithmic bound transfers to the scheduled
retained Taylor polynomial, uniformly in its original stage. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneTaylorBound

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale oneCode eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusNumerator radius_represents)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same)
open GaussianRationalHorner (represents ofGaussian_represents qadd_represents represents_rescale represents_congr)
open GaussianRationalMetric (bounded qsub_represents bounded_of_cleared)
open GaussianRationalNaturalScale (natural_point_represents)
open GaussianRootAlgebra (equal_of_values re_sub im_sub re_add im_add re_scale im_scale re_one im_one)
open GaussianRootSchedule (binaryLength)
open PrimeWindowNearOneRawBound (growthRadius growthCap name_bound)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterPrunedSampling (stridedComparisonCost)
open RawCharacterWeightedPhaseAgreement (displacement coordinate ordinate)
open RetainedAxisGridDistance (axisDisplacement withinAxis)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Allow the raw value bound and a fixed Taylor-to-raw error. -/
def valueCap (q R : PTm n) := num 3+growthCap q R

/-- At the original mesh denominator, the raw displacement from one
is represented by the integer displacement of the report vertex. -/
theorem displacement_represents (S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (displacement one i S j (S*H) S) (axisDisplacement S H i j) S := by
  let Y := S*H
  let P := ComplexPhase.numerator j Y
  let C := coordinate i S j Y S
  have hImag : Γ ⊢[PRAAx] represents (ordinate j Y S) P S := ofGaussian_represents _ _ hS
  have hC : Γ ⊢[PRAAx] represents C (ComplexLogarithmRemainder.add (radiusNumerator i) P) S :=
    qadd_represents _ _ _ _ _ hS (radius_represents _ _ hS) hImag
  have hOne := represents_rescale _ _ _ S (natural_point_represents (Γ := Γ) one)
  have hA := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul S) hOne
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (ComplexLogarithmRemainder.add (radiusNumerator i) P)
        (scale S (scale one oneCode))) (axisDisplacement S H i j) := by
    apply equal_of_values
    · rw [re_sub,re_add,re_scale,re_scale,re_one]
      simp only [radiusNumerator,P,ComplexPhase.numerator,axisDisplacement,eval_re_code]
      simp only [ZT.ofNat,ZT.toZ]
      ipra_simps
      ring
    · rw [im_sub,im_add,im_scale,im_scale,im_one]
      simp only [radiusNumerator,P,ComplexPhase.numerator,axisDisplacement,eval_im_code,Y]
      simp only [ZT.ofNat,ZT.toZ]
      ipra_simps
      ring
  exact represents_congr (.eqRefl _) e (.eqRefl _) (qsub_represents _ _ _ _ S hS hC hA)

/-- The exact squared radius guard gives the displacement bound used
by the raw Dirichlet series. -/
theorem displacement_bound (S H i j D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] withinAxis S H i j D) :
    Γ ⊢[PRAAx] bounded (displacement one i S j (S*H) S) one D :=
  bounded_of_cleared _ _ _ _ _ hS hD (displacement_represents S H i j hS)
    (le_congr (.eqRefl _) (by ipra_ring) h)

private theorem transfer (q o J k a b u v D R z : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q o a b u v D R (num 16))
    (hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J z)
    (hAgree : Γ ⊢[PRAAx] GaussianNameEquivalence.crossEquivalent
      RetainedTaylorEvaluationName.nameF RawCharacterStridedName.nameF
      (RetainedTaylorEvaluationName.data q o J z)
      (RetainedFullReportEvaluatorAgreement.rawData q o a b u v D R))
    (hab : Γ ⊢[PRAAx] le b (two*a))
    (hNear : Γ ⊢[PRAAx] bounded (displacement one a b u v D) one (growthRadius q R))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock zero) k) :
    Γ ⊢[PRAAx] bounded (RetainedTaylorEvaluationName.scheduled q o J k z) (valueCap q R) one := by
  let s := binaryLength (stridedComparisonCost q R (num 16))
  let X := RetainedTaylorEvaluationName.scheduled q o J k z
  let Y := ap2 RawCharacterStridedName.nameF s
    (RetainedFullReportEvaluatorAgreement.rawData q o a b u v D R)
  have near := RetainedFullReportEvaluatorAgreement.scheduled_against_raw zero s q o J k z _
    hTaylor hAgree (zero_le s) hk
  have dist := distance_congr (.eqRefl X) (.eqRefl Y) (.eqRefl _) (pw_zero two) near
  exact norm_from_distance_same (le_refl one) dist
    (name_bound s q o a b u v D R (num 16) h hab hNear (le_refl s))

/-- Arbitrary rational coordinates on the common chart use the same
bound at every scheduled Taylor stage above the fixed observation floor. -/
theorem scheduled_bound (q o J k a b u v D R : PTm n)
    (h : Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source q o J a b u v D R)
    (hab : Γ ⊢[PRAAx] le b (two*a))
    (hNear : Γ ⊢[PRAAx] bounded (displacement one a b u v D) one (growthRadius q R))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock zero) k) :
    Γ ⊢[PRAAx] bounded
      (RetainedTaylorEvaluationName.scheduled q o J k (centeredQuery J a b u v D)) (valueCap q R) one :=
  transfer q o J k a b u v D R _ h.andE₁
    (RetainedFullReportEvaluatorAgreement.taylor_source q o J a b u v D R h)
    (RetainedFullReportEvaluatorAgreement.cross_agreement q o J a b u v D R h) hab hNear hk

/-- The scheduled value at a report vertex in the original near-one disk. -/
theorem vertex_bound (q o J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hNear : Γ ⊢[PRAAx] withinAxis S H i j (growthRadius q H))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock zero) k) :
    Γ ⊢[PRAAx] bounded (RetainedTaylorEvaluationName.scheduled q o J k (centeredVertex J S H i j))
      (valueCap q H) one := by
  let z := centeredVertex J S H i j
  have hLeft : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans hl (by ipra_le 30 * sl (zero_le i))
  have hRoof : Γ ⊢[PRAAx] le S ((two*num 16)*i) :=
    le_congr (.eqRefl _) (by ipra_ring) hLeft
  have hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q o i S j (S*H) S H (num 16) :=
    .andI hq (.andI ho (.andI hS (.andI hRoof (.andI hS
      (.andI (RetainedWideVertexAgreement.vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have ord := le_congr (.eqRefl _) (congrMul (.eqRefl _) (mul_comm S H)) hj
  have disk := RightGridVertexTranslation.centered_vertex_inner_disk J S H i j hS hLeft hr ord hH
  have qv := RetainedWideVertexAgreement.query_eq_vertex J S H i j hS
  have vBound := RetainedReportVertexAgreement.equivalent_inner_radius J z disk
  have qBound := GaussianRationalReciprocal.bound_congr qv.eqSymm (.eqRefl _) (.eqRefl _) vBound
  have near := displacement_bound S H i j _ hS (Common.one_le_succ _) hNear
  have cap := scheduled_bound q o J k i S j (S*H) S H (.andI hRaw qBound) hl near hk
  have ev : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.scheduled q o J k (centeredQuery J i S j (S*H) S) ≐
      RetainedTaylorEvaluationName.scheduled q o J k z :=
    GaussianRationalTranslation.evaluate_congr (.eqRefl _) qv
  exact GaussianRationalReciprocal.bound_congr ev (.eqRefl _) (.eqRefl _) cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneTaylorBound
