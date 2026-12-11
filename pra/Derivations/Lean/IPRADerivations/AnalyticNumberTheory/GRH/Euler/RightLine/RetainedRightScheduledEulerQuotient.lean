import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightScheduledQuotientComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightOriginalLogDerivative
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Quantitative comparison of the literal scheduled right quotient with the original Euler observation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_rescale)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (product_distance)
open GaussianNameEquivalence (cross_to_diagonal diagonal_at)
open GaussianNameRingLaws (negativeData negativeF negative_sample_error)
open GaussianNamedSmallPerturbationTransport (productClock product_at recode_fixed)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalLowerBounds (lower name_lower)
open GaussianRationalMetric (distanceBounded qnegative qnegative_canonical)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (qzero_add)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRightDerivativeUniformStage (uniformStage)
open RetainedRightNamedEulerDerivative (dirichletVertex eulerVertex)
open RetainedRightNamedLogDerivative (logarithmicDerivativeData logarithmicDerivativeF)
open RetainedRightOrdinateDifference (right_vertex_admitted)
open RetainedRightOriginalLogDerivative (original_logarithmic_derivative_euler_cross)
open RetainedRightRawApartness (raw_lower)
open RetainedRightScheduledQuotientComparison (scheduled_quotient_against_observations)
open RetainedRightStridedPrefixDifference (rawVertex right_vertex_source)
open RetainedRightTaylorDerivativeCofinality (derivativeClock)
open RetainedRightTaylorDerivativeName (sample source)
open RetainedRightTaylorDerivativeStability (derivative)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This uniform numerator pays the scheduled quotient and both
canonical observations, with no dependence on the right vertex. -/
def comparisonCost (q J : PTm n) : PTm n := num 29+num 448*derivativeCap q J

ipra_subst comparisonCost [RetainedTaylorUniformDerivativeBound.subst_derivativeCap,PTm.subst_num]

private theorem observation_quotient_against_name (s q o J S H j : PTm n)
    (h : Γ ⊢[PRAAx] source q o J S H j) (hs : Γ ⊢[PRAAx] le (num 6) s) :
    Γ ⊢[PRAAx] distanceBounded (quotient (sample s q o J S H j) (rawVertex s q o S H j))
      (ap2 logarithmicDerivativeF s (logarithmicDerivativeData q o J S H j (num 3)))
      (num 8+num 64*derivativeCap q J) (unit s) := by
  let D := RetainedRightTaylorDerivativeName.nameF
  let R := RawCharacterStridedName.nameF
  let I := GaussianNameReciprocal.nameF R
  let d := RetainedRightTaylorDerivativeName.data q o J S H j
  let y := dirichletVertex q o S H j
  let x := GaussianNameReciprocal.nameData (num 3) y
  let p := productClock D I d x s
  let k := exponent (GaussianNameReciprocal.modulus (num 3)) p
  let t := k+GaussianNameReciprocal.anchor (num 3)
  have h' := h
  unfold source at h
  ipra_rcases h as ⟨⟨hq, ho⟩, hS, hj', hH⟩
  have hj := le_of_lt hj'
  have hp : Γ ⊢[PRAAx] le s p := le_add_right _ _
  have ht : Γ ⊢[PRAAx] le s t := le_trans hp
    (le_trans (show Γ ⊢[PRAAx] le p k from le_add_right _ _) (le_add_right _ _))
  have hu := unit_positive (Γ := Γ) s
  have h5 : Γ ⊢[PRAAx] le (num 5) s := by ipra_le! with [hs]
  have h8 : Γ ⊢[PRAAx] le one (num 8) := by ipra_pos
  have rawSrc := right_vertex_source q o S H j hq ho hS hj
  have base := RawCharacterStridedName.sample_at (Γ := Γ) s q o (two*S) S j (S*H) S H (num 16)
  have later := RawCharacterStridedName.sample_at (Γ := Γ) t q o (two*S) S j (S*H) S H (num 16)
  have nearRaw : Γ ⊢[PRAAx] distanceBounded (rawVertex s q o S H j) (rawVertex t q o S H j) one (unit s) :=
    distance_symmetric _ _ _ _ hu (distance_congr later.eqSymm base.eqSymm (.eqRefl _) (.eqRefl _)
      (RawCharacterStridedName.later_sample s t q o (two*S) S j (S*H) S H (num 16) rawSrc ht))
  have loBase := name_lower (rawVertex s q o S H j) one (num 8) (le_refl one) h8 (raw_lower s q o S H j hq ho hS hj h5)
  have loLater := name_lower (rawVertex t q o S H j) one (num 8) (le_refl one) h8
    (raw_lower t q o S H j hq ho hS hj (le_trans h5 ht))
  have inverseRead : Γ ⊢[PRAAx] ap2 I p x ≐ reciprocal (rawVertex t q o S H j) :=
    (GaussianNameReciprocal.name_at R (num 3) y p).eqTrans (recode_fixed _ (reciprocal_canonical _))
  have nearReciprocal := distance_congr (.eqRefl _) inverseRead.eqSymm
    (by ipra_ring : Γ ⊢[PRAAx] num 8*num 8*one ≐ num 64) (.eqRefl _)
    (GaussianNameReciprocal.inverse_distance_two _ _ _ _ _ _ h8 h8 hu loBase loLater nearRaw)
  have laterDer := RetainedRightTaylorDerivativeName.sample_at (Γ := Γ) p q o J S H j
  have nearDerivative := distance_congr (.eqRefl _) laterDer.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hu (RetainedRightTaylorDerivativeName.sample_later s p q o J S H j h' hp))
  have derCap := bound_congr laterDer.eqSymm (.eqRefl _) (.eqRefl _)
    (scheduled_derivative_bounded q o J (derivativeClock p q J S H) _
      (Common.pos_of_one_le hq) ho (right_vertex_admitted J S H j hS hj hH).andE₂)
  exact distance_congr (.eqRefl _) (product_at D I d x s).eqSymm (by ipra_ring) (.eqRefl _)
    (product_distance _ _ _ _ _ _ _ _ _ hu nearDerivative nearReciprocal
      (GaussianNameReciprocal.inverse_bound _ _ h8 loBase) derCap)

/-- The original scheduled quotient compares with the negative literal
Euler name sample, with a numerator uniform over the original right edge. -/
theorem scheduled_quotient_against_euler_sample (s q o J k S H j : PTm n)
    (h : Γ ⊢[PRAAx] source q o J S H j)
    (hs : Γ ⊢[PRAAx] le (num 6) s)
    (hk : Γ ⊢[PRAAx] le (uniformStage s q J) k) :
    let z := centeredVertex J S H (two*S) j
    let value := scheduled q o J k z
    Γ ⊢[PRAAx] lower value one (num 16) ⋏
      distanceBounded (quotient (derivative q o J k z) value)
        (qnegative (ap2 RetainedPrimePowerEulerName.nameF s (eulerVertex q o S H j)))
        (comparisonCost q J) (unit s) := by
  intro z value
  let E := RetainedPrimePowerEulerName.nameF
  let e := eulerVertex q o S H j
  let d := logarithmicDerivativeData q o J S H j (num 3)
  have h' := h
  unfold source at h
  ipra_rcases h as ⟨⟨hq, ho⟩, hS, hj, hH⟩
  ipra_rcases scheduled_quotient_against_observations s q o J k S H j hq ho hS hj hH hs hk as ⟨edge1, edge2⟩
  have near := observation_quotient_against_name s q o J S H j h' hs
  have diag := diagonal_at logarithmicDerivativeF (negativeF E) d (negativeData e) s
    (cross_to_diagonal _ _ _ _ (original_logarithmic_derivative_euler_cross q o J S H j h'))
  have sign := distance_congr (.eqRefl _) (qzero_add _ (qnegative_canonical (ap2 E s e))) (.eqRefl _) (.eqRefl _)
    (negative_sample_error E e s (RetainedPrimePowerEulerName.name_pointCN q o j (S*H) S (.andI hq (.andI ho hS))))
  ipra_split
  · exact edge1
  · dsimp only [comparisonCost]
    dsimp only [GaussianNameRingLaws.three] at sign
    ipra_metric_chain [edge2, near, diag, sign]

/-- A common precision floor pays the quotient comparison to the
requested dyadic tolerance on every active right vertex. -/
def observationPrecision (r q J : PTm n) : PTm n := r+num 6+binaryLength (comparisonCost q J)

ipra_subst observationPrecision [GaussianRootSchedule.subst_binaryLength,PTm.subst_num]

theorem scheduled_quotient_euler_dyadic (r q o J k S H j : PTm n)
    (h : Γ ⊢[PRAAx] source q o J S H j)
    (hk : Γ ⊢[PRAAx] le (uniformStage (observationPrecision r q J) q J) k) :
    let s := observationPrecision r q J
    let z := centeredVertex J S H (two*S) j
    let value := scheduled q o J k z
    Γ ⊢[PRAAx] lower value one (num 16) ⋏
      distanceBounded (quotient (derivative q o J k z) value)
        (qnegative (ap2 RetainedPrimePowerEulerName.nameF s (eulerVertex q o S H j))) one (unit r) := by
  intro s z value
  have s6 : Γ ⊢[PRAAx] le (num 6) s := by
    unfold s observationPrecision
    ipra_le!
  have near := scheduled_quotient_against_euler_sample s q o J k S H j h s6 hk
  have enough : Γ ⊢[PRAAx] le (r+binaryLength (comparisonCost q J)) s := by
    unfold s observationPrecision
    ipra_le!
  exact .andI near.andE₁ (dyadic_rescale (binary_length_correct (Γ := Γ) (comparisonCost q J)).andE₁ enough near.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerQuotient
