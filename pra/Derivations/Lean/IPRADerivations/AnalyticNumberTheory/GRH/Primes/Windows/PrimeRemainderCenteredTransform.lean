import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterName
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaPrimitivePascal

/-! Insert the verified point-one center name into the exact shifted
quotient at the original positive Laplace rate. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredTransform

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm radius_represents)
open GaussianExponentialReference (dyadic_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd subst_qadd)
open GaussianDominantPairAlgebra (subst_radiusPoint)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel qmul_zero_left qzero_add reverse_difference)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation inverse_bound)
open GaussianRationalMetric (distanceBounded qsub subst_qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient subst_quotient)
open ComplexLogarithmRemainder (normSq)
open GaussianRationalReciprocal (qone reciprocal subst_qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterName (source observation_against_name nameF data)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderTwistOrdinal (table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The positive rational sample node (g/a³) of the original cubic mesh. -/
def rateAt (a g : PTm n) : PTm n := radiusPoint g (pw a (num 3))

/-- The first original cubic-mesh node. -/
def rate (a : PTm n) : PTm n := rateAt a one

/-- The shifted quotient which uses the regularized mean at (1+t)
and its original normalized point-one center. -/
def transform (g c t : PTm n) : PTm n :=
  quotient (qsub (quotient g (qadd qone t)) c) t

ipra_subst rateAt
ipra_subst rate
ipra_subst transform

private theorem rate_lower (a g : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) : Γ ⊢[PRAAx] lower (rateAt a g) one (pw a (num 3)) := by
  let A := pw a (num 3)
  have hA : Γ ⊢[PRAAx] le one A := pw_one_le ha (num 3)
  have norm : Γ ⊢[PRAAx] le one (normSq (radiusNumerator g)) :=
    le_congr (one_mul one) (radius_numerator_norm g).eqSymm
      (AnalyticNumberTheory.PhiLower.le_mul_mono hg hg)
  exact lower_from_representation (rateAt a g) (radiusNumerator g) A one A hA hA
    (radius_represents g A hA)
    (le_congr (by ipra_ring) (.eqRefl _)
      (AnalyticNumberTheory.PhiLower.le_mul_mono (le_refl (A*A)) norm))

private theorem unit_shift_lower (a g : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] lower (qadd qone (rateAt a g)) one one := by
  let A := pw a (num 3)
  let N := A+g
  have hA : Γ ⊢[PRAAx] le one A := pw_one_le ha (num 3)
  have scale : Γ ⊢[PRAAx] radiusPoint A A ≐ qone :=
    (GaussianDominantPairAlgebra.radius_congr (one_mul A).eqSymm (one_mul A).eqSymm).eqTrans
      ((radius_rescale one one A (le_refl one) hA).eqTrans GaussianDominantPairAlgebra.radius_one)
  have shift : Γ ⊢[PRAAx] qadd qone (rateAt a g) ≐ radiusPoint N A :=
    (qadd_congr scale.eqSymm (.eqRefl _)).eqTrans (radius_add_same A g A hA)
  have hAN : Γ ⊢[PRAAx] le A N := le_of_eq_add (d := g) (.eqRefl _)
  have sq : Γ ⊢[PRAAx] le (A*A) (N*N) :=
    LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono hAN hAN
  have near := lower_from_representation (radiusPoint N A) (radiusNumerator N) A one one
    hA (le_refl one) (radius_represents N A hA) (le_congr
      (by ipra_ring : Γ ⊢[PRAAx] A*A ≐ one*one*(A*A))
      ((radius_numerator_norm N).eqSymm.eqTrans
        (by ipra_ring : Γ ⊢[PRAAx] normSq (radiusNumerator N) ≐ one*one*normSq (radiusNumerator N))) sq)
  exact lower_congr shift.eqSymm (.eqRefl _) (.eqRefl _) near

/-- At any positive node of the original cubic mesh, errors in the two independent observations
are amplified by at most the common denominator (a³). -/
theorem distance_at_positive_node {a j g g' c c' E F K : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hj : Γ ⊢[PRAAx] le one j) (hK : Γ ⊢[PRAAx] le one K)
    (hg : Γ ⊢[PRAAx] distanceBounded g g' E K)
    (hc : Γ ⊢[PRAAx] distanceBounded c c' F K) :
    Γ ⊢[PRAAx] distanceBounded (transform g c (rateAt a j)) (transform g' c' (rateAt a j))
      (pw a (num 3)*(E+F)) K := by
  let t := rateAt a j
  let u := qadd qone t
  have hi := inverse_bound u one one (le_refl one) (le_refl one) (unit_shift_lower a j ha)
  have step := distance_mul_left_one hK hi hg
  have means : Γ ⊢[PRAAx] distanceBounded (quotient g u) (quotient g' u) E K :=
    distance_congr (qmul_commutative (reciprocal u) g) (qmul_commutative (reciprocal u) g')
      (one_mul E) (.eqRefl K) step
  have difference := difference_distance (quotient g u) (quotient g' u) c c' E F K hK means hc
  have hA := pw_one_le ha (num 3)
  have bound := distance_mul_left_one hK (inverse_bound t one _ (le_refl one) hA (rate_lower a j ha hj)) difference
  exact distance_congr (qmul_commutative (reciprocal t) (qsub (quotient g u) c))
    (qmul_commutative (reciprocal t) (qsub (quotient g' u) c')) (.eqRefl _) (.eqRefl _) bound

theorem distance_at_rate {a g g' c c' E F K : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hK : Γ ⊢[PRAAx] le one K)
    (hg : Γ ⊢[PRAAx] distanceBounded g g' E K)
    (hc : Γ ⊢[PRAAx] distanceBounded c c' F K) :
    Γ ⊢[PRAAx] distanceBounded (transform g c (rate a)) (transform g' c' (rate a))
      (pw a (num 3)*(E+F)) K :=
  distance_at_positive_node ha (le_refl one) hK hg hc

/-- The common subtracted constant in the normalized mean and center
contributes the reciprocal of (1+t) to their centered transform. -/
theorem constant_at_positive_node (a g : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) :
    Γ ⊢[PRAAx] transform qone qone (rateAt a g) ≐ qsub GaussianRationalHorner.qzero
      (reciprocal (qadd qone (rateAt a g))) := by
  let t := rateAt a g
  let u := qadd qone t
  let v := reciprocal u
  let z : PTm n := GaussianRationalHorner.qzero
  have at_u : Γ ⊢[PRAAx] qadd v (GaussianRationalHorner.qmul t v) ≐ qone := by
    have cinv := GaussianRationalReciprocal.reciprocal_canonical (Γ := Γ) u
    have hinv := GaussianRationalLowerBounds.reciprocal_identity_of_lower u one one
      (le_refl one) (le_refl one) (unit_shift_lower a g ha)
    exact (qadd_congr (GaussianReciprocalHorner.qmul_one_right v cinv).eqSymm
      (qmul_commutative t v)).eqTrans
      ((GaussianRationalCoefficientScaling.qmul_add v qone t).eqSymm.eqTrans
        ((qmul_commutative v u).eqTrans hinv))
  have diff : Γ ⊢[PRAAx] qsub v qone ≐ qsub z (GaussianRationalHorner.qmul t v) := by
    have read : Γ ⊢[PRAAx] qsub qone v ≐ GaussianRationalHorner.qmul t v :=
      (qsub_congr at_u.eqSymm (.eqRefl v)).eqTrans
        (qadd_sub_cancel v (GaussianRationalHorner.qmul t v) (GaussianRationalHorner.qmul_canonical t v))
    have neg : Γ ⊢[PRAAx] GaussianRationalMetric.qnegative (qsub qone v) ≐
        GaussianRationalMetric.qnegative (GaussianRationalHorner.qmul t v) := by
      ipra_congr (GaussianRationalMetric.qnegative (var 0) : PTm 1) with [read]
    exact (reverse_difference qone v).eqTrans
      (neg.eqTrans (qzero_add _ (GaussianRationalMetric.qnegative_canonical _)).eqSymm)
  have cancel : Γ ⊢[PRAAx] GaussianRationalHorner.qmul
      (GaussianRationalHorner.qmul t v) (reciprocal t) ≐ v := by
    have ht := GaussianRationalLowerBounds.reciprocal_identity_of_lower t one (pw a (num 3))
      (le_refl one) (pw_one_le ha (num 3)) (rate_lower a g ha hg)
    exact (GaussianRationalPowerAlgebra.swap_last t v (reciprocal t)).eqTrans
      ((qmul_congr ht (.eqRefl v)).eqTrans
        (GaussianPolynomialDeterminantTerms.one_mul_canonical v (GaussianRationalReciprocal.reciprocal_canonical u)))
  exact (qmul_congr ((qsub_congr (GaussianPolynomialDeterminantTerms.one_mul_canonical v
      (GaussianRationalReciprocal.reciprocal_canonical u)) (.eqRefl qone)).eqTrans diff) (.eqRefl _)).eqTrans
    ((GaussianEulerBetaPrimitivePascal.right_product_difference z (GaussianRationalHorner.qmul t v) (reciprocal t)).eqTrans
      (qsub_congr (qmul_zero_left (reciprocal t)) cancel))

/-- Pay the full inverse-rate loss from inserting a later center name. -/
def centerPrecision (r a : PTm n) : PTm n :=
  r+binaryLength (pw a (num 3))

/-- The original computed finite center can be replaced by its
regular name in the exact shifted quotient at rate (a^{-3}).
The positive-rate mean is the same actual input in both terms. -/
theorem transform_against_named_center (r s k q d J a g : PTm n)
    (h : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hs : Γ ⊢[PRAAx] le (centerPrecision r a) s)
    (hk : Γ ⊢[PRAAx] le (centerClock (centerPrecision r a) q J) k) :
    Γ ⊢[PRAAx] distanceBounded (transform g (center k q d J (table q d)) (rate a))
      (transform g (ap2 nameF s (data q d J)) (rate a)) one (unit r) := by
  let A := pw a (num 3)
  let R := binaryLength A
  let p := centerPrecision r a
  let c := center k q d J (table q d)
  let c' := ap2 nameF s (data q d J)
  let W := unit p
  have hW : Γ ⊢[PRAAx] le one W := unit_positive p
  have near : Γ ⊢[PRAAx] distanceBounded c c' one W := observation_against_name p s k q d J h hs hk
  have e := distance_at_rate ha hW (distance_refl_zero g W hW) near
  exact dyadic_rescale ((binary_length_correct A).andE₁) (le_refl (r+R))
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] A*(zero+one) ≐ A) (.eqRefl _) e)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredTransform
