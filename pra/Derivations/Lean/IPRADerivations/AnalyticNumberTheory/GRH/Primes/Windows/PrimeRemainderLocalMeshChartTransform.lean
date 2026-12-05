import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalMeshOperands
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredTransform

/-! The local canceled chart sample uses the two original operands
at the shared fine node and the original positive physical division. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalMeshChartTransform

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra
  (radiusPoint radiusNumerator radius_congr radius_one radius_numerator_norm radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (inverse_bound lower lower_congr lower_from_representation
  product_lower reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal reciprocal_canonical)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrimeRemainderCenteredTransform (transform)
open PrimeRemainderLocalMeshOperands
  (meshBase meshIncrement mesh_base_positive physical_point_at_ratio chartLogDerivative)
open PrimeRemainderOriginalLocalReadback (canceledObservation)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderSignedLocalPolynomial (physical_point_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The denominator (1+t) of the shifted local chart has its original
unit lower bound at every fine node of the real mesh. -/
theorem fine_shift_lower (a g S j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (qadd qone (physicalPoint a g S j)) one one := by
  let b := meshBase a S
  let u := meshIncrement a g S j
  let w := b+u
  have hb := mesh_base_positive a S ha hS
  have oneAt : Γ ⊢[PRAAx] radiusPoint b b ≐ qone :=
    (radius_congr (one_mul b).eqSymm (one_mul b).eqSymm).eqTrans
      ((radius_rescale one one b (le_refl _) hb).eqTrans radius_one)
  have point : Γ ⊢[PRAAx] qadd qone (physicalPoint a g S j) ≐ radiusPoint w b :=
    (qadd_congr oneAt.eqSymm (physical_point_at_ratio a g S j ha hS)).eqTrans (radius_add_same b u b hb)
  have hw : Γ ⊢[PRAAx] le b w := le_add_right b u
  have squares := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono hw hw
  have lowerPoint := lower_from_representation (radiusPoint w b) (radiusNumerator w) b one one
    hb (le_refl _) (radius_represents w b hb)
    (le_congr (by ipra_ring) ((radius_numerator_norm w).eqSymm.eqTrans (by ipra_ring)) squares)
  exact lower_congr point.eqSymm (.eqRefl _) (.eqRefl _) lowerPoint

private theorem quotient_product (p f q U V : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hf : Γ ⊢[PRAAx] lower f one U) (hq : Γ ⊢[PRAAx] lower q one V) :
    Γ ⊢[PRAAx] quotient p (qmul f q) ≐ quotient (quotient p q) f := by
  let c := qmul f q
  let v := qmul (reciprocal f) (reciprocal q)
  have fI := reciprocal_identity_of_lower f one U (le_refl one) hU hf
  have qI := reciprocal_identity_of_lower q one V (le_refl one) hV hq
  have cv : Γ ⊢[PRAAx] qmul c v ≐ qone :=
    (qmul_shuffle f q (reciprocal f) (reciprocal q)).eqTrans
      ((qmul_congr fI qI).eqTrans (qmul_one_right qone GaussianRationalSyntheticDivision.qone_canonical))
  have hc : Γ ⊢[PRAAx] lower c one (U*V) :=
    lower_congr (.eqRefl _) (one_mul one) (.eqRefl _) (product_lower f q one U one V hU hV hf hq)
  have ci := reciprocal_identity_of_lower c one (U*V) (le_refl _) (positive_product _ _ hU hV) hc
  have ic := (qmul_commutative (reciprocal c) c).eqTrans ci
  have done := qmul_roundtrip (reciprocal c) c v ic (GaussianRationalHorner.qmul_canonical _ _)
  have inverse : Γ ⊢[PRAAx] reciprocal c ≐ qmul (reciprocal q) (reciprocal f) :=
    (qmul_one_right (reciprocal c) (reciprocal_canonical c)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) cv.eqSymm).eqTrans (done.eqTrans (qmul_commutative _ _)))
  exact (qmul_congr (.eqRefl p) inverse).eqTrans (qmul_associative p (reciprocal q) (reciprocal f)).eqSymm

/-- The canceled finite chart is exactly the centered transform of
the two unshifted chart quotients at the shifted node and at the pole. -/
theorem local_canceled_transform (C J a g S j V : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hV : Γ ⊢[PRAAx] le one V)
    (hValue : Γ ⊢[PRAAx] lower (evaluate C (qadd (polePoint J) (physicalPoint a g S j))) one V) :
    let t := physicalPoint a g S j
    Γ ⊢[PRAAx] quotient (canceledObservation C J t) t ≐
      transform (chartLogDerivative C (qadd (polePoint J) t)) (chartLogDerivative C (polePoint J)) t := by
  intro t
  let z := polePoint J
  let w := qadd z t
  have step := quotient_product (GaussianRationalHornerDerivative.evaluate C w) (qadd qone t) (evaluate C w)
    one V (le_refl _) hV (fine_shift_lower a g S j ha hS) hValue
  exact qmul_congr (qsub_congr step (.eqRefl _)) (.eqRefl _)

/-- The centered transform at a fine physical node pays the inverse
radius of the original cubic center for the two observation errors. -/
theorem fine_transform_distance (a g S j x y c e A B D : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (hD : Γ ⊢[PRAAx] le one D)
    (hNode : Γ ⊢[PRAAx] distanceBounded x y A D) (hCenter : Γ ⊢[PRAAx] distanceBounded c e B D) :
    let t := physicalPoint a g S j
    Γ ⊢[PRAAx] distanceBounded (transform x c t) (transform y e t) (pw a (num 3)*(A+B)) D := by
  intro t
  let w := qadd qone t
  have hW := inverse_bound w one one (le_refl _) (le_refl _) (fine_shift_lower a g S j ha hS)
  have atNode := distance_congr (qmul_commutative (reciprocal w) x) (qmul_commutative (reciprocal w) y)
    (one_mul A) (.eqRefl _) (distance_mul_left_one hD hW hNode)
  have diff := difference_distance (quotient x w) (quotient y w) c e A B D hD atNode hCenter
  have hT := inverse_bound t one (pw a (num 3)) (le_refl _) (pw_one_le ha (num 3))
    (physical_point_lower a g S j ha hg hS)
  exact distance_congr (qmul_commutative (reciprocal t) (qsub (quotient x w) c))
    (qmul_commutative (reciprocal t) (qsub (quotient y w) e)) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD hT diff)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalMeshChartTransform
