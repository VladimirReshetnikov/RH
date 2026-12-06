import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimePrimitive
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! Extract the Dirichlet atom from the lower endpoint of an active
Mellin hinge, retaining its two literal upper-end terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinDirichletAtom

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse inverse_bound separated parameter_lower)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric reversed_difference)
open GaussianRationalHorner (qadd qmul qmul_canonical canonical ofGaussian ofGaussian_canonical positive_product)
open GaussianRationalMetric (qnegative qsub distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative qsub_add_cancel)
open PrimeRemainderMellinHinge (paired pairedPrimitive)
open PrimeRemainderMellinPowerCell (power_shift_diagonal)
open PrimeRemainderMellinPowerSum (boundary primitiveDiff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def endpoint (p z B m a b : PTm n) : PTm n :=
  paired (qmul (inverse (shifted z B) B) (point p (shifted (shifted z B) B) B a b))
    (qmul (inverse z B) (point p (shifted z B) B a b)) m

def atom (p z B a b : PTm n) : PTm n :=
  qmul (qmul (inverse z B) (inverse (shifted z B) B)) (point p (shifted z B) B a b)

theorem endpoint_difference (p z B m a b N : PTm n) : Γ ⊢[PRAAx]
    pairedPrimitive p z B m a b N ≐ qsub (endpoint p z B m (a+N) b) (endpoint p z B m a b) := by
  let y := shifted z B
  let q := shifted y B
  let c := radiusPoint one m
  let I := inverse z B
  let J := inverse y B
  let V := point p y B a b
  let V' := point p y B (a+N) b
  let W := point p q B a b
  let W' := point p q B (a+N) b
  have first : Γ ⊢[PRAAx] qmul c (qmul J (qsub W' W)) ≐
      qsub (qmul c (qmul J W')) (qmul c (qmul J W)) :=
    (qmul_congr (.eqRefl _) (multiplication_difference J W' W).eqSymm).eqTrans
      (multiplication_difference c (qmul J W') (qmul J W)).eqSymm
  have second : Γ ⊢[PRAAx] qmul I (qsub V' V) ≐ qsub (qmul I V') (qmul I V) :=
    (multiplication_difference I V' V).eqSymm
  exact (qsub_congr first second).eqTrans (GaussianFastValueCut.difference_identity _ _ _ _)

private theorem shifted_sub (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qsub (ofGaussian (shifted z B) B) (ofGaussian z B) ≐ qone := by
  let y := shifted z B
  let Z := ofGaussian z B
  let Y := ofGaussian y B
  have cZ : Γ ⊢[PRAAx] canonical Z := ofGaussian_canonical _ _ hB
  have cY : Γ ⊢[PRAAx] canonical Y := ofGaussian_canonical _ _ hB
  have unshift : Γ ⊢[PRAAx] qadd (coefficient z B) qone ≐ Z :=
    (qadd_commutative _ _).eqTrans (GaussianRationalLinearProduct.add_sub_right _ _ cZ)
  have eq : Γ ⊢[PRAAx] qsub Y qone ≐ Z :=
    (GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient z B hB).eqTrans unshift
  have step : Γ ⊢[PRAAx] Y ≐ qadd qone Z :=
    (GaussianRationalLinearProduct.add_sub_right qone Y cY).eqSymm.eqTrans (qadd_congr (.eqRefl _) eq)
  exact (qsub_congr step (.eqRefl _)).eqTrans (qsub_add_cancel qone Z qone_canonical)

theorem inverse_difference (z B : PTm n) (s : Γ ⊢[PRAAx] separated z B)
    (s' : Γ ⊢[PRAAx] separated (shifted z B) B) :
    Γ ⊢[PRAAx] qsub (inverse z B) (inverse (shifted z B) B) ≐ qmul (inverse z B) (inverse (shifted z B) B) := by
  let Z := ofGaussian z B
  let Y := ofGaussian (shifted z B) B
  let I := inverse z B
  let J := inverse (shifted z B) B
  have h := GaussianNameReciprocal.lower_norm_positive Z B s.andE₁ (parameter_lower z B s)
  have h' := GaussianNameReciprocal.lower_norm_positive Y B s'.andE₁ (parameter_lower (shifted z B) B s')
  have canon : Γ ⊢[PRAAx] canonical I := GaussianRationalReciprocal.reciprocal_canonical Z
  exact (GaussianNameReciprocal.inverse_difference Z Y h h').eqTrans
    (qmul_congr ((qmul_congr (.eqRefl _) (shifted_sub z B s.andE₁)).eqTrans (qmul_one_right I canon)) (.eqRefl _))

private theorem lower_endpoint_against_atom (p z B m b T : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b) (hT : Γ ⊢[PRAAx] le m T)
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B) :
    Γ ⊢[PRAAx] distanceBounded (endpoint p z B m (b*m) b) (qnegative (atom p z B (b*m) b))
      (B*(two*(T+one))) (unit p) := by
  let y := shifted z B
  let a := b*m
  let X := point p y B a b
  let Y := point p (shifted y B) B a b
  let I := inverse z B
  let J := inverse y B
  let E := unit p
  let C := two*(T+one)
  let H := radiusPoint one m
  have hE : Γ ⊢[PRAAx] le one E := unit_positive p
  have ha : Γ ⊢[PRAAx] le one a := positive_product _ _ hb hm
  have ratio : Γ ⊢[PRAAx] qmul H (fraction a b) ≐ qone :=
    (qmul_congr (.eqRefl _) (fraction_is_radius_point a b hb)).eqTrans
      ((qmul_congr (.eqRefl _) ((GaussianDominantPairAlgebra.radius_congr (mul_comm b m) (one_mul b).eqSymm).eqTrans
        (GaussianEulerWeightedHalfDecay.radius_rescale m one b (le_refl one) hb))).eqTrans
        (GaussianRationalTravelScaling.inverse_radius m one hm (le_refl one)))
  have div : Γ ⊢[PRAAx] qmul H (qmul (fraction a b) X) ≐ X := by
    have can : Γ ⊢[PRAAx] canonical X := GaussianRadiusExponentialName.sample_canonical _ _ _ _
    exact (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ratio (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans (qmul_one_right X can)))
  have upper : Γ ⊢[PRAAx] le a (T*b) := le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right b hT)
  have near := power_shift_diagonal p y B a b T (.andI s'.andE₁ (.andI ha hb)) upper
  have small := distance_congr (.eqRefl _) div (.eqRefl _) (.eqRefl _)
    (distance_mul_left hm hE (radius_bounded one m hm) near)
  have enlarged : Γ ⊢[PRAAx] distanceBounded (qmul H Y) X C E :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hm hE) hE
      (le_congr (show Γ ⊢[PRAAx] C*E ≐ (one*C)*E by ipra_ring) (.eqRefl _)
        (mul_le_mul_left C (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E hm)))) small
  have first := distance_mul_left_one hE (inverse_bound y B s') enlarged
  have move : Γ ⊢[PRAAx] qmul J (qmul H Y) ≐ qmul H (qmul J Y) :=
    (qmul_associative J H Y).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative J H) (.eqRefl _)).eqTrans (qmul_associative H J Y))
  have diff := GaussianFastValueCut.distance_difference_same _ (qmul I X) _ (qmul I X) _ zero E hE
    (distance_congr move (.eqRefl _) (.eqRefl _) (.eqRefl _) first) (distance_refl_zero _ E hE)
  have weight : Γ ⊢[PRAAx] qsub (qmul I X) (qmul J X) ≐ atom p z B a b :=
    (qsub_congr (qmul_commutative I X) (qmul_commutative J X)).eqTrans
      ((multiplication_difference X I J).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_congr (inverse_difference z B s s') (.eqRefl _))))
  have sign : Γ ⊢[PRAAx] qsub (qmul J X) (qmul I X) ≐ qnegative (atom p z B a b) :=
    (reversed_difference _ _).eqSymm.eqTrans
      (by ipra_congr (qnegative (var 0) : PTm 1) with [weight])
  exact distance_congr (.eqRefl _) sign (add_zero _) (.eqRefl _) diff

/-- At a prime's activation point the lower primitive is the original
(m^{-s}/(s(s-1))) atom, with the two upper-end terms still explicit. -/
theorem from_prime (p z B m b N T : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b) (hT : Γ ⊢[PRAAx] le m T)
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B) :
    Γ ⊢[PRAAx] distanceBounded (pairedPrimitive p z B m (b*m) b N)
      (qadd (endpoint p z B m (b*m+N) b) (atom p z B (b*m) b))
      (B*(two*(T+one))) (unit p) := by
  let l := endpoint p z B m (b*m) b
  let u := endpoint p z B m (b*m+N) b
  let Q := atom p z B (b*m) b
  let E := unit p
  have pad := unit_positive (Γ := Γ) p
  have low := lower_endpoint_against_atom p z B m b T hm hb hT s s'
  have near := GaussianFastValueCut.distance_difference_same u l u (qnegative Q) zero _ E pad
    (distance_refl_zero u E pad) low
  have right : Γ ⊢[PRAAx] qsub u (qnegative Q) ≐ qadd u Q :=
    qadd_congr (.eqRefl _) (GaussianDeterminantSignTransport.negative_involution Q (qmul_canonical _ _))
  exact distance_congr (endpoint_difference p z B m (b*m) b N).eqSymm right (zero_add _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinDirichletAtom
