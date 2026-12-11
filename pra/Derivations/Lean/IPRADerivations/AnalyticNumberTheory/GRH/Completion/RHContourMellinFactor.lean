import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsPowerNames
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PowerCapOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinTaylor
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! Split off a positive real power before taking absolute values.
The complex factor is observed at the native product clock. Its
left half-plane bound transfers the real factor to the requested
clock without a bound on the latter factor or its denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinFactor

open_ipra
open LeanProofs.IPRA.Analysis
open ClosedFormsPowerNames (RepF mellin_barrier_product representative_regular)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerIntegrandName (coefficient powerF powerData)
open GaussianEulerPowerIncrement (point)
open GaussianEulerUpperPowerCoefficients (realMultiplier upperMultiplier)
open GaussianExponentialReference (recode_fixed unit_monotone)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiply_at multiplyModulus)
open GaussianNameEquivalence (point_at_later cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono_den)
open GaussianRationalHorner (canonical canonical_unique ofGaussian ofGaussian_canonical
  qadd qmul qzero qmul_canonical)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticBounds (natCode add_monotone)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalGaussianRealPart (real_add real_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same power program works for complex points with arbitrary
denominators when the exponent has nonpositive real part. -/
theorem bounded_power (p z B a b : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hc : Γ ⊢[PRAAx] rationalLE (fstT (coefficient z B)) (natCode zero)) :
    Γ ⊢[PRAAx] bounded (point p z B a b) two one := by
  let M := GaussianNameBounds.U GaussianGammaCanonicalExponent.constantF (realMultiplier z B)
  have dbl := ClosedFormsPowerNames.constant_bound (Γ := Γ) (realMultiplier z B)
  have upper : Γ ⊢[PRAAx] bounded (upperMultiplier zero) M one :=
    bounded_radius_mono _ (two*zero) one M one (le_refl _) (le_refl _)
      (by ipra_le!) (GaussianNamedNaturalScale.natural_point_bound _)
  have src : Γ ⊢[PRAAx] PowerCapOrder.capSource z M zero B a b :=
    .andI (.andI hB dbl) (.andI (.andI hc upper) (.andI (.andI (le_trans hb hab) hb) hab))
  have hu := unit_positive (Γ := Γ) p
  have close : Γ ⊢[PRAAx] bounded (point p z B a b) (unit p+one) (unit p) :=
    bound_congr (.eqRefl _) (congrAdd ((congrMul (pw_zero a) (.eqRefl _)).eqTrans
      (one_mul _)) (pw_zero b)) ((congrMul (pw_zero b) (.eqRefl _)).eqTrans (one_mul _))
      (PowerCapOrder.power_bound p z M zero B a b src)
  exact bounded_radius_mono _ _ _ _ _ hu (le_refl _) (by ipra_le! with [hu]) close

theorem exponent_read (u : PTm n) (hu : Γ ⊢[PRAAx] canonical u) :
    Γ ⊢[PRAAx] coefficient (shifted (rawGaussian u) (rawDen u)) (rawDen u) ≐ u := by
  have h := raw_den_positive (Γ := Γ) u
  have e : Γ ⊢[PRAAx] ofGaussian (rawGaussian u) (rawDen u) ≐ u :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ h) hu h
      (GaussianRationalHorner.ofGaussian_represents _ _ h) (raw_represents _)
  ipra_rw [GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient _ _ h]
  ipra_gauss_eq with [e]

theorem residual_left (s J W : PTm n) (hW : Γ ⊢[PRAAx] le one W)
    (low : Γ ⊢[PRAAx] rationalLE (fraction J W) (fstT s)) :
    Γ ⊢[PRAAx] rationalLE (fstT (qsub (radiusPoint J W) s)) (natCode zero) := by
  have e : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint J W)) (fraction J W) :=
    GaussianRationalMetric.comparison_of_cleared _ _ J J W W hW hW
      (GaussianPositiveExponentialOrder.radius_real_representation J W hW)
      (GaussianEuclideanDistanceName.fraction_represents J W hW) (by ipra_le!)
  have d := add_monotone _ _ _ _ (RationalArgmin.transitive e low)
    (reflexive (fstT (qnegative s)))
  have cancel : Γ ⊢[PRAAx] qsub s s ≐ qzero := by ipra_gauss_eq
  exact rationalLE_congr (real_add _ _).eqSymm
    ((real_add _ _).eqSymm.eqTrans ((congrFst cancel).eqTrans real_zero)) d

def clock (p s a b J W : PTm n) :=
  GaussianFastValueCut.exponent
    (multiplyModulus powerF RepF (powerData (shifted (rawGaussian s) (rawDen s)) (rawDen s) a b)
      (PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b J W)) p

def residual (p s a b J W : PTm n) :=
  let u := qsub (radiusPoint J W) s
  point (clock p u a b J W) (shifted (rawGaussian u) (rawDen u)) (rawDen u) a b

theorem residual_bound (p s a b J W : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a) (hW : Γ ⊢[PRAAx] le one W)
    (low : Γ ⊢[PRAAx] rationalLE (fraction J W) (fstT s)) :
    Γ ⊢[PRAAx] bounded (residual p s a b J W) two one :=
  bounded_power _ _ _ _ _ (raw_den_positive _) hb hab
    (rationalLE_congr (congrFst (exponent_read _ (qsub_canonical _ _))).eqSymm
      (.eqRefl _) (residual_left s J W hW low))

theorem factor_error (p s a b J W : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a) (hW : Γ ⊢[PRAAx] le one W)
    (low : Γ ⊢[PRAAx] rationalLE (fraction J W) (fstT s)) :
    let u := qnegative s
    Γ ⊢[PRAAx] distanceBounded
      (qmul (residual p s a b J W) (sample p a b J W))
      (point p (shifted (rawGaussian u) (rawDen u)) (rawDen u) a b) (num 6) (unit p) := by
  intro u
  let v := qsub (radiusPoint J W) s
  let Z := rawGaussian v
  let B := rawDen v
  let x := powerData (shifted Z B) B a b
  let y := PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b J W
  let k := clock p v a b J W
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b := .andI (le_trans hb hab) hb
  have e := exponent_read (Γ := Γ) v (qsub_canonical _ _)
  have e' := exponent_read (Γ := Γ) u (GaussianRationalMetric.qnegative_canonical _)
  have add : Γ ⊢[PRAAx] coefficient (shifted (rawGaussian u) (rawDen u)) (rawDen u) ≐
      qadd (coefficient (shifted Z B) B) (qnegative (radiusPoint J W)) := by
    refine e'.eqTrans (Prf.eqTrans ?_ (GaussianRationalSyntheticDivision.qadd_congr e.eqSymm (.eqRefl _)))
    ipra_gauss_eq using [u,v]
  have eq := mellin_barrier_product Z B _ _ a b J W hs hW add
  have named := cross_diagonal_at p eq
  have sampled := (multiply_at (Γ := Γ) powerF RepF x y p).eqTrans
    (recode_fixed _ (qmul_canonical _ _))
  have hu := unit_positive (Γ := Γ) p
  have near := point_at_later RepF y p k (representative_regular a b J W hs) (le_add_right _ _)
  have change := distance_mul_left_one hu (residual_bound p s a b J W hb hab hW low)
    (distance_symmetric _ _ _ _ hu near)
  have endPoint := distance_congr sampled (.eqRefl _) (.eqRefl _) (.eqRefl _) named
  ipra_metric_chain [change,endPoint]

#print axioms bounded_power
#print axioms residual_bound
#print axioms factor_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinFactor
