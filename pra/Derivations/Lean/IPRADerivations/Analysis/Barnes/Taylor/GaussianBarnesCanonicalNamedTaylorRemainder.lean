import IPRADerivations.Analysis.Barnes.Taylor.FirstDerivative.GaussianBarnesCanonicalDerivativeBinding
import IPRADerivations.Analysis.Gamma.Ratios.GaussianGammaRationalRatioBinding
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-!
# Exact named Taylor remainder of a Barnes logarithm row

The residual of the original named increment after subtracting its
linear term equals the scaled original relative cubic logarithm plus
the rational quadratic correction. Both names stay within the same
summable radius, with only their intrinsic observation errors.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalNamedTaylorRemainder

open_ipra
open GaussianBarnesCanonicalDerivativeAlgebra (linearTerm)
open GaussianBarnesCanonicalDerivativeBinding
  (remainderF remainderData boundNumerator boundDenominator finiteRemainder logClock denominator_positive natScale_at_radius)
open GaussianBarnesCanonicalRelativeStep (source numerator denominator radius local_admission)
open GaussianBarnesCanonicalRelativeTaylor (quadraticError)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (addF addData add_fast sum_distance)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNamedInverseRate (independentRate)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qzero qmul qadd_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Cubic" => GaussianBarnesCanonicalCubicName.nameF
local notation "Scale" => GaussianNamedNaturalScale.nameF
local notation "sd" => GaussianNamedNaturalScale.data
local notation "ld" => GaussianLocalLogarithmName.data
local notation "I" => GaussianBarnesCanonicalDerivativeBinding.nameF
local notation "id" => GaussianBarnesCanonicalDerivativeBinding.data

abbrev nameF : PR 2 := addF (Scale Cubic) constantF

def data (z h B k H : PTm n) : PTm n :=
  addData (sd k k (ld (numerator z h B k) (radius H B k) (denominator z B k))) (quadraticError z h B k)

def sampleCost (k : PTm n) : PTm n := num 6+GaussianBarnesCanonicalDerivativeBinding.sampleCost k

@[simp] theorem subst_data {m : ℕ} (σ : Fin n → PTm m) (z h B k H : PTm n) :
    Syn.subst σ (data z h B k H) =
      data (Syn.subst σ z) (Syn.subst σ h) (Syn.subst σ B) (Syn.subst σ k) (Syn.subst σ H) := by simp [data]

@[simp] theorem subst_sampleCost {m : ℕ} (σ : Fin n → PTm m) (k : PTm n) :
    Syn.subst σ (sampleCost k) = sampleCost (Syn.subst σ k) := by simp [sampleCost]

theorem regular (z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H) :
    Γ ⊢[PRAAx] pointCN nameF (data z h B k H) := by
  let x := ld (numerator z h B k) (radius H B k) (denominator z B k)
  have hc := GaussianBarnesCanonicalCubicName.regular _ _ _ (local_admission z h R B k H hs)
  have hl := GaussianGammaFiniteApproximantName.exponential_input Cubic x hc
  exact add_fast _ _ _ _
    (GaussianNamedNaturalScale.name_regular Cubic k k _ x hl (le_refl k)) (constant_regular _)

theorem remainder_regular (z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H) :
    Γ ⊢[PRAAx] pointCN remainderF (remainderData z h R B k) :=
  GaussianNamedDifference.name_regular I constantF _ _
    (GaussianBarnesCanonicalDerivativeBinding.regular z h R B k H hs) (constant_regular _)

theorem analytic_finite_error (p z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF p (data z h B k H)) (finiteRemainder p z h B k) k (unit p) := by
  let a := numerator z h B k
  let E := denominator z B k
  let T := radius H B k
  let s := GaussianFastValueCut.exponent two p
  let t := logClock p k
  let x := ld a T E
  let C := quadraticError z h B k
  let A := radiusPoint k one
  let w := GaussianBarnesCanonicalLogRow.roundedCubic t a T E
  have record : Γ ⊢[PRAAx] ap2 (Scale Cubic) s (sd k k x) ≐ qmul A w :=
    (GaussianNamedNaturalScale.sample_at (Γ := Γ) Cubic s k k x).eqTrans
      ((natScale_at_radius k (ap2 Cubic t x)).eqTrans
        (qmul_congr (.eqRefl _) (GaussianBarnesCanonicalCubicName.sample_at t a T E)))
  have read := (GaussianExponentialReference.add_sample (Γ := Γ) (Scale Cubic) constantF (sd k k x) C p).eqTrans
    (qadd_congr record (constant_at s C))
  have raw := GaussianBarnesCanonicalLogRow.rounding_distance t a T E (local_admission z h R B k H hs).andE₁
  have budget : Γ ⊢[PRAAx] le (two*unit t) (one*DyadicComplexLogarithm.unit t) :=
    le_congr (.eqRefl _) ((GaussianLocalLogarithmName.unit_factor t).eqSymm.eqTrans (one_mul _).eqSymm)
      (le_of_eq_add (d := num 14*unit t) (by ipra_ring))
  have close := distance_radius_mono _ _ _ _ one (unit t) (GaussianLocalLogarithmName.unit_positive t) (unit_positive t) budget raw
  have scaled := GaussianNamedDifferenceQuotient.scale_distance A _ _ k one (unit t) (unit_positive t)
    (radius_bounded k one (le_refl one)) close
  have weak := GaussianExponentialReference.dyadic_weaken _ _ _ p t
    (le_trans (le_add_right p _) (GaussianNamedNaturalScale.clock_later s k)) scaled
  have near := sum_distance _ _ _ _ _ _ _ (unit_positive p) weak (distance_refl_zero C (unit p) (unit_positive p))
  exact distance_congr read.eqSymm (.eqRefl _) (by ipra_ring) (.eqRefl _) near

theorem remainder_finite_error (p z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H) :
    Γ ⊢[PRAAx] distanceBounded (ap2 remainderF p (remainderData z h R B k))
      (finiteRemainder p z h B k) (sampleCost k) (unit p) := by
  let x := id z h R B k
  let a := linearTerm z h B k
  let b := finiteRemainder p z h B k
  have first := GaussianNamedDifference.sample_error I constantF x a p
    (GaussianBarnesCanonicalDerivativeBinding.regular z h R B k H hs) (constant_regular a)
  have raw := GaussianBarnesCanonicalDerivativeBinding.sample_finite_error p z h R B k H hs
  have second := GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ (unit_positive p) raw
    (distance_refl_zero a (unit p) (unit_positive p))
  ipra_metric_chain [first, second] with [constant_at p a, qadd_sub_cancel a b (qadd_canonical _ _)] using [sampleCost]

theorem remainder_cross (z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H) :
    Γ ⊢[PRAAx] crossEquivalent remainderF nameF (remainderData z h R B k) (data z h B k H) := by
  apply GaussianNameRingLaws.equivalent_of_envelope remainderF nameF (remainderData z h R B k) (data z h B k H)
    (sampleCost k+k) (remainder_regular z h R B k H hs) (regular z h R B k H hs)
  ipra_enter with [h' := hs]
  let sh (v : PTm n) := Syn.shift v
  let p : PTm (n+1) := var 0
  have near := remainder_finite_error p (sh z) (sh h) (sh R) (sh B) (sh k) (sh H) h'
  have other := analytic_finite_error p (sh z) (sh h) (sh R) (sh B) (sh k) (sh H) h'
  dsimp only [sh, Syn.shift] at near other
  ipra_metric_chain [near, other]

theorem increment_decomposition (z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H) :
    Γ ⊢[PRAAx] crossEquivalent I (addF constantF nameF) (id z h R B k)
      (addData (linearTerm z h B k) (data z h B k H)) := by
  let x := id z h R B k
  let a := linearTerm z h B k
  let c := remainderData z h R B k
  let y := data z h B k H
  have hx := GaussianBarnesCanonicalDerivativeBinding.regular z h R B k H hs
  have ha := constant_regular (Γ := Γ) a
  have hc := remainder_regular z h R B k H hs
  have hy := regular z h R B k H hs
  have first := GaussianGammaRationalRatioBinding.difference_add_recover I constantF x a hx ha
  have second := GaussianNamedGammaHalfShift.add_cross remainderF nameF constantF constantF c y a a hc hy ha ha
    (remainder_cross z h R B k H hs) (cross_refl constantF a ha)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ first)
    (cross_trans _ _ _ _ _ _ second (GaussianNameRingLaws.add_commutative nameF constantF y a hy ha))

private theorem remainder_slack (z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H)
    (hH : Γ ⊢[PRAAx] le H B) :
    Γ ⊢[PRAAx] GaussianNamedConstantRateFromSlack.sampleSlack remainderF (remainderData z h R B k) qzero
      (boundNumerator R H) (boundDenominator B k) (sampleCost k) := by
  ipra_enter with [h' := hs, hH' := hH]
  let sh (v : PTm n) := Syn.shift v
  let p : PTm (n+1) := var 0
  have first := remainder_finite_error p (sh z) (sh h) (sh R) (sh B) (sh k) (sh H) h'
  have second : _ ⊢[PRAAx] distanceBounded (finiteRemainder p (sh z) (sh h) (sh B) (sh k)) qzero
      (boundNumerator (sh R) (sh H)) (boundDenominator (sh B) (sh k)) :=
    bound_congr (GaussianRationalReconstruction.qsub_zero_right _ (qadd_canonical _ _)).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianBarnesCanonicalDerivativeBinding.finite_remainder_bound p (sh z) (sh h) (sh R) (sh B) (sh k) (sh H) h' hH')
  have hden := denominator_positive (sh z) (sh h) (sh R) (sh B) (sh k) (sh H) h'
  dsimp only [sh, Syn.shift] at first second hden
  ipra_metric_chain [first, second] with [hden] using [GaussianRationalSlackRemoval.slack, unit]

theorem remainder_observation_bound (p z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H)
    (hH : Γ ⊢[PRAAx] le H B) :
    Γ ⊢[PRAAx] bounded (ap2 remainderF p (remainderData z h R B k))
      (boundNumerator R H*unit p+boundDenominator B k) (boundDenominator B k*unit p) := by
  have b := GaussianNamedConstantRateFromSlack.observation_bound remainderF (remainderData z h R B k) qzero
    (boundNumerator R H) (boundDenominator B k) (sampleCost k) p
    (remainder_regular z h R B k H hs) (denominator_positive z h R B k H hs) (remainder_slack z h R B k H hs hH)
  ipra_metric_congr b with [denominator_positive z h R B k H hs]

theorem remainder_rate (z h R B k H : PTm n) (hs : Γ ⊢[PRAAx] source z h R B k H) (hH : Γ ⊢[PRAAx] le H B) :
    Γ ⊢[PRAAx] independentRate remainderF constantF (remainderData z h R B k) qzero (boundNumerator R H) (boundDenominator B k) :=
  GaussianNamedConstantRateFromSlack.independent_rate remainderF (remainderData z h R B k) qzero
    (boundNumerator R H) (boundDenominator B k) (sampleCost k)
    (remainder_regular z h R B k H hs) (denominator_positive z h R B k H hs) (remainder_slack z h R B k H hs hH)

theorem actual_Barnes_named_logarithm_row_decomposition_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (let z := var 0
     let h := var 1
     let R := var 2
     let B := var 3
     let k := var 4
     let H := var 5
     source z h R B k H ⟶ crossEquivalent I (addF constantF nameF) (id z h R B k)
       (addData (linearTerm z h B k) (data z h B k H))) :=
  closeUniv 6 (.impI (increment_decomposition _ _ _ _ _ _ Prf.hyp0))

theorem actual_Barnes_named_Taylor_remainder_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (let z := var 0
     let h := var 1
     let R := var 2
     let B := var 3
     let k := var 4
     let H := var 5
     source z h R B k H ⋏ le H B ⟶
       (crossEquivalent remainderF nameF (remainderData z h R B k) (data z h B k H) ⋏
         independentRate remainderF constantF (remainderData z h R B k) qzero (boundNumerator R H) (boundDenominator B k))) :=
  closeUniv 6 (.impI (.andI (remainder_cross _ _ _ _ _ _ Prf.hyp0.andE₁)
    (remainder_rate _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂)))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalNamedTaylorRemainder
