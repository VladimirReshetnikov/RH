import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianDelayedExponentialLogSource
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveLogarithmExponential
import IPRADerivations.Analysis.Logarithm.PositiveAxis.NamedValues.GaussianNamedPositiveLogarithmRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.NamedValues.GaussianNamedPositiveLogarithmScale

/-! # The original logarithm of a computed exponential ceiling

The delayed exponential and its positive rational ceiling share a
compact positive domain. The existing logarithm rate controls their
difference. Exponential injectivity reads the logarithm of the delayed
name as the original signed argument.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianExponentialCeilingLogarithm

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDelayedExponentialLogSource (compactUpper compactFloor delayedF delayedData delayed_exponential_at
  delayed_exponential_source delayed_exponential_cross subst_delayedData)
open GaussianEuclideanDistanceName (fraction pointCN)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans cross_at cross_refl)
open GaussianNamedExponentialCeiling (exponential_ceiling_order exponential_ceiling_distance ceilingNumerator ceilingDenominator)
open GaussianNamedInverseRate (independentRate rateNumerator rateDenominator diagonal_rate denominator_positive)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedRealOrderTransport (precision upperSlack remove_upper_slack)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRadiusExponentialName (input nameF data)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_through_auxiliary)
open GaussianRationalReciprocal (bound_congr)
open GaussianRealNameExponentialInjectivity (axisSamples independent_radii_injective)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at subst_realSamples)
open RationalGaussianEmbedding (axis)
open RationalValueBounds (upper upper_two_errors_same upper_congr order_of_upper_zero upper_order_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "positiveFraction" => GaussianPositiveRationalLogarithm.fraction
local notation "logData" => GaussianPositiveRationalLogarithm.data
local notation "namedLogF" => GaussianNamedPositiveLogarithm.nameF
local notation "namedLogData" => GaussianNamedPositiveLogarithm.data

def ceilingLogUpper (R : PTm n) : PTm n := compactUpper R+num 3

theorem subst_ceilingNumerator {m : ℕ} (σ : Fin n → PTm m) (f : PR 2) (R x p : PTm n) :
    Syn.subst σ (ceilingNumerator f R x p) =
      ceilingNumerator f (Syn.subst σ R) (Syn.subst σ x) (Syn.subst σ p) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp only [ceilingNumerator, GaussianPositiveRealArithmetic.numerator, PTm.subst_monus, pos, neg,
    RationalSupMetric.subst_numeratorOf, GaussianNamedRationalCeiling.subst_observedCeiling,
    GaussianRadiusExponentialName.subst_data]

ipra_subst ceilingDenominator [RationalSupMetric.subst_denominatorOf,
  GaussianNamedRationalCeiling.subst_observedCeiling, GaussianRadiusExponentialName.subst_data]

set_option maxHeartbeats 1000000 in
private theorem ceiling_compact_source (f : PR 2) (R x p : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    let q := positiveFraction (ceilingNumerator f R x p) (ceilingDenominator f R x p)
    Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source constantF q (compactFloor R) (ceilingLogUpper R) := by
  intro q
  let E := compactFloor R
  let T := compactUpper R
  let y := delayedData R x
  let lo := fraction one E
  let t := precision lo (fstT q) one two
  let a := ceilingNumerator f R x p
  let b := ceilingDenominator f R x p
  have actual := delayed_exponential_source f R x hf fr
  have ceil := exponential_ceiling_order f R x p hf fr
  have cmp : Γ ⊢[PRAAx] realOrder (delayedF f) constantF y q :=
    GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
      (delayed_exponential_cross f R x hf fr) (cross_refl _ _ (constant_regular _)) ceil.andE₂
  have floor := (GaussianNamedPositiveLogarithm.admissible_at (delayedF f) t y E T actual).andE₂.andE₂.andE₂.andE₁
  have observe := upper_two_errors_same (unit_positive t)
    (upper_congr (.eqRefl _) (congrFst (constant_at t q)) (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ t t cmp))
  have full := upper_order_left _ _ _ _ _ (order_of_upper_zero (le_refl one) floor) observe
  have slack : Γ ⊢[PRAAx] upperSlack lo (fstT q) zero one two t :=
    upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) full
  have loQ := remove_upper_slack lo (fstT q) zero one two slack
  let v := ap2 (nameF f) p (data R x)
  have query := GaussianRadiusExponentialName.query_bound f R x p hf
  have majorant := GaussianPositiveExponentialMajorant.disk_bound
    (GaussianRadiusExponentialName.query f R p x) R (GaussianRadiusExponentialName.index R p) query
  have uq : Γ ⊢[PRAAx] bounded v T one :=
    bound_congr (GaussianRadiusExponentialName.sample_at f R p x).eqSymm (.eqRefl _) (.eqRefl _) majorant
  have up := unit_positive (Γ := Γ) p
  have ripple := distance_symmetric _ _ _ _ (positive_product _ _ up up)
    (exponential_ceiling_distance f R x p p hf fr)
  have near : Γ ⊢[PRAAx] distanceBounded q v (num 3) one :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ up up) (le_refl one)
      (by ipra_le 𝔞(num 3*unit p)*sl up) ripple
  have cq : Γ ⊢[PRAAx] canonical q := GaussianRationalHorner.ofGaussian_canonical _ _ ceil.andE₁.andE₂
  have qAxis : Γ ⊢[PRAAx] axis q :=
    RationalGaussianEmbedding.axis_congr (GaussianEulerDecayFactorBounds.fraction_is_radius_point a b ceil.andE₁.andE₂).eqSymm
      (GaussianPositiveExponentialTermBound.actual_positive_fraction a b ceil.andE₁.andE₂).andE₁
  have qBound : Γ ⊢[PRAAx] bounded q (ceilingLogUpper R) one :=
    bound_congr (GaussianRationalLinearProduct.add_sub_right v q cq) (.eqRefl _) (.eqRefl _)
      (GaussianRationalPowerDifference.bounded_sum_one uq near)
  refine .andI (constant_regular _) (.andI actual.andE₂.andE₁ (.allI ?_))
  let Δ := Γ.map Fm.shift
  let Q := Syn.shift q
  let n₀ : PTm (n+1) := var 0
  have cs : Δ ⊢[PRAAx] canonical Q := by simpa only [Δ, Q, Fm.shift, Syn.shift, GaussianRationalHorner.subst_canonical] using cq.shift
  have dom : Γ ⊢[PRAAx] GaussianPositiveCompactInputDecoding.source q E (ceilingLogUpper R) :=
    .andI qAxis (.andI actual.andE₂.andE₁ (.andI loQ qBound))
  have ds : Δ ⊢[PRAAx] GaussianPositiveCompactInputDecoding.source Q (Syn.shift E) (Syn.shift (ceilingLogUpper R)) := by
    simpa only [Δ, Q, Fm.shift, Syn.shift, GaussianPositiveCompactInputDecoding.subst_source] using dom.shift
  let z := ap2 constantF n₀ Q
  let ES := Syn.shift E
  let TS := Syn.shift (ceilingLogUpper R)
  have read : Δ ⊢[PRAAx] z ≐ Q := constant_at n₀ Q
  have domZ : Δ ⊢[PRAAx] GaussianPositiveCompactInputDecoding.source z ES TS := by
    refine .andI (RationalGaussianEmbedding.axis_congr read.eqSymm ds.andE₁) (.andI ds.andE₂.andE₁ ?_)
    exact .andI
      (upper_congr (.eqRefl _) (congrFst read).eqSymm (.eqRefl _) (.eqRefl _) ds.andE₂.andE₂.andE₁)
      (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) ds.andE₂.andE₂.andE₂)
  exact .andI (GaussianRationalHorner.canonical_congr read cs) domZ

set_option maxHeartbeats 800000 in
private theorem ceiling_rate (f : PR 2) (R x p : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    let q := positiveFraction (ceilingNumerator f R x p) (ceilingDenominator f R x p)
    Γ ⊢[PRAAx] independentRate (delayedF f) constantF (delayedData R x) q two (unit p) := by
  intro q
  refine .allI (.allI ?_)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let sh (b : PTm n) := Syn.shift (Syn.shift b)
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  let j := exponent (compactFloor (sh R)) s
  have hfs : Δ ⊢[PRAAx] input f (sh R) (sh x) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianRadiusExponentialName.subst_input] using hf.shift.shift
  have hrs : Δ ⊢[PRAAx] realSamples f (sh x) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realSamples] using fr.shift.shift
  have read : Δ ⊢[PRAAx] sh q ≐ positiveFraction (ceilingNumerator f (sh R) (sh x) (sh p))
      (ceilingDenominator f (sh R) (sh x) (sh p)) := by
    simp only [q, sh, Syn.shift, GaussianPositiveRationalLogarithm.subst_fraction,
      subst_ceilingNumerator, subst_ceilingDenominator]
    exact .eqRefl _
  have near := distance_congr (delayed_exponential_at f (sh R) (sh x) s hrs).eqSymm
    (read.eqSymm.eqTrans (constant_at t (sh q)).eqSymm) (.eqRefl _) (.eqRefl _)
    (exponential_ceiling_distance f (sh R) (sh x) (sh p) j hfs hrs)
  have grow := GaussianExponentialReference.unit_monotone (Γ := Δ)
    (show Δ ⊢[PRAAx] le s j from le_add_right _ _)
  have budget : Δ ⊢[PRAAx] le ((unit (sh p)+two*unit j)*rateDenominator (unit (sh p)) s t)
      (rateNumerator two (unit (sh p)) s t*(unit j*unit (sh p))) := by
    unfold rateNumerator rateDenominator
    let u (v : PTm (n+2)) := Groth.ι (Q.mk Δ (unit v))
    ipra_le (u (sh p)*u (sh p)*u t)*sl grow+u (sh p)*u (sh p)*u s*u j
  have fitted := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive j) (unit_positive (sh p)))
    (denominator_positive _ s t (unit_positive (sh p))) budget near
  simpa only [Δ, sh, s, t, Syn.shift, subst_delayedData, GaussianCoefficientNameBounds.subst_unit,
    PTm.subst_succ, PTm.subst_zero] using fitted

private theorem argument_axis (f : PR 2) (x : PTm n) (fr : Γ ⊢[PRAAx] realSamples f x) :
    Γ ⊢[PRAAx] axisSamples f x := by
  refine .allI ?_
  have rs : Γ.map Fm.shift ⊢[PRAAx] realSamples f (Syn.shift x) := by
    simpa only [Fm.shift, Syn.shift, subst_realSamples] using fr.shift
  exact (real_sample_at f (Syn.shift x) (var 0) rs).andE₂

private theorem delayed_log_argument (f : PR 2) (R x : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    Γ ⊢[PRAAx] crossEquivalent f (namedLogF (delayedF f)) x (namedLogData (delayedData R x) (compactFloor R)) := by
  let F := delayedF f
  let y := delayedData R x
  let E := compactFloor R
  let T := compactUpper R
  have source := delayed_exponential_source f R x hf fr
  have ex := GaussianNamedPositiveLogarithm.exponential_input F y E T source
  have recover := GaussianNamedPositiveLogarithmExponential.original_recovery F y E T source
  have read := cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _ recover (delayed_exponential_cross f R x hf fr))
  exact independent_radii_injective f (namedLogF F) R (GaussianCompactLogarithmBounds.radius E T)
    x (namedLogData y E) hf ex (argument_axis f x fr) (GaussianNamedPositiveLogarithm.real_samples F y E) read

private theorem constant_log_readback (U V E T : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source constantF (positiveFraction U V) E T)
    (hp : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source U V) :
    Γ ⊢[PRAAx] crossEquivalent (namedLogF constantF) logF (namedLogData (positiveFraction U V) E) (logData U V) := by
  let q := positiveFraction U V
  have recover := GaussianNamedPositiveLogarithmExponential.original_recovery constantF q E T hs
  have standard := GaussianPositiveRationalLogarithm.exponential_fraction U V hp
  exact independent_radii_injective (namedLogF constantF) logF (GaussianCompactLogarithmBounds.radius E T)
    (GaussianPositiveRationalLogarithm.radius U V) (namedLogData q E) (logData U V)
    (GaussianNamedPositiveLogarithm.exponential_input constantF q E T hs)
    (GaussianPositiveRationalLogarithm.exponential_input U V hp)
    (GaussianNamedPositiveLogarithm.real_samples constantF q E) (GaussianNamedPositiveLogarithmScale.exact_rational_axis U V)
    (cross_trans _ _ _ _ _ _ recover (cross_symm _ _ _ _ standard))

/-- The original positive rational logarithm of the computed ceiling
is close to any independent observation of the original signed argument. -/
theorem exponential_ceiling_logarithm_distance (f : PR 2) (R x p s t : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    let U := ceilingNumerator f R x p
    let V := ceilingDenominator f R x p
    Γ ⊢[PRAAx] distanceBounded (ap2 f s x) (ap2 logF t (logData U V))
      (rateNumerator (compactFloor R*two+num 4) (unit p) s t) (rateDenominator (unit p) s t) := by
  intro U V
  let E := compactFloor R
  let T := compactUpper R
  let F := delayedF f
  let y := delayedData R x
  let q := positiveFraction U V
  let D := unit p
  have src := delayed_exponential_source f R x hf fr
  have cap := ceiling_compact_source f R x p hf fr
  have hp := (exponential_ceiling_order f R x p hf fr).andE₁
  have up := unit_positive (Γ := Γ) p
  have rate := GaussianNamedPositiveLogarithmRate.log_rate F constantF y q E T (ceilingLogUpper R) two D
    src cap up (ceiling_rate f R x p hf fr)
  have first := cross_at _ _ _ _ s p (delayed_log_argument f R x hf fr)
  have middle := diagonal_rate _ _ _ _ (E*two) D p up rate
  have last := cross_at _ _ _ _ p t (constant_log_readback U V E (ceilingLogUpper R) cap hp)
  have joined := GaussianRationalDistanceOrder.distance_through_auxiliary s t p (E*two) D two up first middle last
  apply distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ (positive_product _ _ (positive_product _ _ up (unit_positive s)) (unit_positive t)) up)
    (denominator_positive D s t up) _ joined
  unfold rateNumerator rateDenominator D
  exact le_of_eq_add (d := zero) (by ipra_ring)

end LeanProofs.IPRA.Analysis.GaussianExponentialCeilingLogarithm
