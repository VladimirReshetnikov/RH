import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightedPhaseAgreement
import IPRADerivations.Analysis.Exponential.PositiveAxis.GaussianPositiveExponentialMajorant

/-! Harmonic-size bounds on the literal weighted Dirichlet rows near one. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneRowBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radius_congr)
open GaussianExponentialRadiusIndependence (same_input_precision)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constant_at constantF)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameArithmetic (multiply_at multiplyModulus multiplyRaw)
open GaussianNameBounds (U)
open GaussianPositiveExponentialMajorant (disk_bound)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open NonprincipalHarmonicLogDyadicBound (named_exponent_sample_bounded)
open RawCharacterNamedAnchorExponential (exponentF exponentData exponent_regular inversePower)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (displacement factoredSample rowCost weighted_phase_against_anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem small_exponent (N z L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L) (hCut : Γ ⊢[PRAAx] le N (unit L))
    (hz : Γ ⊢[PRAAx] bounded z one L) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input exponentF one (exponentData N z) := by
  refine .andI (exponent_regular N z hN) ?_
  unfold GaussianRadiusExponentialName.boundedSamples
  ipra_enter [] with [hN,hL,hCut,hz] using
    [subst_bounded,RawCharacterNamedAnchorExponential.subst_exponentData,
      GaussianCoefficientNameBounds.subst_unit,PTm.subst_succ,PTm.subst_zero]
  let H := Syn.shift L
  have sample := named_exponent_sample_bounded (Syn.shift z) (var 0) (Syn.shift N) H one H hN hCut hL hz
  exact bounded_radius_mono _ _ _ _ _ hL (le_refl one)
    (le_of_eq_add (d := zero) (by change _ ⊢[PRAAx] one*H ≐ (H*one)*one+zero; ipra_ring)) sample

/-- Uniform exponential bound obtained from the original harmonic log
when the query is within (1/L) of the anchor and the row index is at most (2^L). -/
theorem exponential_sample_bound (p N z L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L) (hCut : Γ ⊢[PRAAx] le N (unit L))
    (hz : Γ ⊢[PRAAx] bounded z one L) :
    Γ ⊢[PRAAx] bounded (ap2 RawCharacterNamedAnchorExponential.nameF p
      (RawCharacterNamedAnchorExponential.data N z)) (num 5) one := by
  let x := exponentData N z
  let E := GaussianRadiusExponentialName.sample exponentF one p x
  let Y := ap2 RawCharacterNamedAnchorExponential.nameF p (RawCharacterNamedAnchorExponential.data N z)
  have small := small_exponent N z L hN hL hCut hz
  have high := exponential_input exponentF x (exponent_regular N z hN)
  have diff : Γ ⊢[PRAAx] distanceBounded Y E two (unit p) :=
    same_input_precision exponentF (U exponentF x) one x p high small
  have reduced : Γ ⊢[PRAAx] distanceBounded Y E two one :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive p) (le_refl one)
      (mul_le_mul_left two (unit_positive p)) diff
  have major := disk_bound (GaussianRadiusExponentialName.query exponentF one p x) one
    (GaussianRadiusExponentialName.index one p) (GaussianRadiusExponentialName.query_bound exponentF one x p small)
  have cap : Γ ⊢[PRAAx] bounded E (num 3) one :=
    bound_congr (GaussianRadiusExponentialName.sample_at exponentF one p x).eqSymm (pw_one (num 3)) (.eqRefl _) major
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same (le_refl one) reduced cap)

/-- The weighted sample anchored at one has the exact reciprocal in
its norm bound, with its original retiming. -/
theorem factored_bound (p N a b u v D L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L) (hCut : Γ ⊢[PRAAx] le N (unit L))
    (hz : Γ ⊢[PRAAx] bounded (displacement one a b u v D) one L) :
    Γ ⊢[PRAAx] bounded (factoredSample p N one a b u v D) (num 5) N := by
  let z := displacement one a b u v D
  let E := RawCharacterNamedAnchorExponential.nameF
  let y := RawCharacterNamedAnchorExponential.data N z
  let x := inversePower one N
  let t := exponent (multiplyModulus constantF E x y) p
  have rep : Γ ⊢[PRAAx] x ≐ GaussianDominantPairAlgebra.radiusPoint one N :=
    radius_congr (.eqRefl _) (pw_one N)
  have inv : Γ ⊢[PRAAx] bounded x one N :=
    bound_congr rep.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one N hN)
  have ep := exponential_sample_bound t N z L hN hL hCut hz
  have read : Γ ⊢[PRAAx] factoredSample p N one a b u v D ≐ GaussianRationalHorner.qmul x (ap2 E t y) :=
    (multiply_at constantF E x y p).eqTrans
      ((GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)).eqTrans
        (qmul_congr (constant_at t x) (.eqRefl _)))
  exact bound_congr read.eqSymm (one_mul _) (Common.mul_one_right N)
    (bounded_product _ _ _ _ _ _ hN (le_refl one) inv ep)

/-- After paying the explicitly computed row error, the literal
unfactored raw weight has harmonic-size norm. -/
theorem raw_weight_bound (p K N a b u v D L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L) (hCut : Γ ⊢[PRAAx] le N (unit L))
    (hz : Γ ⊢[PRAAx] bounded (displacement one a b u v D) one L)
    (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (pay : Γ ⊢[PRAAx] le (rowCost N a b u v D*N) (unit p)) :
    Γ ⊢[PRAAx] bounded (ComplexQuarticVariation.weightedPhase K p a b u v D N) (num 6) N := by
  have diff := weighted_phase_against_anchor p K N one a b u v D hN hb hK
  have err := distance_radius_mono _ _ _ _ _ _ (unit_positive p) hN
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) diff
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same hN err (factored_bound p N a b u v D L hN hL hCut hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneRowBound
