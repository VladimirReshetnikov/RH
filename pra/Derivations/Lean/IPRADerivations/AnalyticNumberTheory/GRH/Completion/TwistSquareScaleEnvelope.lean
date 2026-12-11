import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareScalePower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareDirichletChart
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalRealSamples
import IPRADerivations.Core.BinderTactics

/-! A finite modulus bound on each actual scale sample. A
scale `s` contributes at most `s + 2/2^p` at common precision `p`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareScaleEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale oneCode)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerPositiveScalingConstant
  (nameF data exponentF exponentData radius exponent_at original_input)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNamedPositiveExponentialOrder (real_order_at)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (canonical_congr qmul_canonical positive_product ofGaussian_canonical qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (axis_congr axis_multiply canonical_axis_roundtrip scalarZero)
open RationalValueBounds (upper upper_congr upper_mono upper_triangle radius_of_upper)
open TwistSquareDirichletChart (pairNumerator)
open TwistSquareScalePower (scale_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem exponent_real_at (p e f s : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    let q := ap2 exponentF p (exponentData (scale e oneCode) f s one)
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical q ⋏ RationalGaussianEmbedding.axis q := by
  intro q
  have read := exponent_at (Γ := Γ) p (scale e oneCode) f s one
  have axis := (GaussianEulerPositivePowerChartOrder.fraction_positive e f hf).andE₁
  exact .andI (canonical_congr read (qmul_canonical _ _))
    (axis_congr read.eqSymm (axis_multiply _ _ axis (GaussianPositiveRationalLogarithm.sample_axis _ _ _)))

private theorem exponent_real (e f s : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] GaussianSignedNameExponentialOrder.realSamples exponentF
      (exponentData (scale e oneCode) f s one) := by
  unfold GaussianSignedNameExponentialOrder.realSamples
  ipra_enter with [hf]
  exact exponent_real_at (var 0) (Syn.shift e) (Syn.shift f) (Syn.shift s) hf

private theorem integer_upper (s : PTm n) : Γ ⊢[PRAAx] upper (fstT (fraction s one)) scalarZero s one := by
  let q := fraction s one
  have h1 : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
  have norm := GaussianEulerExponentCompactBounds.fraction_bound s one s h1
    (le_congr (.eqRefl _) (Common.mul_one_right s).eqSymm (le_refl s))
  have canon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical q := ofGaussian_canonical _ _ h1
  have near : Γ ⊢[PRAAx] distanceBounded q qzero s one :=
    bound_congr (GaussianRationalReconstruction.qsub_zero_right q canon).eqSymm (.eqRefl _) (.eqRefl _) norm
  have scalar := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ h1 near
  have zeroCoordinate : Γ ⊢[PRAAx] fstT (qzero : PTm n) ≐ scalarZero :=
    (congrFst RationalGaussianEmbedding.embed_zero).eqSymm.eqTrans
      ((fst_pair _ _).eqTrans
        (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ h1)))
  exact upper_congr (.eqRefl _) zeroCoordinate (.eqRefl _) (.eqRefl _)
    (RationalValueBounds.upper_of_radius _ _ _ _ scalar)

/-- On its original scale clock, the actual sample has modulus bounded
by the scale plus two units of finite-precision error. -/
theorem scale_sample_bound (p e f s : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (he : Γ ⊢[PRAAx] le e f) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] bounded (ap2 nameF p (data (scale e oneCode) f s one))
      (s*unit p+two) (unit p) := by
  let z := scale e oneCode
  let x := data z f s one
  let q := ap2 nameF p x
  let D := unit p
  let X := fstT q
  have hD := unit_positive (Γ := Γ) p
  have initial := real_order_at nameF constantF x (fraction s one) p p (scale_upper e f s hf he hs)
  have hi := upper_congr (.eqRefl _) (congrFst (constant_at p (fraction s one))) (.eqRefl _) (.eqRefl _) initial
  have hu : Γ ⊢[PRAAx] upper X scalarZero (s*D+two) D := by
    have ht := upper_triangle _ _ _ _ _ _ _ hi (integer_upper s)
    exact upper_mono _ _ _ _ _ _ (positive_product _ _ (positive_product _ _ hD hD) (le_refl one)) ht
      (le_of_eq_add (d := zero) (by ipra_ring))
  have real := exponent_real e f s hf
  have hl0 := GaussianRealNameExponentialNonnegative.original_observation_nonnegative exponentF
    (radius z f s one) (exponentData z f s one) p (original_input z f s one (.andI hf (.andI hs (le_refl one)))) real
  have hl : Γ ⊢[PRAAx] upper scalarZero X (s*D+two) D :=
    upper_mono _ _ _ _ _ _ hD hl0 (by ipra_le 𝔞 D + 𝔞 s*𝔞 D*𝔞 D)
  have facts := GaussianEulerVerticalRealSamples.original_exponential_real_at exponentF (radius z f s one)
    (exponentData z f s one) p real
  have dist := RationalGaussianNameEmbedding.distance_from_radius X scalarZero _ D hD (radius_of_upper _ _ _ _ hu hl)
  have near : Γ ⊢[PRAAx] distanceBounded q qzero (s*D+two) D :=
    GaussianRationalDistanceOrder.distance_congr (canonical_axis_roundtrip q facts.andE₁ facts.andE₂)
      RationalGaussianEmbedding.embed_zero (.eqRefl _) (.eqRefl _) dist
  exact bound_congr (GaussianRationalReconstruction.qsub_zero_right q facts.andE₁) (.eqRefl _) (.eqRefl _) near

/-- On both scales of the square-pair box the original sample is
bounded by four at every row clock. -/
theorem scale_sample_four (p k s : PTm n) (hk : Γ ⊢[PRAAx] le two k)
    (hs : Γ ⊢[PRAAx] le one s) (upper : Γ ⊢[PRAAx] le s two) :
    Γ ⊢[PRAAx] bounded (ap2 nameF p (data (pairNumerator k) (two*k) s one)) (num 4) one := by
  let D := unit p
  have hD := unit_positive (Γ := Γ) p
  have hB := Common.one_le_two_mul k (le_trans Common.one_le_two hk)
  have he : Γ ⊢[PRAAx] le (k+two) (two*k) := by ipra_le sl hk
  refine bounded_radius_mono _ _ _ _ _ hD (le_refl one) ?_
    (scale_sample_bound p (k+two) (two*k) s hB he hs)
  ipra_le 𝔞 D*sl upper + 2*sl hD

#print axioms scale_sample_bound
#print axioms scale_sample_four

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareScaleEnvelope
