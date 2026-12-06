import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsStrictOrder

/-! # Reflect order between exponentials of signed rational constants

The two rational inputs have a decidable order. In the reverse case,
signed exponential monotonicity and antisymmetry identify the two
original exponential names. Exponential injectivity then identifies
the input names, and one computed query removes their dyadic slack.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSignedExponentialRationalReflection

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianNameEquivalence (crossEquivalent cross_at)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianNamedRealOrderTransport (precision upperSlack remove_upper_slack)
open GaussianRationalHorner (positive_product)
open GaussianRealNameExponentialInjectivity (axisSamples independent_radii_injective)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open GaussianSignedRealExponentialOrder (expF original_signed_exponential_order)
open GaussianStirlingMultiplicativeBoundsStrictOrder (real_antisymmetry)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed)
open RationalValueBounds (upper upper_congr upper_of_radius upper_two_errors_same order_of_upper_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "expData" => GaussianRealExponentialPositiveRepresentative.originalData

private theorem constant_readback (a p : PTm n) : Γ ⊢[PRAAx]
    fstT (ap2 constantF p (embed a)) ≐ RationalArithmetic.recode a :=
  (congrFst (constant_at p _)).eqTrans (fst_pair _ _)

private theorem read_constant_order (a b : PTm n)
    (h : Γ ⊢[PRAAx] crossEquivalent constantF constantF (embed a) (embed b)) :
    Γ ⊢[PRAAx] rationalLE a b := by
  let u := RationalArithmetic.recode a
  let v := RationalArithmetic.recode b
  let p := precision u v one two
  have hp := unit_positive (Γ := Γ) p
  have near := cross_at constantF constantF (embed a) (embed b) p p h
  have scalar := scalar_coordinate_distance _ _ _ _ (positive_product _ _ hp hp) near
  have approx : Γ ⊢[PRAAx] upper u v two (unit p) :=
    upper_two_errors_same hp (upper_congr (constant_readback a p) (constant_readback b p)
      (.eqRefl _) (.eqRefl _) (upper_of_radius _ _ _ _ scalar))
  have slack : Γ ⊢[PRAAx] upperSlack u v zero one two p :=
    upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) approx
  have exactOrder : Γ ⊢[PRAAx] rationalLE u v :=
    order_of_upper_zero (le_refl one) (remove_upper_slack u v zero one two slack)
  exact RationalArgmin.transitive (RationalArgmin.eq_le (RationalArithmetic.recode_equal a).eqSymm)
    (RationalArgmin.transitive exactOrder (RationalArgmin.eq_le (RationalArithmetic.recode_equal b)))

private theorem input_real (a : PTm n) : Γ ⊢[PRAAx] realSamples constantF (embed a) := by
  refine .allI ?_
  let b := embed (Syn.shift a)
  have read := constant_at (Γ := Γ.map Fm.shift) (var 0) b
  simpa only [b, Syn.shift, RationalGaussianEmbedding.subst_embed] using
    Prf.andI (GaussianRationalHorner.canonical_congr read (RationalGaussianEmbedding.embed_canonical _))
      (RationalGaussianEmbedding.axis_congr read.eqSymm (RationalGaussianEmbedding.embed_axis _))

private theorem input_axis (a : PTm n) : Γ ⊢[PRAAx] axisSamples constantF (embed a) := by
  refine .allI ?_
  simpa only [Syn.shift, RationalGaussianEmbedding.subst_embed] using
    (real_sample_at constantF (embed (Syn.shift a)) (var 0) (input_real (Γ := Γ.map Fm.shift) (Syn.shift a))).andE₂

/-- Independent observations of the two actual signed exponentials reflect
the exact rational order, even when both arguments are negative. -/
theorem signed_exponential_reflects_rational_order (a b : PTm n)
    (h : Γ ⊢[PRAAx] realOrder expF expF (expData a) (expData b)) :
    Γ ⊢[PRAAx] rationalLE a b := by
  refine .orE (RationalArgmin.total a b) Prf.hyp0 ?_
  let Δ := rationalLE b a :: Γ
  let x := embed a
  let y := embed b
  let R := GaussianNameBounds.U constantF x
  let S := GaussianNameBounds.U constantF y
  have back := original_signed_exponential_order (Γ := Δ) b a Prf.hyp0
  have ar := GaussianEulerVerticalRealSamples.original_exponential_real_samples
    constantF R x (input_real (Γ := Δ) a)
  have br := GaussianEulerVerticalRealSamples.original_exponential_real_samples
    constantF S y (input_real (Γ := Δ) b)
  have equality := real_antisymmetry (Γ := Δ) expF expF (expData a) (expData b) ar br h.wk back
  have arguments := independent_radii_injective constantF constantF R S x y
    (exponential_input _ _ (constant_regular _)) (exponential_input _ _ (constant_regular _))
    (input_axis a) (input_axis b) equality
  exact read_constant_order a b arguments

end LeanProofs.IPRA.Analysis.GaussianSignedExponentialRationalReflection
