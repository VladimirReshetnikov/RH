import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpLog
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential

/-!
# The product law of the sampled kernel with an absolute error

Notation: for `N, b ≥ 1` let `ℓ` be the named logarithm of `b/N`
(`GaussianPositiveRationalLogarithm.logF` at `data b N`), and for a Gaussian rational `r` let
`x(r) = r · ℓ` be the product name (`expData N b r`), so that
`PrimeRemainderPositiveLaplaceRationalExponential.exponentData N b J W = x(J/W)`. The kernel sample is
`κ(J) = PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q N b J W`, a sample at the clock
`q` of a name of `exp(x(J/W)) = (b/N)^(J/W)`.

Proved here, as object derivations for free terms:

* `constants_cross`: `r₁ + r = r₀` (as Gaussian rationals) makes the sum of the constant names of
  `r₁` and `r` cross-equivalent to the constant name of `r₀`;
* `exponent_cross`: then `x(r₀)` is cross-equivalent to the named sum `x(r₁) + x(r)` (right
  distributivity of the named product, `GaussianNameRingLaws.right_distributive`);
* `product_law`: for `J/W + r = J₀/W` (with `J₁` in place of `J`), the factor
  `Z = factor N b (J₁/W) r q` (the sample of the named exponential of `x(r)` at the clock of the
  named product, `productClock ≥ q`) satisfies, when `|Z| ≤ B`,

    `|κ(J₀) - κ(J₁) Z| ≤ 2(B+1)/2^q`.

  The chain of names is `κ(J₀) ~ exp(x(J₀/W)) ~ exp(x(J₁/W) + x(r)) ~ exp(x(J₁/W)) · exp(x(r))`
  (`original_exponential`, `independent_radii_proper` with `exponent_cross`,
  `GaussianExponentialAddition.exponential_add_cross`), the product name is read as the product of
  its two factor samples, and the first factor is within `2/2^q` of `κ(J₁)`;
* `rep_zero`: `|κ(0) - 1| ≤ 2/2^q` (the exponent name of `0 · ℓ` reads `0` exactly, and the
  truncated exponential of `0` is `1`);
* `exp_bound`: `|E_K(z)| ≤ 1 + 3^U U` for a canonical `z` with `|z| ≤ U`;
* `query_at`, `factor_at`, `factor_reference`: the exponent samples of `x(r)` are `r λ'` with `λ'`
  a sample of the named logarithm of `b/N`, the factor is the truncated exponential of such a sample,
  and every longer truncation at every later exponent sample is within `2^-k` of it
  (`GaussianExponentialReference.finite_reference`).

Not proved here: the hypothesis `|Z| ≤ B` of `product_law` (it is a statement about the exponent
samples `r λ'`, proved in `WindowLogFactor`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular constant_at)
open GaussianNameArithmetic (addF addData multiplyF multiplyData multiplyModulus add_fast multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_at cross_diagonal_at)
open GaussianNameConjugation (equal_samples_cross pointwiseEqual)
open GaussianRationalHorner (qzero qadd qmul canonical qmul_canonical)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_two_errors)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRadiusExponentialName (nameF data input inputPrecision index)
open GaussianExponentialReference (add_sample add_input recode_fixed unit_monotone finite_reference)
open GaussianExponentialRadiusIndependence (input_widen same_input_cross independent_radii_proper)
open GaussianPositiveRationalLogarithm (logF)
open PrimeRemainderPositiveLaplaceRationalExponential (exponentF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The exponent names `x(r) = r · log(b/N)` -/

/-- The product name `r · log(b/N)`. -/
def expData (N b r : PTm n) : PTm n := multiplyData constantF logF r (GaussianPositiveRationalLogarithm.data b N)

/-- The common input radius of the exponentials of `x(r₁)` and `x(r)`. -/
def expRadius (N b r₁ r : PTm n) : PTm n :=
  GaussianNameBounds.U exponentF (expData N b r₁)+GaussianNameBounds.U exponentF (expData N b r)

/-- The clock at which the named product reads its two factors at the output clock `q`. -/
def productClock (N b r₁ r q : PTm n) : PTm n :=
  GaussianFastValueCut.exponent
    (multiplyModulus (nameF exponentF) (nameF exponentF) (data (expRadius N b r₁ r) (expData N b r₁))
      (data (expRadius N b r₁ r) (expData N b r))) q

/-- The factor: the sample of the named exponential of `x(r)` at the product clock. -/
def factor (N b r₁ r q : PTm n) : PTm n :=
  GaussianRadiusExponentialName.sample exponentF (expRadius N b r₁ r) (productClock N b r₁ r q) (expData N b r)

/-- The clock at which the exponent sample of `x(r)` at the clock `j` reads the logarithm. -/
def logClock (N b r j : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus constantF logF r (GaussianPositiveRationalLogarithm.data b N)) j

theorem exp_regular (N b r : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pointCN exponentF (expData N b r) :=
  multiply_fast constantF logF _ _ (constant_regular r) (GaussianPositiveRationalLogarithm.name_regular b N (.andI hb hN))

theorem radius_input_left (N b r₁ r : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] input exponentF (expRadius N b r₁ r) (expData N b r₁) :=
  input_widen exponentF _ _ _
    (GaussianGammaFiniteApproximantName.exponential_input exponentF _ (exp_regular N b r₁ hN hb)) (le_add_right _ _)

theorem radius_input_right (N b r₁ r : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] input exponentF (expRadius N b r₁ r) (expData N b r) :=
  input_widen exponentF _ _ _
    (GaussianGammaFiniteApproximantName.exponential_input exponentF _ (exp_regular N b r hN hb))
    (le_congr (.eqRefl _) (add_comm _ _) (le_add_right _ _))

/-- The exponent sample of `x(r)` at the clock `j` is `r λ'` with `λ'` the sample of the named
logarithm of `b/N` at `logClock N b r j`. -/
theorem query_at (N b r j : PTm n) :
    Γ ⊢[PRAAx] ap2 exponentF j (expData N b r) ≐
      qmul r (GaussianPositiveRationalLogarithm.sample (logClock N b r j) b N) :=
  (GaussianNameArithmetic.multiply_at constantF logF r _ j).eqTrans
    ((GaussianNameArithmetic.recode_congr (qmul_congr (constant_at _ r) (.eqRefl _))).eqTrans
      (recode_fixed _ (qmul_canonical _ _)))

/-! ### The named exponents add -/

/-- `r₁ + r = r₀` gives the cross-equivalence of the named sum of the constants with `r₀`. -/
theorem constants_cross (r₁ r r₀ : PTm n) (hr : Γ ⊢[PRAAx] qadd r₁ r ≐ r₀) :
    Γ ⊢[PRAAx] crossEquivalent (addF constantF constantF) constantF (addData r₁ r) r₀ := by
  apply equal_samples_cross _ _ _ _ (add_fast _ _ r₁ r (constant_regular r₁) (constant_regular r)) (constant_regular r₀)
  refine .allI ?_
  let q : PTm (n+1) := var 0
  have e : Γ.map Fm.shift ⊢[PRAAx] qadd (Syn.shift r₁) (Syn.shift r) ≐ Syn.shift r₀ := by
    simpa [Fm.shift,Syn.shift,GaussianRationalHorner.subst_qadd] using hr.shift
  let t := GaussianFastValueCut.exponent two q
  have read := (add_sample (Γ := Γ.map Fm.shift) constantF constantF (Syn.shift r₁) (Syn.shift r) q).eqTrans
    ((qadd_congr (constant_at t _) (constant_at t _)).eqTrans e)
  simpa only [pointwiseEqual,Syn.shift,q,GaussianNameArithmetic.subst_addData] using
    read.eqTrans (constant_at q _).eqSymm

/-- `r₁ + r = r₀` gives `x(r₀) ~ x(r₁) + x(r)` as names. -/
theorem exponent_cross (N b r₁ r r₀ : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] qadd r₁ r ≐ r₀) :
    Γ ⊢[PRAAx] crossEquivalent exponentF (addF exponentF exponentF) (expData N b r₀)
      (addData (expData N b r₁) (expData N b r)) := by
  let D := GaussianPositiveRationalLogarithm.data b N
  have hl : Γ ⊢[PRAAx] pointCN logF D := GaussianPositiveRationalLogarithm.name_regular b N (.andI hb hN)
  have named := GaussianGammaAdjacentCutoff.multiply_cross (addF constantF constantF) constantF logF logF
    (addData r₁ r) r₀ D D (add_fast _ _ _ _ (constant_regular r₁) (constant_regular r)) (constant_regular r₀) hl hl
    (constants_cross r₁ r r₀ hr) (cross_refl _ _ hl)
  have dist := GaussianNameRingLaws.right_distributive constantF constantF logF r₁ r D
    (constant_regular r₁) (constant_regular r) hl
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ named) dist

/-! ### The product law -/

/-- For `J₁/W + r = J₀/W` and `|Z| ≤ B` for the factor `Z`: `|κ(J₀) - κ(J₁) Z| ≤ 2(B+1)/2^q`. -/
theorem product_law (q N b J₀ J₁ W r B : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hW : Γ ⊢[PRAAx] le one W) (hr : Γ ⊢[PRAAx] qadd (radiusPoint J₁ W) r ≐ radiusPoint J₀ W)
    (hZ : Γ ⊢[PRAAx] bounded (factor N b (radiusPoint J₁ W) r q) B one) :
    Γ ⊢[PRAAx] distanceBounded (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q N b J₀ W)
      (qmul (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q N b J₁ W)
        (factor N b (radiusPoint J₁ W) r q)) (two*(B+one)) (unit q) := by
  let f := exponentF
  let r₁ := radiusPoint J₁ W
  let x₀ := expData N b (radiusPoint J₀ W)
  let x₁ := expData N b r₁
  let y := expData N b r
  let R := expRadius N b r₁ r
  let k := productClock N b r₁ r q
  let Z := factor N b r₁ r q
  let A := ap2 (nameF f) k (data R x₁)
  let κ₁ := PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q N b J₁ W
  have iR₁ : Γ ⊢[PRAAx] input f R x₁ := radius_input_left N b r₁ r hN hb
  have iRy : Γ ⊢[PRAAx] input f R y := radius_input_right N b r₁ r hN hb
  have ix₁ := GaussianGammaFiniteApproximantName.exponential_input f x₁ (exp_regular N b r₁ hN hb)
  have ix₀ := GaussianGammaFiniteApproximantName.exponential_input f x₀ (exp_regular N b _ hN hb)
  have hR : Γ ⊢[PRAAx] le one R := le_trans (GaussianNameBounds.U_positive f x₁) (le_add_right _ _)
  have he := exponent_cross N b r₁ r _ hN hb hr
  have c1 := PrimeRemainderPositiveLaplaceExponentialRepresentative.original_exponential N b J₀ W hN hb hW
  have c2 := independent_radii_proper f (addF f f) _ (R+R) x₀ (addData x₁ y) ix₀ (add_input f f R x₁ y iR₁ iRy) he
  have c3 := cross_symm _ _ _ _ (GaussianExponentialAddition.exponential_add_cross f f R x₁ y hR iR₁ iRy)
  have c := cross_trans _ _ _ _ _ _ c1 (cross_trans _ _ _ _ _ _ c2 c3)
  have d1 := cross_diagonal_at q c
  have ePi : Γ ⊢[PRAAx] ap2 (GaussianExponentialAddition.productF f f) q (GaussianExponentialAddition.productData f f R x₁ y) ≐
      qmul A Z :=
    (GaussianNameArithmetic.multiply_at (nameF f) (nameF f) (data R x₁) (data R y) q).eqTrans
      (recode_fixed _ (qmul_canonical _ _))
  have c4 := cross_trans _ _ _ _ _ _ (same_input_cross f R _ x₁ iR₁ ix₁)
    (cross_symm _ _ _ _ (PrimeRemainderPositiveLaplaceExponentialRepresentative.original_exponential N b J₁ W hN hb hW))
  have d2 := cross_at _ _ _ _ k q c4
  have hk : Γ ⊢[PRAAx] le (unit q) (unit k) := unit_monotone (le_add_right _ _)
  have d2' : Γ ⊢[PRAAx] distanceBounded A κ₁ two (unit q) :=
    distance_two_errors _ _ _ _ _ (unit_positive k) (unit_positive q) (unit_positive q) hk (le_refl _) d2
  have hV := GaussianNameBounds.sample_bound PrimeRemainderPositiveLaplaceExponentialRepresentative.nameF
    (PrimeRemainderPositiveLaplaceExponentialRepresentative.data N b J₁ W) q
    (PrimeRemainderPositiveLaplaceExponentialRepresentative.name_regular N b J₁ W hN hb)
  have d3 := GaussianNameArithmetic.product_distance A κ₁ Z Z two zero (unit q) B _ (unit_positive q) d2'
    (GaussianRationalPowerDifference.distance_refl_zero Z (unit q) (unit_positive q)) hZ hV
  have d4 := distance_triangle_same _ _ _ _ _ _ (unit_positive q)
    (distance_congr (.eqRefl _) ePi (.eqRefl _) (.eqRefl _) d1) d3
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) d4

/-! ### The kernel at the exponent zero -/

theorem zero_radius (W : PTm n) (hW : Γ ⊢[PRAAx] le one W) : Γ ⊢[PRAAx] radiusPoint zero W ≐ qzero :=
  (radius_congr (zero_mul W).eqSymm (one_mul W).eqSymm).eqTrans
    (GaussianEulerIncompleteFactorialDenominator.radius_rescale zero one W (le_refl one) hW)

/-- `|κ(0) - 1| ≤ 2/2^q`. -/
theorem rep_zero (q N b W : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] distanceBounded (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q N b zero W) qone
      two (unit q) := by
  let x₀ := expData N b (radiusPoint zero W)
  let R := GaussianNameBounds.U exponentF x₀
  have c1 := PrimeRemainderPositiveLaplaceExponentialRepresentative.original_exponential N b zero W hN hb hW
  have d := cross_diagonal_at q c1
  have z : Γ ⊢[PRAAx] ap2 exponentF (inputPrecision R q) x₀ ≐ qzero :=
    GaussianNameRingLaws.constant_zero_multiply_at logF (inputPrecision R q) (radiusPoint zero W)
      (GaussianPositiveRationalLogarithm.data b N) (zero_radius W hW)
  have e : Γ ⊢[PRAAx] GaussianRadiusExponentialName.sample exponentF R q x₀ ≐ qone :=
    (GaussianRadiusExponentialName.sample_at exponentF R q x₀).eqTrans
      ((GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) z).eqTrans
        (GaussianGammaCanonicalTailExponential.scalar_zero_point _))
  exact distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) d

/-! ### Bounds and readings of the factor -/

/-- `|E_K(z)| ≤ 1 + 3^U U` for a canonical `z` with `|z| ≤ U`. -/
theorem exp_bound (z U K : PTm n) (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z U one) :
    Γ ⊢[PRAAx] bounded (scalarSum z K) (one+pw (num 3) U*U) one := by
  have d0 : Γ ⊢[PRAAx] distanceBounded z qzero U one :=
    bound_congr (GaussianRationalReconstruction.qsub_zero_right z hc).eqSymm (.eqRefl _) (.eqRefl _) hz
  have lip := GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz z qzero U U one K (le_refl one) hz
    (GaussianMonicResidualRadius.zero_bounded U one (le_refl one)) d0
  have lip' : Γ ⊢[PRAAx] distanceBounded (scalarSum z K) qone (pw (num 3) U*U) one :=
    distance_congr (.eqRefl _) (GaussianGammaCanonicalTailExponential.scalar_zero_point K) (.eqRefl _) (.eqRefl _) lip
  have sum := GaussianRationalPowerDifference.bounded_sum_one GaussianRationalReciprocal.qone_bounded lip'
  exact bound_congr (GaussianRationalLinearProduct.add_sub_right qone _ (GaussianRationalFiniteSum.sum_canonical _ _ _))
    (.eqRefl _) (.eqRefl _) sum

theorem factor_at (N b r₁ r q : PTm n) :
    Γ ⊢[PRAAx] factor N b r₁ r q ≐
      scalarSum (ap2 exponentF (inputPrecision (expRadius N b r₁ r) (productClock N b r₁ r q)) (expData N b r))
        (index (expRadius N b r₁ r) (productClock N b r₁ r q)) :=
  GaussianRadiusExponentialName.sample_at exponentF _ _ _

theorem factor_canonical (N b r₁ r q : PTm n) : Γ ⊢[PRAAx] canonical (factor N b r₁ r q) :=
  GaussianRadiusExponentialName.sample_canonical _ _ _ _

/-- Every longer truncation of the exponential at every later exponent sample is within `2^-k` of
the factor, `k` the product clock. -/
theorem factor_reference (N b r₁ r q j K : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] le (inputPrecision (expRadius N b r₁ r) (productClock N b r₁ r q)) j)
    (hK : Γ ⊢[PRAAx] le (index (expRadius N b r₁ r) (productClock N b r₁ r q)) K) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum (ap2 exponentF j (expData N b r)) K) (factor N b r₁ r q) one
      (unit (productClock N b r₁ r q)) :=
  finite_reference exponentF _ _ _ j K (radius_input_right N b r₁ r hN hb) hj hK

theorem product_clock_le (N b r₁ r q : PTm n) : Γ ⊢[PRAAx] le q (productClock N b r₁ r q) := le_add_right _ _

#print axioms product_law
#print axioms rep_zero
#print axioms exp_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogProduct
