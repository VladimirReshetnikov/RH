import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelCircleAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelSquare
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-!
# The kernel of Newman's method on the unit circle

Notation: `H(w) = κ·w² + (2·κ + λ)·w + (κ - 2)` is the exponent of the kernel
(`PrimeWindowTowerKernel.exponentTable p l d`, `κ = (p + 2·d)/d`, `λ = l/d`), `S_K(x)` is the
finite exponential sum `scalarSum x K`, and for a point `w` of the unit circle (`w·w̄ = 1`)

    s = w + w̄ = 2·Re w,    ρ(s) = (κ·s + (2·κ + λ))·s - 4 = 2·Re H(w).

The cutoff is `K = circleCutoff p l d T`, the kernel is `Q = kernelTable p l d K`, and
`|Q(w)|² = Q(w)·conj(Q(w))`. The error numerator is `circleCap p l d = 3^R + 1` with
`R = circleRadius p l d = 2·(4·p + 6·d + l)`. A real inequality `x ≤ y + A/B` between Gaussian
rationals on the real axis is `RationalValueBounds.upper (fstT x) (fstT y) A B`, and `x ≤ y` is
`rationalLE (fstT x) (fstT y)`.

* `kernel_circle_square`: `| |Q(w)|² - S_K(ρ(s)) | ≤ 1/2^T`.
* `left_half_general`: if `Re w ≤ 0` (that is, `σ = -s` is nonnegative), then for every
  nonnegative real `g ≤ (κ·n₊ + λ)·σ + 4 = -ρ(s)`, where `n₊ = |1 + w|²`,

      |Q(w)|²·S_K(g) ≤ 1 + (3^R + 1)/2^T.

* `left_half`: the same for every nonnegative real `g ≤ λ·σ + 4`.
* `right_half_general`: if `Re w ≥ 0`, then for every nonnegative real
  `B ≥ (κ·s + (2·κ + λ))·s = ρ(s) + 4`,

      |Q(w)|²·S_K(4) ≤ S_K(B) + (3^R + 1)/2^T.

* `right_half`: the same for every nonnegative real `B ≥ (4·κ + λ)·s`.

In the variable `z = c + w/X` of Newman's method, `κ = X/4` and `λ = U/X`, a term `t^(-(z - c))`
has squared absolute value `exp(-s·log t/X)`. On the left half circle `g = σ·log t/X` satisfies
`g ≤ λ·σ` exactly when `log t ≤ U`. On the right half circle `B = s·log t/X` satisfies
`B ≥ (4·κ + λ)·s` exactly when `log t ≥ U + X²`. The module does not introduce the terms
`t^(-(z - c))` and does not multiply these bounds with them.

The hypothesis on `w` is `w·w̄ = 1` (`unit_product` derives it from `qnormSq w = 1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernelCircle

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianExponentialRealPart (conjugate_product norm_square_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianNamedPositiveExponentialOrder (scalar_coordinate_distance)
open GaussianPositiveExponentialOrder (scalar_sum_monotone)
open GaussianPositiveExponentialProduct (positive_scalar_sum real_product scalar_le_add)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_add positive_congr positive_multiply
  positive_natural)
open GaussianRationalConjugation (point point_bound point_congr point_one)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (canonical evaluate qadd qadd_canonical qmul qmul_canonical qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative qnormSq qsub)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalPowerAlgebra (norm_one qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_negative qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone_canonical)
open GaussianReciprocalHorner (qadd_commutative qmul_one_right)
open GaussianScalarExponentialProductTail (actual_scalar_product_dyadic rectangleCutoff)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (embed_congr)
open RationalValueBounds (upper upper_of_radius upper_order_left upper_order_right)
open PrimeWindowTowerKernel
open PrimeWindowTowerKernelCircleAlgebra
open PrimeWindowTowerKernelSquare (exponent_bounded kernelRadius kernel_radius_positive
  scalar_sum_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The unit circle -/

/-- A point of squared absolute value `1` satisfies `w·w̄ = 1`. -/
theorem unit_product (w : PTm n) (hu : Γ ⊢[PRAAx] qnormSq w ≐ fraction one one) :
    Γ ⊢[PRAAx] qmul w (point w) ≐ qone :=
  (conjugate_product w).eqTrans
    ((embed_congr (hu.eqTrans norm_one.eqSymm)).eqTrans
      ((conjugate_product qone).eqSymm.eqTrans
        ((qmul_congr (.eqRefl _) point_one).eqTrans (qmul_one_right qone qone_canonical))))

/-- A point with `w·w̄ = 1` has absolute value at most `1`. -/
theorem unit_bounded (w : PTm n) (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx] bounded w one one := by
  have e : Γ ⊢[PRAAx] RationalGaussianEmbedding.embed (qnormSq w) ≐
      RationalGaussianEmbedding.embed (qnormSq (qone : PTm n)) :=
    (conjugate_product w).eqSymm.eqTrans
      (unit.eqTrans
        ((qmul_one_right qone qone_canonical).eqSymm.eqTrans
          ((qmul_congr (.eqRefl _) point_one.eqSymm).eqTrans (conjugate_product qone))))
  have r := RationalGaussianEmbedding.rational_equal_of_embed _ _ e
  have order : Γ ⊢[PRAAx] rationalLE (qnormSq w) (qnormSq (qone : PTm n)) :=
    le_congr (.eqRefl _) r (le_refl _)
  exact RationalArgmin.transitive order
    (GaussianRationalPowerAlgebra.unit_bounded qone norm_one)

/-! ## Order on the real axis -/

/-- Equal Gaussian rationals have ordered real parts. -/
theorem real_order_of_eq {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] rationalLE (fstT x) (fstT y) :=
  rationalLE_congr (.eqRefl _) (congrFst e) (RationalArgmin.reflexive _)

/-- Adding a nonnegative real number does not decrease the real part. -/
theorem real_le_add (x y : PTm n) (hx : Γ ⊢[PRAAx] canonical x) (hy : Γ ⊢[PRAAx] positive y) :
    Γ ⊢[PRAAx] rationalLE (fstT x) (fstT (qadd x y)) :=
  rationalLE_congr (.eqRefl _) (RationalGaussianRealPart.real_add x y).eqSymm
    (scalar_le_add (fstT x) (fstT y) hx.andE₂.andE₁ hy.andE₂)

/-- The squared absolute value `q·q̄` is a nonnegative real number. -/
theorem norm_product_positive (q : PTm n) : Γ ⊢[PRAAx] positive (qmul q (point q)) :=
  positive_congr (conjugate_product q).eqSymm (norm_square_positive q)

/-- Multiplication by a nonnegative real number preserves the order of the real parts. -/
theorem real_product_monotone (c x y : PTm n) (hc : Γ ⊢[PRAAx] positive c)
    (hx : Γ ⊢[PRAAx] positive x) (hy : Γ ⊢[PRAAx] positive y)
    (h : Γ ⊢[PRAAx] rationalLE (fstT x) (fstT y)) :
    Γ ⊢[PRAAx] rationalLE (fstT (qmul c x)) (fstT (qmul c y)) :=
  rationalLE_congr (real_product c x hx.andE₁).eqSymm (real_product c y hy.andE₁).eqSymm
    (RationalArithmetic.multiply_monotone (fstT c) (fstT x) (fstT y) hc.andE₂ h)

/-! ## The cutoff -/

/-- A bound for twice the real part of the exponent on the unit circle. -/
def circleRadius (p l d : PTm n) : PTm n := kernelRadius p l d+kernelRadius p l d

/-- The cutoff of the kernel on the circle for the accuracy `1/2^T`. -/
def circleCutoff (p l d T : PTm n) : PTm n := rectangleCutoff (circleRadius p l d) T

/-- The numerator of the error of the bounds on the circle. -/
def circleCap (p l d : PTm n) : PTm n := pw (num 3) (circleRadius p l d)+one

ipra_subst circleRadius
ipra_subst circleCutoff [rectangleCutoff, GaussianScalarExponentialProductTail.reserve,
  GaussianScalarExponentialProductTail.growthExponent]
ipra_subst circleCap

/-- Twice the real part of the exponent: `ρ(s) = (κ·s + (2·κ + λ))·s - 4` at `s = w + w̄`. -/
def realExponent (p l d w : PTm n) : PTm n := qsub (quadratic p l d (qadd w (point w))) fourPoint

/-- The squared absolute value of the kernel at `w`, at the cutoff `circleCutoff p l d T`. -/
def kernelNorm (p l d T w : PTm n) : PTm n :=
  qmul (evaluate (kernelTable p l d (circleCutoff p l d T)) w)
    (point (evaluate (kernelTable p l d (circleCutoff p l d T)) w))

section Circle

variable (p l d T w : PTm n)

theorem circle_radius_positive (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (circleRadius p l d) :=
  le_trans (kernel_radius_positive p l d hd) (le_add_right _ _)

theorem four_bounded (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (fourPoint : PTm n) (circleRadius p l d) one := by
  have small : Γ ⊢[PRAAx] le (num 4) (circleRadius p l d) := by
    have h6 : Γ ⊢[PRAAx] le (num 6) (num 6*d) :=
      le_congr (Common.mul_one_right (num 6)) (.eqRefl _) (mul_le_mul_left (num 6) hd)
    exact le_trans (le_trans (le_succ_self (num 4)) (le_succ_self (succ (num 4))))
      (le_trans h6 (le_trans (le_trans (le_add_left (num 6*d) (num 4*p)) (le_add_right _ l))
        (le_add_right _ _)))
  exact bounded_radius_mono_same (le_refl one) small (natural_point_bound (num 4))

/-- The exponent on the unit circle is at most `circleRadius` in absolute value. -/
theorem exponent_circle_bounded (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx] bounded (evaluate (exponentTable p l d) w) (circleRadius p l d) one :=
  bounded_radius_mono_same (le_refl one) (le_add_right _ _)
    (exponent_bounded p l d w hd (unit_bounded w unit))

/-- Twice the real part of the exponent is at most `circleRadius` in absolute value. -/
theorem real_exponent_bounded (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx] bounded (realExponent p l d w) (circleRadius p l d) one := by
  have hh := exponent_bounded p l d w hd (unit_bounded w unit)
  exact bound_congr (exponent_real_part p l d w hd unit) (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ one (le_refl one) hh (point_bound _ _ one (le_refl one) hh))

/-- **The squared absolute value of the kernel on the unit circle.**
`| |Q(w)|² - S_K((κ·s + (2·κ + λ))·s - 4) | ≤ 1/2^T` for `w·w̄ = 1`, `s = w + w̄`. -/
theorem kernel_circle_square (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx] distanceBounded (kernelNorm p l d T w)
      (scalarSum (realExponent p l d w) (circleCutoff p l d T)) one (pw two T) := by
  have value := kernel_evaluation (Γ := Γ) p l d (circleCutoff p l d T) w
  exact distance_congr (qmul_congr value.eqSymm (point_congr value.eqSymm))
    (sum_index_congr scalarBody (.eqRefl _) (exponent_real_part p l d w hd unit))
    (.eqRefl _) (.eqRefl _)
    (scalar_sum_square (evaluate (exponentTable p l d) w) (circleRadius p l d) T
      (circle_radius_positive p l d hd) (exponent_circle_bounded p l d w hd unit))

/-- **The kernel times a finite exponential.** For `|x| ≤ circleRadius`:
`| |Q(w)|²·S_K(x) - S_K(x + ρ(s)) | ≤ (3^R + 1)/2^T`. -/
theorem kernel_times_exponential (x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (hx : Γ ⊢[PRAAx] bounded x (circleRadius p l d) one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (kernelNorm p l d T w) (scalarSum x (circleCutoff p l d T)))
      (scalarSum (qadd x (realExponent p l d w)) (circleCutoff p l d T))
      (circleCap p l d) (pw two T) := by
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have sq := kernel_circle_square p l d T w hd unit
  have cap := GaussianPositiveExponentialMajorant.disk_bound x (circleRadius p l d)
    (circleCutoff p l d T) hx
  have first := distance_mul_left_one hT cap sq
  have second := actual_scalar_product_dyadic x (realExponent p l d w) (circleRadius p l d) T
    (circle_radius_positive p l d hd) hx (real_exponent_bounded p l d w hd unit)
  exact distance_congr (qmul_commutative _ _) (.eqRefl _)
    (by unfold circleCap; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hT first second)

/-! ## The left half circle -/

theorem kappa_positive (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] positive (quadraticCoefficient p d) := actual_positive_fraction _ d hd

theorem left_exponent_positive (hd : Γ ⊢[PRAAx] le one d)
    (left : Γ ⊢[PRAAx] positive (qnegative (qadd w (point w)))) :
    Γ ⊢[PRAAx] positive (leftExponent p l d w) :=
  positive_add _ _
    (positive_multiply _ _
      (positive_add _ _
        (positive_multiply _ _ (kappa_positive p d hd) (norm_product_positive _))
        (actual_positive_fraction l d hd))
      left)
    (positive_natural (num 4))

/-- **The kernel on the left half circle, general form.** If `σ = -(w + w̄)` is nonnegative,
then for every nonnegative real `g ≤ (κ·n₊ + λ)·σ + 4`:
`|Q(w)|²·S_K(g) ≤ 1 + (3^R + 1)/2^T`. -/
theorem left_half_general (g : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (left : Γ ⊢[PRAAx] positive (qnegative (qadd w (point w))))
    (hg : Γ ⊢[PRAAx] positive g)
    (hle : Γ ⊢[PRAAx] rationalLE (fstT g) (fstT (leftExponent p l d w))) :
    Γ ⊢[PRAAx] upper
      (fstT (qmul (kernelNorm p l d T w) (scalarSum g (circleCutoff p l d T))))
      (fstT (qone : PTm n)) (circleCap p l d) (pw two T) := by
  let K := circleCutoff p l d T
  let m := leftExponent p l d w
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have em := left_exponent p l d w hd unit
  have hm : Γ ⊢[PRAAx] positive m := left_exponent_positive p l d w hd left
  have bm : Γ ⊢[PRAAx] bounded m (circleRadius p l d) one :=
    bound_congr em.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ one (le_refl one) (real_exponent_bounded p l d w hd unit))
  have zero : Γ ⊢[PRAAx] qadd m (realExponent p l d w) ≐ qzero :=
    (qadd_congr em (.eqRefl _)).eqTrans
      ((qadd_commutative _ _).eqTrans (add_negative_cancel _))
  have reading := distance_congr (.eqRefl _)
    ((sum_index_congr scalarBody (.eqRefl _) zero).eqTrans (scalar_zero_point K))
    (.eqRefl _) (.eqRefl _) (kernel_times_exponential p l d T w m hd unit bm)
  have top := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hT reading)
  have order := real_product_monotone (kernelNorm p l d T w) (scalarSum g K) (scalarSum m K)
    (norm_product_positive _) (positive_scalar_sum g K hg) (positive_scalar_sum m K hm)
    (scalar_sum_monotone g m K hg hm hle)
  exact upper_order_left
    (fstT (qmul (kernelNorm p l d T w) (scalarSum g K)))
    (fstT (qmul (kernelNorm p l d T w) (scalarSum m K))) (fstT (qone : PTm n))
    (circleCap p l d) (pw two T) order top

/-- **The kernel on the left half circle.** If `σ = -(w + w̄)` is nonnegative, then for every
nonnegative real `g ≤ λ·σ + 4`: `|Q(w)|²·S_K(g) ≤ 1 + (3^R + 1)/2^T`. -/
theorem left_half (g : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (left : Γ ⊢[PRAAx] positive (qnegative (qadd w (point w))))
    (hg : Γ ⊢[PRAAx] positive g)
    (hle : Γ ⊢[PRAAx] rationalLE (fstT g)
      (fstT (qadd (qmul (shiftCoefficient l d) (qnegative (qadd w (point w)))) fourPoint))) :
    Γ ⊢[PRAAx] upper
      (fstT (qmul (kernelNorm p l d T w) (scalarSum g (circleCutoff p l d T))))
      (fstT (qone : PTm n)) (circleCap p l d) (pw two T) := by
  have rest : Γ ⊢[PRAAx] positive
      (qmul (qmul (quadraticCoefficient p d) (plusNorm w)) (qnegative (qadd w (point w)))) :=
    positive_multiply _ _
      (positive_multiply _ _ (kappa_positive p d hd) (norm_product_positive _)) left
  have split := RationalArgmin.transitive
    (real_le_add _ _ (qadd_canonical _ _) rest)
    (real_order_of_eq (left_split p l d w hd).eqSymm)
  exact left_half_general p l d T w g hd unit left hg (RationalArgmin.transitive hle split)

/-! ## The right half circle -/

theorem quadratic_positive (hd : Γ ⊢[PRAAx] le one d)
    (right : Γ ⊢[PRAAx] positive (qadd w (point w))) :
    Γ ⊢[PRAAx] positive (quadratic p l d (qadd w (point w))) :=
  positive_multiply _ _
    (positive_add _ _ (positive_multiply _ _ (kappa_positive p d hd) right)
      (actual_positive_fraction _ d hd))
    right

/-- **The kernel on the right half circle, general form.** If `s = w + w̄` is nonnegative, then
for every nonnegative real `B ≥ (κ·s + (2·κ + λ))·s`:
`|Q(w)|²·S_K(4) ≤ S_K(B) + (3^R + 1)/2^T`. -/
theorem right_half_general (B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (right : Γ ⊢[PRAAx] positive (qadd w (point w)))
    (hB : Γ ⊢[PRAAx] positive B)
    (hle : Γ ⊢[PRAAx] rationalLE (fstT (quadratic p l d (qadd w (point w)))) (fstT B)) :
    Γ ⊢[PRAAx] upper
      (fstT (qmul (kernelNorm p l d T w) (scalarSum fourPoint (circleCutoff p l d T))))
      (fstT (scalarSum B (circleCutoff p l d T))) (circleCap p l d) (pw two T) := by
  let K := circleCutoff p l d T
  let A := quadratic p l d (qadd w (point w))
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have hA : Γ ⊢[PRAAx] positive A := quadratic_positive p l d w hd right
  have sum : Γ ⊢[PRAAx] qadd fourPoint (realExponent p l d w) ≐ A :=
    qadd_qsub_cancel A fourPoint (qmul_canonical _ _)
  have reading := distance_congr (.eqRefl _) (sum_index_congr scalarBody (.eqRefl _) sum)
    (.eqRefl _) (.eqRefl _)
    (kernel_times_exponential p l d T w fourPoint hd unit (four_bounded p l d hd))
  have top := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hT reading)
  exact upper_order_right
    (fstT (qmul (kernelNorm p l d T w) (scalarSum fourPoint K)))
    (fstT (scalarSum A K)) (fstT (scalarSum B K)) (circleCap p l d) (pw two T) top
    (scalar_sum_monotone A B K hA hB hle)

/-- **The kernel on the right half circle.** If `s = w + w̄` is nonnegative, then for every
nonnegative real `B ≥ (4·κ + λ)·s`: `|Q(w)|²·S_K(4) ≤ S_K(B) + (3^R + 1)/2^T`. -/
theorem right_half (B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (right : Γ ⊢[PRAAx] positive (qadd w (point w)))
    (hB : Γ ⊢[PRAAx] positive B)
    (hle : Γ ⊢[PRAAx] rationalLE
      (fstT (qmul (farCoefficient p l d) (qadd w (point w)))) (fstT B)) :
    Γ ⊢[PRAAx] upper
      (fstT (qmul (kernelNorm p l d T w) (scalarSum fourPoint (circleCutoff p l d T))))
      (fstT (scalarSum B (circleCutoff p l d T))) (circleCap p l d) (pw two T) := by
  have rest : Γ ⊢[PRAAx] positive
      (qmul (qmul (quadraticCoefficient p d) (minusNorm w)) (qadd w (point w))) :=
    positive_multiply _ _
      (positive_multiply _ _ (kappa_positive p d hd) (norm_product_positive _)) right
  have split := RationalArgmin.transitive
    (real_le_add _ _ (qmul_canonical _ _) rest)
    (real_order_of_eq (right_split p l d w hd unit).eqSymm)
  exact right_half_general p l d T w B hd unit right hB (RationalArgmin.transitive split hle)

end Circle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernelCircle
