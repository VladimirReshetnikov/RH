import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernel
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.Exponential.PositiveAxis.GaussianPositiveExponentialMajorant

/-!
# The squared absolute value of the kernel through the real part of its exponent

For a Gaussian rational `h` let `S_K(h) = Σ_{j ≤ K} h^j/j!` (`scalarSum h K`) and let `h̄` be the
complex conjugate (`GaussianRationalConjugation.point h`). Then `S_K(h)·conj(S_K(h))` is the
square of the absolute value of `S_K(h)` and `h + h̄` is twice the real part of `h`.

* `scalar_sum_square`: if `|h| ≤ R` with a natural number `R ≥ 1`, and `K = rectangleCutoff R T`,
  then `|S_K(h)·conj(S_K(h)) - S_K(h + h̄)| ≤ 1/2^T`.
* `exponent_bounded`: on the closed unit disk the exponent `H` of the kernel
  (`PrimeWindowTowerKernel.exponentTable p l d`, `d ≥ 1`) satisfies
  `|H(w)| ≤ kernelRadius p l d = 4·p + 6·d + l`.
* `kernel_bounded`: for `|w| ≤ 1` and every cutoff `K`,
  `|kernelTable p l d K (w)| ≤ kernelCap p l d = 3^(kernelRadius p l d)`.
* `kernel_square`: for `|w| ≤ 1` and the cutoff `kernelCutoff p l d T`, the kernel
  `Q = kernelTable p l d (kernelCutoff p l d T)` satisfies

      |Q(w)·conj(Q(w)) - S_K(H(w) + conj(H(w)))| ≤ 1/2^T.

The squared absolute value of the kernel is therefore, up to `1/2^T`, the finite exponential sum
of the real number `2·Re H(w)`. The bound `kernel_bounded` does not use the real part of the
exponent: it is the same on the whole disk. The module does not evaluate `Re H(w)` on the unit
circle and proves no comparison of the exponential sum of `2·Re H(w)` with other quantities.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernelSquare

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalConjugation (point point_bound point_congr point_scalar_sum)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarExponentialProductTail (actual_scalar_product_dyadic rectangleCutoff)
open PrimeWindowTowerKernel

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The square of the absolute value of a finite exponential sum.** For `|h| ≤ R` and
`K = rectangleCutoff R T`: `|S_K(h)·conj(S_K(h)) - S_K(h + h̄)| ≤ 1/2^T`. -/
theorem scalar_sum_square (h R T : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hh : Γ ⊢[PRAAx] bounded h R one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (scalarSum h (rectangleCutoff R T)) (point (scalarSum h (rectangleCutoff R T))))
      (scalarSum (qadd h (point h)) (rectangleCutoff R T)) one (pw two T) :=
  distance_congr (qmul_congr (.eqRefl _) (point_scalar_sum h _).eqSymm) (.eqRefl _) (.eqRefl _)
    (.eqRefl _)
    (actual_scalar_product_dyadic h (point h) R T hR hh (point_bound h R one (le_refl one) hh))

/-- A bound for the exponent of the kernel on the closed unit disk. -/
def kernelRadius (p l d : PTm n) : PTm n := num 4*p+num 6*d+l

/-- The cutoff of the kernel for the accuracy `1/2^T`. -/
def kernelCutoff (p l d T : PTm n) : PTm n := rectangleCutoff (kernelRadius p l d) T

ipra_subst kernelRadius
ipra_subst kernelCutoff [rectangleCutoff, GaussianScalarExponentialProductTail.reserve,
  GaussianScalarExponentialProductTail.growthExponent]

theorem kernel_radius_positive (p l d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (kernelRadius p l d) :=
  le_trans hd (le_trans
    (le_congr (one_mul d) (.eqRefl _) (mul_le_mul_right d (Common.one_le_succ (num 5))))
    (le_trans (le_add_left (num 6*d) (num 4*p)) (le_add_right _ l)))

/-- **The exponent on the closed unit disk.** `|H(w)| ≤ 4·p + 6·d + l` for `|w| ≤ 1`. -/
theorem exponent_bounded (p l d w : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (evaluate (exponentTable p l d) w) (kernelRadius p l d) one := by
  have c₂ : Γ ⊢[PRAAx] bounded (quadraticCoefficient p d) (p+two*d) d := radius_bounded _ _ hd
  have c₁ : Γ ⊢[PRAAx] bounded (linearCoefficient p l d) (two*p+num 4*d+l) d :=
    radius_bounded _ _ hd
  have c₀ : Γ ⊢[PRAAx] bounded (constantCoefficient p d) p d := radius_bounded _ _ hd
  have slope := bounded_sum_same _ _ _ _ d hd (bounded_product_one_right hd c₂ hw) c₁
  have value := bounded_sum_same _ _ _ _ d hd (bounded_product_one_right hd slope hw) c₀
  exact bound_congr (exponent_evaluation p l d w hd).eqSymm
    (by unfold kernelRadius; ipra_ring) (.eqRefl _)
    (bounded_radius_mono_den (le_refl one) hd value)

/-- A bound for the kernel on the closed unit disk: `3^(4·p + 6·d + l)`. -/
def kernelCap (p l d : PTm n) : PTm n := pw (num 3) (kernelRadius p l d)

ipra_subst kernelCap

/-- **The kernel on the closed unit disk.** For every cutoff `K` and `|w| ≤ 1`:
`|kernelTable p l d K (w)| ≤ 3^(4·p + 6·d + l)`. -/
theorem kernel_bounded (p l d K w : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (evaluate (kernelTable p l d K) w) (kernelCap p l d) one :=
  bound_congr (kernel_evaluation p l d K w).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianPositiveExponentialMajorant.disk_bound _ _ K (exponent_bounded p l d w hd hw))

/-- **The squared absolute value of the kernel on the closed unit disk.** -/
theorem kernel_square (p l d T w : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (evaluate (kernelTable p l d (kernelCutoff p l d T)) w)
        (point (evaluate (kernelTable p l d (kernelCutoff p l d T)) w)))
      (scalarSum
        (qadd (evaluate (exponentTable p l d) w) (point (evaluate (exponentTable p l d) w)))
        (kernelCutoff p l d T)) one (pw two T) := by
  have value := kernel_evaluation (Γ := Γ) p l d (kernelCutoff p l d T) w
  exact distance_congr (qmul_congr value.eqSymm (point_congr value.eqSymm)) (.eqRefl _)
    (.eqRefl _) (.eqRefl _)
    (scalar_sum_square (evaluate (exponentTable p l d) w) (kernelRadius p l d) T
      (kernel_radius_positive p l d hd) (exponent_bounded p l d w hd hw))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernelSquare
