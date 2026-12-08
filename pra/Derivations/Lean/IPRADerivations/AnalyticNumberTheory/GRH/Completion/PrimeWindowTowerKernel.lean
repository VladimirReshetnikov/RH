import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianTranslatedNonconstant
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPoleSample

/-!
# The kernel table of Newman's method in the variable of the unit disk

In the reference argument the function is divided by `exp(2 - U·z - X·(1 + X·z)²/4)` on the
circle `|z| = 1/X`. With `z = w/X` the reciprocal of that factor is `exp(H(w))`,

    H(w) = κ·(1 + w)² + λ·w - 2,    κ = X/4,  λ = U/X.

Here the three coefficients of `H` are nonnegative rationals with a common denominator `d`: for
natural numbers `p`, `l`, `d` with `d ≥ 1`,

    κ = (p + 2·d)/d,   λ = l/d,   H(w) = κ·w² + (2·κ + λ)·w + p/d,

so that `H(0) = κ - 2 = p/d`.

* `exponentTable p l d` is the coefficient table of `H` (length `3`), `exponent_evaluation` its
  value in Horner form and `exponent_center` its value `p/d` at `0`.
* `kernelTable p l d K = GaussianRationalPolynomialExponential.polynomial (exponentTable p l d) 2 K`
  is the coefficient table of `Σ_{j ≤ K} H(w)^j/j!`; it has length `2·K + 1`
  (`kernel_length`) and the value `scalarSum (H(w)) K` at `w` (`kernel_evaluation`).
* `kernel_center`: the value at `0` is `scalarSum (p/d) K`.
* `kernel_floor`: if `j ≤ K` and `(A + 2)·j!·d^j ≤ p^j`, then `|kernelTable(0)| ≥ A + 2`. This is
  the hypothesis `kernel` of `PrimeWindowTowerContourReduction.tower_supply_of_contour_mean`.

The module proves no upper bound for the kernel on the unit circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (original_monomial_lower)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (canonical evaluate ofGaussian_canonical positive_product qadd qmul
  qzero)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMonicReduction (singleton singleton_evaluation singleton_length)
open GaussianRationalPolynomialBuffers (added added_evaluation added_length appendZero
  append_evaluation append_length leftPad pad_evaluation pad_length)
open GaussianRationalPolynomialExponential (factorial_positive polynomial polynomial_evaluation
  polynomial_length scalarBody scalarSum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qzero_add)
open GaussianTranslatedNonconstant (recode_eq)
open PrincipalRawPoleSample (lower_weaken)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The exponent -/

/-- The leading coefficient `κ = (p + 2·d)/d`. -/
def quadraticCoefficient (p d : PTm n) : PTm n := radiusPoint (p+two*d) d

/-- The linear coefficient `2·κ + λ = (2·p + 4·d + l)/d`. -/
def linearCoefficient (p l d : PTm n) : PTm n := radiusPoint (two*p+num 4*d+l) d

/-- The constant coefficient `κ - 2 = p/d`. -/
def constantCoefficient (p d : PTm n) : PTm n := radiusPoint p d

/-- The table of the linear polynomial `κ·w + (2·κ + λ)`. -/
def slopeTable (p l d : PTm n) : PTm n :=
  added (appendZero (singleton (quadraticCoefficient p d)))
    (leftPad (singleton (linearCoefficient p l d)) one) two

/-- The coefficient table of `H(w) = κ·w² + (2·κ + λ)·w + p/d`. -/
def exponentTable (p l d : PTm n) : PTm n :=
  added (appendZero (slopeTable p l d)) (leftPad (singleton (constantCoefficient p d)) two)
    (succ two)

ipra_subst quadraticCoefficient
ipra_subst linearCoefficient
ipra_subst constantCoefficient
ipra_subst slopeTable
ipra_subst exponentTable

theorem exponent_length (p l d : PTm n) :
    Γ ⊢[PRAAx] length (exponentTable p l d) ≐ succ two :=
  added_length _ _ _

theorem slope_evaluation (p l d w : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (slopeTable p l d) w ≐
      qadd (qmul (quadraticCoefficient p d) w) (linearCoefficient p l d) := by
  have hA : Γ ⊢[PRAAx] length (appendZero (singleton (quadraticCoefficient p d))) ≐ two :=
    (append_length _).eqTrans (congrSucc (singleton_length _))
  have hB : Γ ⊢[PRAAx] length (leftPad (singleton (linearCoefficient p l d)) one) ≐ two :=
    (pad_length _ one).eqTrans
      ((congrAdd (.eqRefl one) (singleton_length _)).eqTrans (by ipra_ring))
  exact (added_evaluation _ _ _ w hA hB).eqTrans
    (qadd_congr
      ((append_evaluation _ w).eqTrans
        (qmul_congr ((singleton_evaluation _ w).eqTrans
          (recode_eq _ (ofGaussian_canonical _ _ hd))) (.eqRefl w)))
      ((pad_evaluation _ one w).eqTrans
        ((singleton_evaluation _ w).eqTrans (recode_eq _ (ofGaussian_canonical _ _ hd)))))

/-- **The value of the exponent.** `H(w) = (κ·w + (2·κ + λ))·w + p/d`. -/
theorem exponent_evaluation (p l d w : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (exponentTable p l d) w ≐
      qadd (qmul (qadd (qmul (quadraticCoefficient p d) w) (linearCoefficient p l d)) w)
        (constantCoefficient p d) := by
  have hSlope : Γ ⊢[PRAAx] length (slopeTable p l d) ≐ two := added_length _ _ _
  have hA : Γ ⊢[PRAAx] length (appendZero (slopeTable p l d)) ≐ succ two :=
    (append_length _).eqTrans (congrSucc hSlope)
  have hB : Γ ⊢[PRAAx] length (leftPad (singleton (constantCoefficient p d)) two) ≐ succ two :=
    (pad_length _ two).eqTrans
      ((congrAdd (.eqRefl two) (singleton_length _)).eqTrans (by ipra_ring))
  exact (added_evaluation _ _ _ w hA hB).eqTrans
    (qadd_congr
      ((append_evaluation _ w).eqTrans (qmul_congr (slope_evaluation p l d w hd) (.eqRefl w)))
      ((pad_evaluation _ two w).eqTrans
        ((singleton_evaluation _ w).eqTrans (recode_eq _ (ofGaussian_canonical _ _ hd)))))

/-- **The value of the exponent at the centre.** `H(0) = p/d`. -/
theorem exponent_center (p l d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (exponentTable p l d) qzero ≐ radiusPoint p d :=
  (exponent_evaluation p l d qzero hd).eqTrans
    ((qadd_congr (qmul_zero_right _) (.eqRefl _)).eqTrans
      (qzero_add _ (ofGaussian_canonical _ _ hd)))

/-! ## The kernel -/

/-- The coefficient table of `Σ_{j ≤ K} H(w)^j/j!`. -/
def kernelTable (p l d K : PTm n) : PTm n := polynomial (exponentTable p l d) two K

ipra_subst kernelTable

theorem kernel_length (p l d K : PTm n) :
    Γ ⊢[PRAAx] length (kernelTable p l d K) ≐ succ (K*two) :=
  polynomial_length _ _ _

/-- **The value of the kernel.** -/
theorem kernel_evaluation (p l d K w : PTm n) :
    Γ ⊢[PRAAx] evaluate (kernelTable p l d K) w ≐
      scalarSum (evaluate (exponentTable p l d) w) K :=
  polynomial_evaluation _ _ _ w (exponent_length p l d)

/-- **The value of the kernel at the centre.** -/
theorem kernel_center (p l d K : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (kernelTable p l d K) qzero ≐ scalarSum (radiusPoint p d) K :=
  (kernel_evaluation p l d K qzero).eqTrans
    (sum_index_congr scalarBody (.eqRefl _) (exponent_center p l d hd))

/-- **The floor of the kernel at the centre.** If `j ≤ K` and `(A + 2)·j!·d^j ≤ p^j`, the value
of the kernel at `0` is at least `A + 2` in absolute value. -/
theorem kernel_floor (p l d K j A : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] le j K)
    (large : Γ ⊢[PRAAx] le ((A+two)*(fact j*pw d j)) (pw p j)) :
    Γ ⊢[PRAAx] lower (evaluate (kernelTable p l d K) qzero) (A+two) one := by
  have hden : Γ ⊢[PRAAx] le one (fact j*pw d j) :=
    positive_product _ _ (factorial_positive j) (pw_one_le hd j)
  have term := original_monomial_lower (Γ := Γ) p d j K hd hj
  have floor : Γ ⊢[PRAAx] lower (scalarSum (radiusPoint p d) K) (A+two) one :=
    lower_weaken _ (A+two) one (pw p j) (fact j*pw d j) (le_refl one) hden
      (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm large) term
  exact lower_congr (kernel_center p l d K hd).eqSymm (.eqRefl _) (.eqRefl _) floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernel
