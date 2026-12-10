import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalWindowExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentPower
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialImaginaryAxis
import IPRADerivations.Analysis.Exponential.FiniteSeries.BinomialComparison.ExponentialBinomialSum
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes

/-!
# The factor of one step of a vertical path: `|E_K(a/2)^t| ≤ (1 + 2^-p)^t`

Notation of `VerticalWindowFamily`: along a path with the step vector `m` the weight of the node
`i` is multiplied at every change of centre by `λ = E_K(a/2)`, `a = −ℓ_i·m`, `E_K = scalarSum · K`
the truncated exponential, `K = anchorDegree R p` the degree at which the addition law holds with
error `2^-p` on `|·| ≤ R`. For a purely imaginary step vector the arguments `a` are purely
imaginary (`GaussianExponentialImaginaryAxis.imaginary a`: `conj a ≐ −a`) and `|λ|` is almost one.

## Results

* `half_imaginary`: `a/2 = qmul a half` is purely imaginary when `a` is;
* `step_factor_sharp`: **`|E_K(a/2)| ≤ (2^p+1)/2^p`** for `K ≐ anchorDegree R p`, `1 ≤ R`,
  `|a| ≤ R`, `a` purely imaginary (the sharp replacement of
  `VerticalWindowExponential.step_factor_cap`, `|E_K(a/2)| ≤ 3^R`);
  `step_factor_sharp_half`: the same from `|a/2| ≤ R`;
* `step_power_sharp`: `|E_K(a/2)^t| ≤ (2^p+1)^t/(2^p)^t`;
* `euler_three`: `(S+1)^S ≤ 3·S^S` for `1 ≤ S`; `ratio_three`: `(S+1)^t ≤ 3·S^t` for `t ≤ S`;
  `ratio_two`: `(S+1)^t ≤ 2·S^t` for `2·t ≤ S+1` (natural numbers);
* `step_power_three`: **`|E_K(a/2)^t| ≤ 3`** for `t ≤ 2^p`;
  `step_power_two`: `|E_K(a/2)^t| ≤ 2` for `2·t ≤ 2^p + 1`.

Not proved here: that the argument `a` is purely imaginary (`himag`), `1 ≤ R`, `|a| ≤ R` and the
degree equation `K ≐ anchorDegree R p` are hypotheses. Nothing is proved for a step vector with a
nonzero real part.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalDominationPower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialImaginaryAxis (imaginary fixed_of_axis imaginary_real_multiple
  imaginary_axis_modulus)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (power bound_congr bounded_power)
open AnchorGermOverlap (anchorDegree half_rate_bound)
open RealSegmentPower (half_power decay_split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The factor of one step -/

/-- The point `1/2` is fixed by conjugation. -/
theorem half_fixed : Γ ⊢[PRAAx] point (LogDerivGermOverlap.half : PTm n) ≐ LogDerivGermOverlap.half :=
  fixed_of_axis _ (GaussianRationalHorner.ofGaussian_canonical _ _ Common.one_le_two)
    (GaussianPositiveExponentialTermBound.actual_positive_fraction one two Common.one_le_two).andE₁

/-- `a/2` is purely imaginary when `a` is. -/
theorem half_imaginary (a : PTm n) (himag : Γ ⊢[PRAAx] imaginary a) :
    Γ ⊢[PRAAx] imaginary (qmul a LogDerivGermOverlap.half) :=
  imaginary_real_multiple a _ himag half_fixed

/-- `|E_K(a/2)| ≤ (2^p+1)/2^p` for a purely imaginary `a`, `|a/2| ≤ R`, `K ≐ anchorDegree R p`. -/
theorem step_factor_sharp_half (a R p K : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] K ≐ anchorDegree R p)
    (ha : Γ ⊢[PRAAx] bounded (qmul a LogDerivGermOverlap.half) R one)
    (himag : Γ ⊢[PRAAx] imaginary a) :
    Γ ⊢[PRAAx] bounded (scalarSum (qmul a LogDerivGermOverlap.half) K) (pw two p+one) (pw two p) :=
  bound_congr
    (GaussianRationalFiniteSum.sum_index_congr scalarBody (congrSucc hK.eqSymm) (.eqRefl _))
    (.eqRefl _) (.eqRefl _)
    (imaginary_axis_modulus _ R p hR ha (half_imaginary a himag))

/-- **`|E_K(a/2)| ≤ (2^p+1)/2^p`** for a purely imaginary `a`, `|a| ≤ R`, `K ≐ anchorDegree R p`. -/
theorem step_factor_sharp (a R p K : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] K ≐ anchorDegree R p) (ha : Γ ⊢[PRAAx] bounded a R one)
    (himag : Γ ⊢[PRAAx] imaginary a) :
    Γ ⊢[PRAAx] bounded (scalarSum (qmul a LogDerivGermOverlap.half) K) (pw two p+one) (pw two p) :=
  step_factor_sharp_half a R p K hR hK (half_rate_bound a R ha) himag

/-- `|E_K(a/2)^t| ≤ (2^p+1)^t/(2^p)^t`. -/
theorem step_power_sharp (a R p K t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] K ≐ anchorDegree R p) (ha : Γ ⊢[PRAAx] bounded a R one)
    (himag : Γ ⊢[PRAAx] imaginary a) :
    Γ ⊢[PRAAx] bounded (power (scalarSum (qmul a LogDerivGermOverlap.half) K) t)
      (pw (pw two p+one) t) (pw (pw two p) t) :=
  bounded_power _ _ _ t (pw_one_le Common.one_le_two p) (step_factor_sharp a R p K hR hK ha himag)

/-! ### `(1 + 1/S)^t` for `t ≤ S` -/

/-- `(S+1)^S ≤ 3·S^S` for `1 ≤ S`. -/
theorem euler_three (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (pw (succ S) S) (num 3*pw S S) := by
  let T := succ (LeanProofs.IPRA.PTm.pred S)
  have e : Γ ⊢[PRAAx] S ≐ T := Common.pos_of_one_le hS
  have atT := ExponentialBinomialSum.en_le (Γ := Γ) (LeanProofs.IPRA.PTm.pred S)
  have atS := le_congr (congrAp2 _ e.eqSymm (.eqRefl _))
    (congrMul (.eqRefl (num 3)) (congrAp2 factF e.eqSymm (.eqRefl _))) atT
  have bound : Γ ⊢[PRAAx] le (fact S*pw (succ S) S) (fact S*(num 3*pw S S)) :=
    le_trans (ExponentialBinomialSum.eb_lower S)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (pw S S) atS))
  exact mul_le_cancel_at (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos S) bound

/-- `(S+1)^t ≤ 3·S^t` for `t ≤ S`, `1 ≤ S`. -/
theorem ratio_three (S t : PTm n) (hS : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le t S) :
    Γ ⊢[PRAAx] le (pw (S+one) t) (num 3*pw S t) :=
  decay_split S one S t (monus S t) (num 3) hS (eq_add_of_le ht)
    (le_congr (congrAp2 powF (.eqRefl S) (succ_eq_add_one S)) (.eqRefl _) (euler_three S hS))

/-- `(S+1)^t ≤ 2·S^t` for `2·t ≤ S+1`. -/
theorem ratio_two (S t : PTm n) (ht : Γ ⊢[PRAAx] le (two*t) (S+one)) :
    Γ ⊢[PRAAx] le (pw (S+one) t) (two*pw S t) :=
  half_power S one t (le_add_left one S)
    (le_congr (congrMul (.eqRefl two) (Common.mul_one_right' t)) (.eqRefl _) ht)

/-! ### The powers of the factor on `t ≤ 2^p` steps -/

/-- **`|E_K(a/2)^t| ≤ 3` for `t ≤ 2^p`.** -/
theorem step_power_three (a R p K t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] K ≐ anchorDegree R p) (ha : Γ ⊢[PRAAx] bounded a R one)
    (himag : Γ ⊢[PRAAx] imaginary a) (ht : Γ ⊢[PRAAx] le t (pw two p)) :
    Γ ⊢[PRAAx] bounded (power (scalarSum (qmul a LogDerivGermOverlap.half) K) t) (num 3) one :=
  let hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  bounded_radius_mono _ _ _ (num 3) one (pw_one_le hP t) (le_refl one)
    (le_congr (Common.mul_one_right' _) (.eqRefl _) (ratio_three (pw two p) t hP ht))
    (step_power_sharp a R p K t hR hK ha himag)

/-- `|E_K(a/2)^t| ≤ 2` for `2·t ≤ 2^p + 1`. -/
theorem step_power_two (a R p K t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] K ≐ anchorDegree R p) (ha : Γ ⊢[PRAAx] bounded a R one)
    (himag : Γ ⊢[PRAAx] imaginary a) (ht : Γ ⊢[PRAAx] le (two*t) (pw two p+one)) :
    Γ ⊢[PRAAx] bounded (power (scalarSum (qmul a LogDerivGermOverlap.half) K) t) two one :=
  let hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  bounded_radius_mono _ _ _ two one (pw_one_le hP t) (le_refl one)
    (le_congr (Common.mul_one_right' _) (.eqRefl _) (ratio_two (pw two p) t ht))
    (step_power_sharp a R p K t hR hK ha himag)

#print axioms step_factor_sharp
#print axioms step_power_sharp
#print axioms ratio_three
#print axioms ratio_two
#print axioms step_power_three
#print axioms step_power_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalDominationPower
