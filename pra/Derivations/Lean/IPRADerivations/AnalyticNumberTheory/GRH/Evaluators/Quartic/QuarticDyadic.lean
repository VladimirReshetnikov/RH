import IPRADerivations.Algebra.GroupAlgebra.GaussianDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticPrecision
import IPRADerivations.Analysis.Exponential.RationalPowers.RootWeightRational

/-!
# A dyadic tail clock for the quartic evaluator

If `b ≤ d*a` and `N ≥ 2^(d*t)`, the normalized distance between the
tables at `(N, K)` and `(M, K+r)` is at most `2m/2^t + N/2^K`. At
`N = 2^(d*t)` and `K = d*t+t` this sharpens to `(2m+1−2^(−r))/2^t`. The choice
`d = b` works for every positive rational exponent and recovers
the original `(4p+1)/2^t` budget used by the observation program.
The estimates concern the actual finite evaluator at positive rational
real exponents. They supply the real-axis cutoff and precision control.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.PTm (num pred)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The Gaussian distance between values encoded by nonnegative coefficients obeys the triangle inequality. -/
theorem quartic_dist_triangle (u v w : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] le (quarticDist u w) (quarticDist u v + quarticDist v w) :=
  LeanProofs.IPRA.Algebra.GaussianNorm.dist_triangle u v w

/-- The actual finer and longer table is close to the coarse table after clearing dyadic denominators. -/
theorem quartic_eval_dyadic_count {p m N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (hNM : Γ ⊢[PRAAx] le N M) (K r a b d t : PTm k)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d * a))
    (hN : Γ ⊢[PRAAx] le (pw two (d * t)) N) :
    Γ ⊢[PRAAx] le (pw two t * quarticDist (quarticTableValues rwG p m (pairT (K + r) (pairT a b)) M)
      (fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j))
      (two * m * pw two (K + r) + pw two t * (N * pred (pw two r))) := by
  let z := pairT (K + r) (pairT a b)
  let u := quarticTableValues rwG p m z M
  let v := quarticTableValues rwG p m z N
  let w := fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j
  let T := pw two t
  let W := rootWeight (K + r) a b (succ N)
  let P := two * m
  let E := N * pred (pw two r)
  have tail := quartic_eval_cauchy_count hp hpm hNM (K + r) a b
  have precise := quartic_eval_precision hp hpm N K r a b hb
  have bound : Γ ⊢[PRAAx] le (quarticDist u w) (P * W + E) :=
    le_trans (quartic_dist_triangle u v w) (Common.add_le_add tail precise)
  have decay := rw_relative_decay (K + r) a b (succ N) d t hb hab (le_trans hN (le_succ_self N))
  exact le_trans (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] T * (P * W + E) ≐ P * (T * W) + T * E by ipra_ring)
    (mul_le_mul_left T bound)) (add_le_add_right (T * E) (mul_le_mul_left P decay))

/-- The original cutoff and budget for arbitrary positive rational exponents. -/
theorem quartic_eval_dyadic {p m N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (hNM : Γ ⊢[PRAAx] le N M) (K r a b t : PTm k)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le (pw two (b * t)) N) :
    Γ ⊢[PRAAx] le (pw two t * quarticDist (quarticTableValues rwG p m (pairT (K + r) (pairT a b)) M)
      (fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j))
      (num 4 * p * pw two (K + r) + pw two t * (N * pred (pw two r))) := by
  have hab := le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b ha)
  exact le_trans (quartic_eval_dyadic_count hp hpm hNM K r a b b t hb hab hN)
    (add_le_add_right _ (mul_le_mul_right _ (quartic_count_le_budget hpm)))

/-- At this cutoff and precision, every longer table at `r` more bits lies within `(2m+1−2^(−r)) · 2^−t`. -/
theorem quartic_eval_dyadic_clock_count {p m M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (a b d t r : PTm k)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d * a))
    (hM : Γ ⊢[PRAAx] le (pw two (d * t)) M) :
    let N := pw two (d * t)
    let K := d * t + t
    Γ ⊢[PRAAx] le (pw two t * quarticDist (quarticTableValues rwG p m (pairT (K + r) (pairT a b)) M)
      (fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j) + pw two K)
      ((two * m + one) * pw two (K + r)) := by
  intro N K
  have raw := quartic_eval_dyadic_count hp hpm hM K r a b d t hb hab (le_refl N)
  have round : Γ ⊢[PRAAx] pw two t * (N * pred (pw two r)) + pw two K ≐ pw two (K + r) :=
    dyadic_rounding_eq (d * t) t r
  exact le_congr (.eqRefl _)
    ((add_assoc (two * m * pw two (K + r)) _ _).eqTrans ((congrAdd (.eqRefl _) round).eqTrans (by ipra_ring)))
    (add_le_add_right (pw two K) raw)

/-- At the indicated cutoff and precision, all longer and finer tables lie within `(4p+1) · 2^−t`. -/
theorem quartic_eval_dyadic_clock {p m M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (a b t r : PTm k)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hM : Γ ⊢[PRAAx] le (pw two (b * t)) M) :
    let N := pw two (b * t)
    let K := b * t + t
    Γ ⊢[PRAAx] le (pw two t * quarticDist (quarticTableValues rwG p m (pairT (K + r) (pairT a b)) M)
      (fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j))
      ((num 4 * p + one) * pw two (K + r)) := by
  intro N K
  have hab := le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b ha)
  have raw := quartic_eval_dyadic_clock_count hp hpm a b b t r hb hab hM
  exact le_trans (le_trans (le_add_right _ (pw two K)) raw)
    (mul_le_mul_right (pw two (K + r)) (add_le_add_right one (quartic_count_le_budget hpm)))

#print axioms quartic_eval_dyadic_count
#print axioms quartic_eval_dyadic_clock_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
