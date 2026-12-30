import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialOrbit
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianSharedOrbit
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianCountedMeanDistance

/-! # A computable circular mean for sums of exponential polynomials

The input consists of a finite list of pairs of polynomials, with
each exponent zero at the center. Given Q, fix the grid and the
starting exponential order together. Every later finite expansion
on this same grid has mean within 1/Q of the conjugate of the
central amplitude sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianBalancedRadiusSyntax (unit unit_positive)
open GaussianExponentialPolynomialSum (cost shape centered central order table)
open GaussianFiniteSumSquaredNorm (divideCount mean_distance)
open GaussianRationalConjugation (point point_canonical)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {m r N x Q : PTm n}

def circlePrecision (C d k D : PTm n) :=
  binaryLength (num 4*unit k*unit k + orbitLoss C d k*D)

def sampleMean (f : PTm 2) (K N x k l : PTm n) :=
  let M := unit (succ k)
  divideCount M (sum (reading f) M (readData K N x k l))

ipra_subst circlePrecision
ipra_subst sampleMean

theorem mean_of_observations {F : PTm 2} {C d w y : PTm n}
    (hq : Γ ⊢[PRAAx] le one Q) :
    let D := num 3*Q
    let k := binaryLength d
    let M := unit (succ k)
    let l := circlePrecision C d k D
    (Γ ⊢[PRAAx] circleApprox F C d k l y (point w) one D) →
    (Γ ⊢[PRAAx] distanceBounded (point w) (divideCount M (sum F M y)) one Q) := by
  intro D k M l h
  have hd : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ (Common.one_le_succ _) hq
  have cap := (binary_length_correct (Γ := Γ)
    (num 4*unit k*unit k + orbitLoss C d k*D)).andE₁
  have hf : Γ ⊢[PRAAx] le (num 4*unit k*unit k) (unit l) := le_trans (le_add_right _ _) cap
  have loss : Γ ⊢[PRAAx] le (orbitLoss C d k*D) (M*one*unit l) :=
    le_trans (le_trans (le_add_left _ _) cap)
      (le_congr (one_mul _) (by unfold M; ipra_ring) (mul_le_mul_right (unit l) (unit_positive (succ k))))
  have err := approximation_total hd (samples_exceed_degree d) hf loss h
  have avg := mean_distance (unit_positive (succ k)) hd (point_canonical w) err
  exact distance_radius_mono _ _ _ _ _ _ hd hq (le_of_eq_add (d := zero) (by unfold D; ipra_ring)) avg

theorem exponential_mean (t : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] shape f m r N x) (h₀ : Γ ⊢[PRAAx] centered f N x) :
    let D := num 3*Q
    let K := order N (cost (fstT f) N x) (cost (sndT f) N x) D
    let d := m+K*r
    let k := binaryLength d
    let l := circlePrecision (table f m r K N x) d k D
    Γ ⊢[PRAAx] distanceBounded (point (central f N x)) (sampleMean f (K+t) N x k l) one Q := by
  intro D K d k l
  have hd : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ (Common.one_le_succ _) hq
  have obs := exact_observations f (K+t) N x k l D hd
  have fit := exponential_observations hd (le_refl _) (le_refl _) h h₀
    (MetricTactics.distance_refl (z := point (central f N x)) hd) obs
  exact mean_of_observations (F := reading f) (C := table f m r K N x) (d := d)
    (y := readData (K+t) N x k l) (w := central f N x) hq fit

#print axioms mean_of_observations
#print axioms exponential_mean

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
