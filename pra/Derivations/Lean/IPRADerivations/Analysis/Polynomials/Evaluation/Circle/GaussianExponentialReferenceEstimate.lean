import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianNormalizedExponentialAverage

/-! # Approximate reference value for the fixed weights

The computed rotation average tracks any approximation to the
central reference. The additional error per point is at most 1/Q.
The size and the precision of the grid are chosen before t. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianExponentialPolynomialSum (family)
open GaussianFiniteSumSquaredNorm (timesCount count_distance)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalRelativeNormAlgebra (kernelSum normalizedWeights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x Q y A : PTm n}

def target (u : PTm 2) (M x Q : PTm n) := succ (num 3*ap2 (sumF (roundedBound u)) M x*Q)

ipra_subst target

theorem track_reference (a b C D count u : PTm 2) (m r N t : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q)
    (near : Γ ⊢[PRAAx] distanceBounded y (reference a N x) A Q) :
    let M := inst2 count zero x
    let w := normalizedWeights count (point b) u
    let q := target w M x Q
    let f := family a b C D
    let L := gridSize f m r N M x q
    let s := input f m r N M x q t
    (Γ ⊢[PRAAx] le one (normNumerator (sum (qmul (point b) u) M x))) →
    (Γ ⊢[PRAAx] distanceBounded (timesCount L y)
      (kernelSum (sample f) (stable w) tag L M s) (L*succ A) Q) := by
  intro M w q f L s h
  have step := normalized_recovery a b C D count u m r N x t hq h
  have err := distance_triangle_same _ _ _ (L*A) L Q hq (count_distance L hq near) step
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) err

#print axioms track_reference

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
