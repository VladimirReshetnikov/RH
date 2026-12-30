import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialGridRecovery
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianNormalizedWeights

/-! # Effective normalization of the rotation average

Divide the weights by their pairing with the row scalars. Compute
an integer majorant for each resulting weight by rounding up its
rational bound. Only nonvanishing of the pairing and positivity of
the requested precision are required. -/

set_option autoImplicit false
set_option maxHeartbeats 2620000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv ceilDiv_mul)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianExponentialPolynomialSum (family)
open GaussianFiniteSumSquaredNorm (timesCount)
open GaussianRationalConjugation (point)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalL1 (baseBound initial_bounded)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalRelativeNormAlgebra (kernelSum normalizedWeights normalize_sum)
open RationalArgmin (denominator_positive)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q : PTm n}

def roundedBound (z : PTm n) :=
  ceilDiv (positivePart (numeratorOf (baseBound z))) (denominatorOf (baseBound z))

ipra_subst roundedBound

theorem bound_rounded (z : PTm n) : Γ ⊢[PRAAx] bounded z (roundedBound z) one :=
  bounded_radius_mono _ _ _ _ _ (denominator_positive _) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _)
      (ceilDiv_mul _ _ (denominator_positive _))) (initial_bounded z)

theorem weight_bounds (u : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] weightBounds u (roundedBound u) M x one := by
  unfold weightBounds
  ipra_enter [_hi] using [subst_inst2]
  simp only [inst2,subst_roundedBound]
  exact bound_rounded _

theorem normalized_recovery (a b C D count u : PTm 2) (m r N x t : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) :
    let M := inst2 count zero x
    let w := normalizedWeights count (point b) u
    let q := succ (num 3*ap2 (sumF (roundedBound w)) M x*Q)
    let f := family a b C D
    let L := gridSize f m r N M x q
    let s := input f m r N M x q t
    (Γ ⊢[PRAAx] le one (normNumerator (sum (qmul (point b) u) M x))) →
    (Γ ⊢[PRAAx] distanceBounded (timesCount L (reference a N x))
      (kernelSum (sample f) (stable w) tag L M s) L Q) := by
  intro M w q f L s h
  exact fixed_recovery a C D m r N t (le_refl one) hq (weight_bounds w M x)
    (normalize_sum count (point b) u x h)

#print axioms bound_rounded
#print axioms weight_bounds
#print axioms normalized_recovery

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
