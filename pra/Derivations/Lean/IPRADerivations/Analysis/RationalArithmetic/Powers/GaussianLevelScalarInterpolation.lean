import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianImaginaryBranch
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianLevelScalar

/-! # Approximating a normalized Gaussian scalar and its conjugate

The scalar has squared norm 1/Y for Y ≥ 1. Evaluating its real
and imaginary coordinates at an approximate square root of −1
preserves the precision of the quadratic residual. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.GaussianLevelScalar

open_ipra
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianImaginaryBranch (interpolate choice flag interpolate_unit)
open GaussianRationalHorner (ofGaussian_canonical qmul)
open GaussianRationalMetric (qnormSq bounded distanceBounded qnegative)
open GaussianRationalReciprocal (qone)
open RationalArgmin (rationalLE_congr)
open RationalNonnegativePowers (fraction_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d v Y z J A B : PTm n}

theorem bounded_of_reciprocal (hy : Γ ⊢[PRAAx] le one Y)
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one Y) :
    Γ ⊢[PRAAx] bounded z one one :=
  rationalLE_congr hz.eqSymm (fraction_congr (one_mul one) (one_mul one)).eqSymm
    (fraction_order one Y one one hy (le_refl one) (mul_le_mul_left one hy))

theorem interpolate_scalar (hp : Γ ⊢[PRAAx] normSq p ≐ N) (hn : Γ ⊢[PRAAx] le one N)
    (hy : Γ ⊢[PRAAx] le one Y) (split : Γ ⊢[PRAAx] pw N d ≐ Y * pw N (two*v))
    (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul J J) (qnegative qone) A B) :
    let z := scalar p N d v
    Γ ⊢[PRAAx] distanceBounded (interpolate z J) (choice (flag J) z) A B :=
  interpolate_unit (ofGaussian_canonical _ _ (pw_one_le hn d))
    (bounded_of_reciprocal hy (scalar_norm hp hn hy split)) hB h

#print axioms bounded_of_reciprocal
#print axioms interpolate_scalar

end LeanProofs.IPRA.Analysis.GaussianLevelScalar
