import IPRADerivations.Algebra.DividedPowers.OddMap
import IPRADerivations.Algebra.DividedPowers.ThetaRationalMap
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Evaluating the two polynomial certificates for an odd map

The motion and theta tests use the same coordinate. The theta
exponent is 2d + 1 and its shift is twice the linear coefficient of P. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddMap

open Polynomial TableRing

variable {R : Type*} [CommRing R] {a z : R} {V P D : R[X]} {d : ℕ}

theorem eval_motion (h : OddMap a z V P D d) (x : R) :
    polynomialIdentities a x z (V.eval x) ((P ^ 2).eval x) ((P * D).eval x)
      ((Polynomial.derivative V).eval x) ((Polynomial.derivative (P ^ 2)).eval x)
      ((Polynomial.derivative (P * D)).eval x) := by
  constructor
  · simpa only [eval_sub, eval_mul, eval_pow, eval_C] using congrArg (eval x) h.motion.1
  · simpa only [H, K, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] using
      congrArg (eval x) h.motion.2

theorem eval_theta (h : OddMap a z V P D d) (x : R) :
    thetaMapIdentity a x z (2 * (d : R) + 1) 0 (2 * P.coeff 1)
      (V.eval x) ((P ^ 2).eval x) (P.eval x)
      ((Polynomial.derivative P).eval x) ((Polynomial.derivative (Polynomial.derivative P)).eval x) := by
  refine ⟨eval_pow _, ?_⟩
  simpa [H, K] using congrArg (eval x) h.theta

#print axioms eval_motion
#print axioms eval_theta

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddMap
