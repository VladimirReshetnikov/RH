import IPRADerivations.Analysis.Stirling.Duplication.GaussianStirlingLogDuplication
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Exact rational coefficients of the Barnes duplication normalizer

At `z=A/(2B)`, the exponent of the normalizer is
`(-2z²+3z) log(1/2) - 2z log Gamma(1/2)`. At the half step
the first coefficient drops by the exact multiplier `2z-1` in the
original Gauss Gamma duplication factor, and the second drops by one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDuplicationNormalizerCoefficients

open_ipra
open ComplexLogarithmRemainder (scale oneCode)
open GaussianRootAlgebra (sub)
open GaussianRationalHorner (ofGaussian qadd)
open GaussianRationalSyntheticDivision (qone)
open GaussianGaussMultiplicationPowerRate (multiplier)
open GaussianStirlingGammaLogarithm (arg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticNumerator (A B : PTm n) : PTm n := sub (scale (num 3*A*B) oneCode) (scale (A*A) oneCode)
def quadraticDenominator (B : PTm n) : PTm n := (two*B)*B
def quadraticWeight (A B : PTm n) : PTm n := ofGaussian (quadraticNumerator A B) (quadraticDenominator B)
def linearNumerator (A : PTm n) : PTm n := ComplexLogarithmRemainder.neg (scale A oneCode)
def linearWeight (A B : PTm n) : PTm n := ofGaussian (linearNumerator A) B

theorem quadratic_weight_step (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qadd (quadraticWeight (A+B) B) (multiplier (arg A) (two*B) two) ≐ quadraticWeight A B := by
  ipra_gauss_eq using [quadraticDenominator]

theorem linear_weight_step (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qadd (linearWeight (A+B) B) qone ≐ linearWeight A B := by
  ipra_gauss_eq

theorem actual_Barnes_duplication_normalizer_coefficients_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (let A := var 0; let B := var 1
       le one B ⟶
        ((qadd (quadraticWeight (A+B) B) (multiplier (arg A) (two*B) two) ≐ quadraticWeight A B) ⋏
         (qadd (linearWeight (A+B) B) qone ≐ linearWeight A B))) :=
  closeUniv 2 (.impI (.andI (quadratic_weight_step _ _ Prf.hyp0) (linear_weight_step _ _ Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDuplicationNormalizerCoefficients
