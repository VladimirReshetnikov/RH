import IPRADerivations.Analysis.Barnes.FunctionalEquations.Glaisher.GaussianBarnesGlaisherFinite
import IPRADerivations.Analysis.Stirling.GammaLogarithm.GaussianStirlingNames
import IPRADerivations.Analysis.Stirling.Telescoping.FiniteTelescopes.GaussianStirlingRationalTelescopers
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Exact rational coefficients of the leading Barnes asymptotic

The retained Stirling correction scales to `1/12`. The logarithmic
factor and the quadratic contribution simplify at their actual encoded
rational arguments before taking any asymptotic comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalIntegerLeadingCoefficients

open_ipra
open ComplexLogarithmRemainder (code scale oneCode)
open GaussianBarnesGlaisherQuartic (negativeWeight weightNumerator)
open GaussianBarnesGlaisherFinite (squareQuarter)
open GaussianRationalHorner (ofGaussian qadd qmul represents)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (qone)
open GaussianStirlingNames (offset)
open GaussianStirlingRationalTelescopers (upperValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "neg" => ComplexLogarithmRemainder.neg

def logarithmicNumerator (N : PTm n) : PTm n := code ⟨num 6*N*N,one⟩ (ZT.ofNat zero)
def logarithmicCoefficient (N : PTm n) : PTm n := ofGaussian (logarithmicNumerator N) (num 12)
def quadraticTerm (N : PTm n) : PTm n := ofGaussian (neg (scale (num 3*N*N) oneCode)) (num 4)
def constantCorrection : PTm n := ofGaussian oneCode (num 12)

theorem shifted_offset_represents (N : PTm n) : Γ ⊢[PRAAx]
    represents (qadd qone (offset N one)) (scale (two*N+one) oneCode) two := by
  ipra_gauss_rep

theorem logarithmic_coefficient (N : PTm n) : Γ ⊢[PRAAx]
    qadd (qmul (naturalPoint N) (qadd qone (offset N one))) (negativeWeight N) ≐ logarithmicCoefficient N := by
  ipra_gauss_eq using [logarithmicNumerator, weightNumerator]

theorem quadratic_coefficient (N : PTm n) : Γ ⊢[PRAAx]
    qsub (squareQuarter N) (qmul (naturalPoint N) (naturalPoint N)) ≐ quadraticTerm N := by
  ipra_gauss_eq

theorem first_stirling_correction (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (naturalPoint N) (upperValue N one) ≐ constantCorrection := by
  ipra_gauss_eq

theorem actual_Barnes_leading_asymptotic_coefficients_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (let N := var 0
     le one N ⟶
       (qadd (qmul (naturalPoint N) (qadd qone (offset N one))) (negativeWeight N) ≐ logarithmicCoefficient N) ⋏
       ((qsub (squareQuarter N) (qmul (naturalPoint N) (naturalPoint N)) ≐ quadraticTerm N) ⋏
         (qmul (naturalPoint N) (upperValue N one) ≐ constantCorrection))) :=
  closeUniv 1 (.impI (.andI (logarithmic_coefficient _) (.andI (quadratic_coefficient _)
    (first_stirling_correction _ Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalIntegerLeadingCoefficients
