import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseIncrement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation

/-! Flipping the sign of the original rational Fourier argument agrees
exactly with conjugation at its actual finite observation clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPhaseConjugation

open_ipra
open GaussianExponentialImaginaryAxis (conjugate_exponential)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierPhasePoint (point point_imaginary point_negate)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianRadiusExponentialName (index inputPrecision sample_at)
open GaussianRationalConjugation (point_congr)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem phase_at (negative : Bool) (p R A B : PTm n) : Γ ⊢[PRAAx]
    phase negative p R A B ≐ scalarSum (point negative A B) (index R p) :=
  (sample_at constantF R p (point negative A B)).eqTrans
    (sum_index_congr scalarBody (.eqRefl _) (constant_at (inputPrecision R p) (point negative A B)))

theorem phase_conjugate (p R A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx]
    phase true p R A B ≐ GaussianRationalConjugation.point (phase false p R A B) :=
  (phase_at true p R A B).eqTrans
    ((sum_index_congr scalarBody (.eqRefl _) (point_negate A B hB).eqSymm).eqTrans
      ((conjugate_exponential (point false A B) (index R p) (point_imaginary false A B hB)).eqTrans
        (point_congr (phase_at false p R A B)).eqSymm))

#print axioms phase_conjugate

end LeanProofs.IPRA.Analysis.GaussianFourierPhaseConjugation
