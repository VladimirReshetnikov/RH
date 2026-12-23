import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerReading
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalLagrangeCardinals
import IPRADerivations.Foundations.RuntimePermutationWords

/-! # Integral Gaussian entries for determinant signs and Kronecker deltas -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegralCoefficients

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qone)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (parity_cases)
open SourceCoefficientReductionIntegerReading
  (integral integral_zero integral_one integral_negative integral_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_neg_one : Γ ⊢[PRAAx] integral (qnegative (qone : PTm n)) :=
  integral_negative _ integral_one

theorem integral_sign (m w : PTm n) : Γ ⊢[PRAAx] integral (signPoint m w) :=
  .orE (parity_cases m w) (integral_congr (sign_even m w Prf.hyp0).eqSymm integral_one)
    (integral_congr (sign_odd m w Prf.hyp0).eqSymm integral_neg_one)

theorem integral_delta (r j : PTm n) : Γ ⊢[PRAAx] integral (delta r j) :=
  .orE (eq_or_ne r j) (integral_congr (delta_equal r j Prf.hyp0).eqSymm integral_one)
    (integral_congr (delta_unequal r j Prf.hyp0).eqSymm integral_zero)

#print axioms integral_neg_one
#print axioms integral_sign
#print axioms integral_delta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegralCoefficients
