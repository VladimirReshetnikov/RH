import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphDivisor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderedDetSquare

/-! # The Gram determinant of the integral graph columns

Changing the columns by the top block of the saturated graph costs
the square of the single positive divisor. Only integrality of the
new Gram matrix requires an integral metric. -/

set_option autoImplicit false
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_multiply_congr rationalEq_refl)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalMetricPairing (integer_square_exact)
open RationalLiftChainExchange (determinant_metricGram_right_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} (J W L r : PTm n)

def cleared := matMul W (S W L r) L r r

theorem cleared_integral (int : Γ ⊢[PRAAx] integerMatrix J L) :
    Γ ⊢[PRAAx] integerMatrix (metricGram J (cleared W L r) L r) r :=
  RationalLatticeBox.gram_integral int (clears W L r)

theorem cleared_volume :
    let d := divisor W L r
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram J (cleared W L r) L r) r)
      (multiply (natCode (d*d)) (determinant (metricGram J W L r) r)) := by
  have den := determinant_denominator_one _ _ (spec (Γ := Γ) W L r).andE₁
  exact rationalEq_trans (determinant_metricGram_right_factor J W (S W L r) L r)
    (rationalEq_multiply_congr (rationalEq_of_eq (integer_square_exact den)) (rationalEq_refl _))

#print axioms cleared_integral
#print axioms cleared_volume

end LeanProofs.IPRA.Analysis.RationalGraphColumns
