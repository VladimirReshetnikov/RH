import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredGramFloor
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalCapProduct

/-! # Necessary absolute caps on the measured volume -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianRationalRowIndependence (transpose)
open RationalFullRankSolver (fullColumns)
open RationalGraphColumns (divisor)
open RationalMatrixAlgebra (matMul)
open RationalPositiveCover (top bottom)
open RationalPrimeValuation (nonzero absoluteCap cap_of_product_dvd)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X L r v U V : PTm n}

theorem measured_cap (rank : Γ ⊢[PRAAx] fullColumns X L r) (hv : Γ ⊢[PRAAx] nonzero v) :
    let q := determinant (matMul (transpose X L r) X r L r) r
    (Γ ⊢[PRAAx] absoluteCap (top q) (bottom q) v U V) →
      (Γ ⊢[PRAAx] absoluteCap one one (indexQuotient v (divisor X L r)) U V) :=
  cap_of_product_dvd (gram_nonzero rank) hv (index_value X L r prime_two hv).andE₁
    (measured_product_dvd rank hv)

#print axioms measured_cap

end LeanProofs.IPRA.Analysis.RationalLocalClearing
