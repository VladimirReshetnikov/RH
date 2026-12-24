import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # Signed evaluation of an integral row on an integral column -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open RationalMatrixAlgebra (matMul subst_matMul)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open RationalIntegralBlocks (integerRect integer_mul integer_at)
open RationalArithmetic (represents)
open RationalRepresentationOrder (represents_numerator_of_denominator_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R d Y : PTm n}

def dot (R d Y : PTm n) := cell (matMul R Y one d one) zero zero

def value (R d Y : PTm n) := numeratorOf (dot R d Y)

ipra_subst dot
ipra_subst value

theorem represents_dot (ir : Γ ⊢[PRAAx] integerRect R one d)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] represents (dot R d Y) (value R d Y) one :=
  represents_numerator_of_denominator_one (integer_at (integer_mul ir iy) (le_refl one) (le_refl one))

#print axioms represents_dot

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
