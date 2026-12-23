import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarLift
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductLaws

/-! # Finite products of scalar lift factors

The scalar lift normalizes each input. Multiplication already returns a
normalized rational, so the two finite products have the same code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift

open_ipra
open RationalFiniteProduct (product)
open RationalProductLaws (ratProd_congr_bounded_code)

theorem scalar_product {n : ℕ} {Γ : List (Fm PTm n)} (M : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] product (scalar M).factor N x ≐ product M N x := by
  refine ratProd_congr_bounded_code (scalar M).factor M N x x ?_
  ipra_enter [_hi]
  exact scalar_at M _ _

#print axioms scalar_product

end LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift
