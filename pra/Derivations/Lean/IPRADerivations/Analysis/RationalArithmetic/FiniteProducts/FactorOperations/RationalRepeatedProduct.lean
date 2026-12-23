import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductLaws

/-! # Products with a fixed rational factor

Only the factors below the cutoff need to equal the given code.
The resulting power agrees as a code even for an unreduced base. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open RationalDivision (rationalEq_of_eq)
open RationalProductLaws (constBody ratProd_congr_bounded_code ratProd_const_code)
open RationalScalarPowerGaussianEmbedding (power)

theorem constant_product {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm 2) (m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 a (var 0) (Syn.shift x) ≐ Syn.shift y)) :
    Γ ⊢[PRAAx] product a m x ≐ power y m := by
  refine (ratProd_congr_bounded_code a (constBody (var 0)) m x y ?_).eqTrans
    (ratProd_const_code (var 0) m y)
  ipra_enter [hi]
  exact rationalEq_of_eq (h.allOpen.wk.impE hi)

theorem repeated_product {Γ : List (Fm PTm 1)} (y m : PTm 1) :
    Γ ⊢[PRAAx] product (Syn.shift y) m (var 0) ≐ power y m := by
  refine constant_product _ _ _ _ ?_
  ipra_enter [_hi]
  rw [inst2_vars]
  exact .eqRefl _

#print axioms constant_product
#print axioms repeated_product

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
