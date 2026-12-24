import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Fixed points of multiplication on rational codes

A nonzero fixed point forces the multiplier to represent one. Exact
equality with a product already normalizes the fixed point, so the zero
case needs no separate hypothesis on its code. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalFixedPoint

open_ipra
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArithmetic (multiply recode)
open RationalDivision (reciprocal multiply_reciprocal_right multiply_one_right multiply_recode_left
  multiply_eq_zero_right rationalEq_of_eq rationalEq_recode rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalNonzero (nonzero_or_rationalEq_zero)
open RationalOrderLaws (natCode_inj)
open RationalPrimeValuation (nonzero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C K X : PTm n}

theorem one_of_nonzero_fixed (h : Γ ⊢[PRAAx] X ≐ multiply K X)
    (hn : Γ ⊢[PRAAx] nonzero X) : Γ ⊢[PRAAx] recode K ≐ scalarOne := by
  have inv := multiply_reciprocal_right X hn
  exact ipra_chain [
    ← multiply_one_right K,
    multiply_congr (.eqRefl K) inv.eqSymm,
    ← multiply_associative K X (reciprocal X),
    multiply_congr h.eqSymm (.eqRefl _),
    inv]

theorem zero_of_nat_fixed (hc : Γ ⊢[PRAAx] le two C)
    (h : Γ ⊢[PRAAx] X ≐ multiply (recode (natCode C)) X) : Γ ⊢[PRAAx] X ≐ scalarZero := by
  ipra_rcases nonzero_or_rationalEq_zero X as hn | hz with [hc,h]
  · have eq := one_of_nonzero_fixed (h.eqTrans (multiply_recode_left _ _)) hn
    have u := natCode_inj (r := C) (m := one)
      (rationalEq_trans (rationalEq_symm (rationalEq_recode (natCode C))) (rationalEq_of_eq eq))
    exact lt_irrefl one _ (le_congr (.eqRefl _) u hc)
  · exact h.eqTrans (multiply_eq_zero_right hz)

#print axioms one_of_nonzero_fixed
#print axioms zero_of_nat_fixed

end LeanProofs.IPRA.Analysis.RationalFixedPoint
