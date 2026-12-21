import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductBlocks
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductLaws
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalEqualPowers
import IPRADerivations.Core.OffsetOrder

/-! # Padding a rational product with factors equal to one

The factors need only represent one. Their product has the actual code
for one, even if some factors have unreduced denominators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProductLaws

open_ipra
open LeanProofs.IPRA (inst1)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDividedPowers (scalar_one_power)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteProduct (ratProd ratProd_congr)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalProductBlocks (split_product_code product_mul_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ratProd_ones (m x : PTm n) : Γ ⊢[PRAAx] ratProd scalarOne m x ≐ scalarOne := by
  have e := ratProd_const_code (Γ := Γ) scalarOne m x
  simp only [constBody, inst1, subst_scalarOne] at e
  exact e.eqTrans (scalar_one_power m)

theorem ratProd_one_of_terms (f : PTm 2) (m x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rationalEq (inst2 f (var 0) (Syn.shift x)) scalarOne)) :
    Γ ⊢[PRAAx] ratProd f m x ≐ scalarOne := by
  refine (ratProd_congr_bounded_code f scalarOne m x x ?_).eqTrans (ratProd_ones m x)
  simpa only [inst2, subst_scalarOne] using h

/-- Discard the suffix from `k` up to `m`. No test is imposed outside that interval. -/
theorem ratProd_cut_at_code (f : PTm 2) (x : PTm n) {k m : PTm n} (hk : Γ ⊢[PRAAx] le k m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ le (Syn.shift k) (var 0) ⟶
      rationalEq (inst2 f (var 0) (Syn.shift x)) scalarOne)) :
    Γ ⊢[PRAAx] ratProd f m x ≐ ratProd f k x := by
  refine ipra_chain [ratProd_congr (eq_add_of_le hk) (.eqRefl x), split_product_code f k (monus m k) x,
    multiply_congr (.eqRefl _) (ratProd_one_of_terms (offB f) (monus m k) (pairT k x) ?_),
    product_mul_one f k x]
  ipra_enter [hi] with [hk, h] using [subst_pairT, subst_inst2, subst_rationalEq, subst_scalarOne,
    Syn.subst_shift, Syn.shift_subst]
  have bound := lt_congr (.eqRefl _) (eq_add_of_le hk).eqSymm (Order.add_lt_add_left _ hi)
  refine rationalEq_trans (rationalEq_of_eq (inst2_offB_pair f _ _ _)) ?_
  ipra_elim h at (Syn.shift k + var 0) with [bound, le_add_right (Syn.shift k) (var 0)]
    using [subst_rationalEq, subst_inst2, subst_scalarOne, Syn.subst_subst, Syn.shift]

theorem ratProd_cut_at (f : PTm 2) (x : PTm n) {k m : PTm n} (hk : Γ ⊢[PRAAx] le k m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ le (Syn.shift k) (var 0) ⟶
      rationalEq (inst2 f (var 0) (Syn.shift x)) scalarOne)) :
    Γ ⊢[PRAAx] rationalEq (ratProd f m x) (ratProd f k x) :=
  rationalEq_of_eq (ratProd_cut_at_code f x hk h)

#print axioms ratProd_cut_at_code
#print axioms ratProd_ones
#print axioms ratProd_one_of_terms
#print axioms ratProd_cut_at

end LeanProofs.IPRA.Analysis.RationalProductLaws
