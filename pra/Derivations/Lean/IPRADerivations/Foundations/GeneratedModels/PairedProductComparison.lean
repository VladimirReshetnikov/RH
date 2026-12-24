import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction
import IPRADerivations.Foundations.GeneratedModels.WeightedSelection

/-! # Comparing products formed with two independent parameters

Multiply the row comparisons before cancelling a positive product.
The four lists may include zero factors in the first comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_induction)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {N y z C : PTm 1} {F G H K : PTm 2}

theorem mixed_product_le (h : ∀ i, lt i N ∈ theory M x →
    le (inst2 F i y * inst2 G i z) (inst2 H i y * inst2 K i z) ∈ theory M x) :
    le (ap2 (prodF F) N y * ap2 (prodF G) N z)
      (ap2 (prodF H) N y * ap2 (prodF K) N z) ∈ theory M x := by
  let bound {n : ℕ} (i a b : PTm n) := le (ap2 (prodF F) i a * ap2 (prodF G) i b)
    (ap2 (prodF H) i a * ap2 (prodF K) i b)
  refine bounded_induction (M := M) (x := x) (P := fun i => bound i y z ∈ theory M x)
    (φ := bound (var 0) (Syn.shift y) (Syn.shift z)) N (.qf trivial) ?_ ?_ ?_
  · intro i
    simp only [bound,subst_le,PTm.subst_mul,subst_ap2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · unfold bound
    ipra_derive []
    ipra_rw* [prod_zero]
    exact le_refl _
  · intro i hi ih
    unfold bound at ih ⊢
    ipra_derive [ih,row := h i hi]
    ipra_rw* [prod_succ']
    exact le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul ih row)

theorem product_ratio_le (h : ∀ i, lt i N ∈ theory M x →
    le (inst2 F i y * inst2 G i z) (inst2 H i y * inst2 K i z) ∈ theory M x)
    (pos : le one (ap2 (prodF G) N z) ∈ theory M x)
    (cap : le (ap2 (prodF K) N z) (C * ap2 (prodF G) N z) ∈ theory M x) :
    le (ap2 (prodF F) N y) (C * ap2 (prodF H) N y) ∈ theory M x := by
  ipra_derive [rows := mixed_product_le h,pos,cap]
  apply Common.mul_cancel_le pos
  exact le_congr (mul_comm _ _) (by ipra_ring) (le_trans rows (mul_le_mul_left _ cap))

#print axioms mixed_product_le
#print axioms product_ratio_le

end LeanProofs.IPRA.Foundations.WeightedSelection
