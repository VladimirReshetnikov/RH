import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductCrossTail
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # A product comparison with natural weights on a prefix

The rational products use all J rows. Only the first N rows
contribute to the natural products. Either part may be empty. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)

variable {M : PRAModel} {x : M.V}

private theorem cross_qf (a b R T r : PTm 2) : (cross a b R T r).QF := ⟨trivial,trivial⟩

theorem cross_prefix (F G R T : PTm 2) {N J y r : PTm 1}
    (cut : le N J ∈ theory M x)
    (first : ∀ i, lt i N ∈ theory M x →
      cross (inst2 F i y) (inst2 G i y) (inst2 R i y) (inst2 T i y) r ∈ theory M x)
    (rest : ∀ i, le N i ∈ theory M x → lt i J ∈ theory M x →
      cross (inst2 F i y) (inst2 G i y) one one r ∈ theory M x) :
    cross (product F J y) (product G J y)
      (ap2 (prodF R) N y) (ap2 (prodF T) N y) r ∈ theory M x := by
  have headRows := (bounded_iff M x (cross (inst2 F (var 0) (Syn.shift y))
    (inst2 G (var 0) (Syn.shift y)) (inst2 R (var 0) (Syn.shift y))
    (inst2 T (var 0) (Syn.shift y)) (Syn.shift r)) (cross_qf _ _ _ _ _) N).mpr (by
      simpa only [subst_cross,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using first)
  have tailRows := (bounded_iff M x (cross (inst2 F (Syn.shift N + var 0) (Syn.shift y))
    (inst2 G (Syn.shift N + var 0) (Syn.shift y)) one one (Syn.shift r))
    (cross_qf _ _ _ _ _) (monus J N)).mpr (by
      simp only [subst_cross,subst_inst2,PTm.subst_add,one,PTm.subst_succ,PTm.subst_zero,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      intro i hi
      refine rest (N+i) (by ipra_derive []; exact le_add_right _ _) ?_
      ipra_derive [cut,hi]
      exact le_congr (add_succ N i) (eq_add_of_le cut).eqSymm (add_le_add_left N hi))
  ipra_derive [cut,headRows,tailRows]
  ipra_rw [eq_add_of_le cut] using [subst_cross,subst_product]
  exact cross_tail _ _ _ _ _ _ _ _ (product_cross F G R T N y r headRows) tailRows

#print axioms cross_prefix

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
