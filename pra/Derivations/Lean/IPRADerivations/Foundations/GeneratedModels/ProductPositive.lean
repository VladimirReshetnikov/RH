import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Positivity of a bounded product from its named factors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open TermHull (bounded_iff)
open ModelCompleteness (PRAModel)

theorem product_positive {M : PRAModel} {x : M.V} (T : PTm 2) (L v : PTm 1)
    (h : ∀ i, lt i L ∈ theory M x → le one (inst2 T i v) ∈ theory M x) :
    le one (ap2 (prodF T) L v) ∈ theory M x := by
  have all := (bounded_iff M x (le one (inst2 T (var 0) (Syn.shift v))) trivial L).mpr
    (by simpa only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      one,PTm.subst_zero,PTm.subst_succ] using h)
  exact ipra_fact [all] => prod_one_le_bounded T v L all

#print axioms product_positive

end LeanProofs.IPRA.Foundations.GeneratedModels
