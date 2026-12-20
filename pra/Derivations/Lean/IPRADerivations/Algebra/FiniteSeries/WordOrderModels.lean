import IPRADerivations.Algebra.FiniteSeries.ClearedWeightedProduct
import IPRADerivations.Foundations.GeneratedModels.BoundedConnectives

/-! # Reading a family of finite series at a point of a PRA model

Bounded search suffices for both the support and vanishing checks on each
row, even when terms at the chosen point name only part of the model. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_and_iff bounded_iff)

variable [Coefficients] {M : PRAModel} {x : M.V}

theorem word_orders_iff (f : PTm 2) (q F d U a m y : PTm 1) :
    wordOrders f q F d U a m y ∈ theory M x ↔
      ∀ i : PTm 1, lt i m ∈ theory M x →
        jetSupport wordMask (pairT d U) q F (wordLength d U) (inst2 f i y) ∈ theory M x ∧
        jetVanish q F (wordLength d U) (inst2 f i y) a ∈ theory M x := by
  unfold wordOrders
  dsimp only
  refine (bounded_and_iff M x _ _ ?_ ?_ m).trans ?_
  · exact .all _ (.qf ⟨⟨trivial,trivial⟩,trivial⟩)
  · exact .all _ (.qf ⟨trivial,trivial⟩)
  simp only [subst_jetSupport,subst_jetVanish,subst_wordLength,subst_pairT,subst_inst2,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]

theorem factor_matches_iff (h f g : PTm 2) (p k F R S X d L H z u y : PTm 1) :
    factorMatches h f g p k F R S X d L H z u y ∈ theory M x ↔
      ∀ i : PTm 1, lt i H ∈ theory M x →
        (inst2 h i z ≐ clearedProduct p k F R S X d L (inst2 g i y) (inst2 f i u) (quo d two))
          ∈ theory M x := by
  unfold factorMatches
  refine (bounded_iff M x _ ?_ H).trans ?_
  · trivial
  simp only [Fm.subst_eq,subst_clearedProduct,subst_inst2,quo,subst_ap2,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero,two,one,PTm.subst_succ,PTm.subst_zero]

#print axioms word_orders_iff
#print axioms factor_matches_iff

end LeanProofs.IPRA.Algebra.FiniteSeries
