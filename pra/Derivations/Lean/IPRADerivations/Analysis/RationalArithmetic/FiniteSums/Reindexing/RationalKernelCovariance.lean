import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelAdjoint
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! A column identity at a model point follows from its instances at term indices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernel

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteFubini (column subst_column)

theorem covariant_in_model {M : PRAModel} {x : M.V} {L : PTm 2} {K : PTm 3} {Q : PTm 2}
    {N B y c : PTm 1} (h : ∀ j : PTm 1, lt j B ∈ theory M x →
      (column (first L K) j N y ≐ multiply c (inst2 Q j y)) ∈ theory M x) :
    covariant L K Q N B y c ∈ theory M x := by
  unfold covariant
  refine bounded M x _ ?_ B ?_
  · exact trivial
  simp only [Fm.subst_eq,subst_column,subst_multiply,subst_inst2,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact h

#print axioms covariant_in_model

end LeanProofs.IPRA.Analysis.RationalKernel
