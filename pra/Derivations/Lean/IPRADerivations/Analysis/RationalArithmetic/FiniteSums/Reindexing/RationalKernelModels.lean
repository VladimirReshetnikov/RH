import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Equality of finite rational sums and weighted rows at a point.
A failed termwise equality would have a witness named by a term. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalKernel

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open RationalAlgebra (multiply_congr)
open RationalFiniteSum (sum)
open RationalFiniteFubini (row rowFirst row_sum_at)

variable {M : PRAModel} {x : M.V}

theorem sum_in_model (A B : PTm 2) (N u v : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      (inst2 A i u ≐ inst2 B i v) ∈ theory M x) :
    (sum A N u ≐ sum B N v) ∈ theory M x := by
  have terms : Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift u) ≐ inst2 B (var 0) (Syn.shift v)) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ N).mpr ?_
    · exact trivial
    simp only [Fm.subst_eq,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact h
  exact of_derivation (ipra_uses [terms]) (sum_eq _ _ _ _ _ Prf.hyp0)

theorem match_rows (W A F : PTm 2) (B C : PTm 3) (L N J y : PTm 1)
    (h : ∀ t : PTm 1, lt t L ∈ theory M x →
      (row (second A B) t N y ≐
        row (second F C) t J y) ∈ theory M x) :
    (rowFirst (tensor W A B) L N y ≐
      rowFirst (tensor W F C) L J y) ∈ theory M x := by
  refine sum_in_model _ _ _ _ _ ?_
  intro t ht
  exact of_derivation (ipra_uses [h t ht]) <|
    (row_sum_at _ _ _ _).eqTrans ((row_value _ _ _ _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) Prf.hyp0).eqTrans
        ((row_sum_at _ _ _ _).eqTrans (row_value _ _ _ _ _ _)).eqSymm))

#print axioms sum_in_model
#print axioms match_rows

end LeanProofs.IPRA.Analysis.RationalKernel
