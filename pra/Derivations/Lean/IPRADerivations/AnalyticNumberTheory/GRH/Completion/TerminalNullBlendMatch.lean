import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendSlices

/-! In a generated model, equality for each sample implies equality of the weighted sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalFubini (row_entry column_entry rowBody columnBody)
open TerminalJetChain (first second first_at second_at sum_eq)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at fubini)
open TerminalJetChain (tensor row_value column_value)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem sum_in_model (g : Generated M x) (A B : PTm 2) (N u v : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      (inst2 A i u ≐ inst2 B i v) ∈ theory M x) :
    (sum A N u ≐ sum B N v) ∈ theory M x := by
  have terms : Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift u) ≐ inst2 B (var 0) (Syn.shift v)) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact h
  have ctx := prepend terms (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (sum_eq _ _ _ _ _ (item ctx 0))

theorem match_rows (g : Generated M x) (W A F : PTm 2) (B C : PTm 3) (L N J y : PTm 1)
    (h : ∀ t : PTm 1, lt t L ∈ theory M x →
      (RationalFiniteFubini.row (second A B) t N y ≐
        RationalFiniteFubini.row (second F C) t J y) ∈ theory M x) :
    (rowFirst (TerminalJetChain.tensor W A B) L N y ≐
      rowFirst (TerminalJetChain.tensor W F C) L J y) ∈ theory M x := by
  refine sum_in_model g _ _ _ _ _ ?_
  intro t ht
  have ctx := prepend (h t ht) (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  exact (row_sum_at _ _ _ _).eqTrans ((TerminalJetChain.row_value _ _ _ _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (item ctx 0)).eqTrans
      ((row_sum_at _ _ _ _).eqTrans (TerminalJetChain.row_value _ _ _ _ _ _)).eqSymm))

#print axioms sum_in_model
#print axioms match_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
