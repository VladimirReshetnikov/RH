import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetMatch

/-! Send the scalar exponential through a direction row.
Source and target may have different polynomial widths. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (series residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_series {Δ : List (Fm PTm 1)}
    (Y G C m Q N d i p D I W A B r H J V X E k : PTm 1)
    (matchH : Δ ⊢[PRAAx] matchesOrders
      (orderPullback (directionWeights Y G C m Q N d i) W A B J) p D I V X E k r H (var 0)) :
    Δ ⊢[PRAAx] sourcePullback Y G C m Q N d i (seriesCoefficients p D I W A B r H) J ≐
      series p D I V X E k r H := by
  let T := orderPullback (directionWeights Y G C m Q N d i) W A B J
  have eq := matched_series (Γ := Δ) T p D I r V X E k H (var 0 : PTm 1)
    (by simp only [slot_inst]; exact matchH)
  simp only [slot_inst] at eq
  exact (source_series_expansion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans eq

variable {M : PRAModel} {x : M.V}

theorem orders_match (g : Generated M x) (T : PTm 2) (p D I W A N k r H : PTm 1)
    (h : ∀ i : PTm 1, lt i H ∈ theory M x → (residue p D I i ≐ r) ∈ theory M x →
      (inst2 T i (var 0) ≐ orderCoefficient W A N k i) ∈ theory M x) :
    matchesOrders T p D I W A N k r H (var 0) ∈ theory M x := by
  unfold matchesOrders
  rw [all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_residue,subst_inst2,subst_orderCoefficient,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact h

#print axioms source_series
#print axioms orders_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
