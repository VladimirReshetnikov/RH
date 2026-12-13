import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalHenkinCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalHenkinPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalHenkinChain

/-! If every counterexample in every countable PRA model has a standard value of t, one fixed standard threshold suffices in iPRA. Only the final guard and conclusion have to survive negative translation. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx Retained)

variable (G P : Fm PTm 1) (t : PTm 1)

theorem counterexample (bad : ∀ k : ℕ, ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
    M.tm.Holds (le (num k) t) ![x] ∧ ¬ M.tm.Holds P ![x]) :
    ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
      M.Nonstandard (M.tm.eval t ![x]) ∧ ¬ M.tm.Holds P ![x] := by
  obtain ⟨S,inc,mx,wit⟩ := extend (tail G P t) (consistent G P t bad) (bound G P t)
  obtain ⟨M,x,truth⟩ := pointed S mx wit
  have here : ∀ a, named a ∈ tail G P t → M.tm.Holds a ![x] := fun a h =>
    (truth a).mpr (inc h)
  refine ⟨M,x,here _ (.inl rfl),?_,here (P ⟶ Fm.bot) (.inr (.inl rfl))⟩
  intro k
  exact (above M x t k).mp (here _ (.inr (.inr ⟨k+1,rfl⟩)))

theorem threshold (hg : Retained G) (hp : Retained P)
    (h : ∀ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] →
      M.Nonstandard (M.tm.eval t ![x]) → M.tm.Holds P ![x]) :
    ∃ k : ℕ, [G,le (num k) t] ⊢[PRAAx] P := by
  by_contra none
  have bad : ∀ k : ℕ, ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
      M.tm.Holds (le (num k) t) ![x] ∧ ¬ M.tm.Holds P ![x] := by
    intro k
    by_contra no
    refine none ⟨k,pra_of_models_open ?_ hp ?_⟩
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact hg
      · exact .qf (le_QF _ _)
    · intro M e he
      have eg := he G List.mem_cons_self
      have et := he (le (num k) t) (by simp)
      have ee : e = ![e 0] := by funext i; fin_cases i; rfl
      by_contra failure
      rw [ee] at eg et failure
      exact no ⟨M,e 0,eg,et,failure⟩
  obtain ⟨M,x,eg,high,fail⟩ := counterexample G P t bad
  exact fail (h M x eg high)

#print axioms counterexample
#print axioms threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin
