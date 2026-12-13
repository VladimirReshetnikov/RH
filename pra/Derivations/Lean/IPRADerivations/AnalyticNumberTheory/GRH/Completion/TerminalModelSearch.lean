import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextSearch

/-! Bounded search in the truth set of a pointed arithmetic model. The body can be any quantifier-free formula, including an induction step with parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open TerminalContext (all_of_instances close Uses)

variable {Γ : List (Fm PTm 1)}

private theorem represent {k : ℕ} (φ : Fm PTm k) (q : φ.QF) :
    ∃ A : BFm k, ∀ (M : PRAModel) (e : Fin k → M.V), M.tm.Holds (formula A) e ↔ M.tm.Holds φ e := by
  induction φ with
  | eq s t => exact ⟨.eq s t,fun _ _ => Iff.rfl⟩
  | bot => exact ⟨.not (.eq zero zero), fun _ _ => ⟨fun h => h rfl,False.elim⟩⟩
  | and a b ha hb =>
    obtain ⟨A,hA⟩ := ha q.1
    obtain ⟨B,hB⟩ := hb q.2
    exact ⟨.and A B,fun M e => and_congr (hA M e) (hB M e)⟩
  | or a b ha hb =>
    obtain ⟨A,hA⟩ := ha q.1
    obtain ⟨B,hB⟩ := hb q.2
    exact ⟨.or A B,fun M e => or_congr (hA M e) (hB M e)⟩
  | imp a b ha hb =>
    obtain ⟨A,hA⟩ := ha q.1
    obtain ⟨B,hB⟩ := hb q.2
    exact ⟨.imp A B,fun M e => imp_congr (hA M e) (hB M e)⟩
  | all | ex => exact False.elim q

variable (M : PRAModel) (x : M.V)

theorem bounded (φ : Fm PTm 2) (q : φ.QF) (N : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → φ.subst (Syn.inst i) ∈ theory M x) :
    Fm.all (lt (var 0) (Syn.shift N) ⟶ φ) ∈ theory M x := by
  obtain ⟨A,eq⟩ := represent φ q
  have all : formula (.all N A) ∈ theory M x := by
    refine all_of_instances A N (maximal M x) ?_
    intro i hi
    exact (M.tm.holds_subst (formula A) (Syn.inst i) ![x]).mpr
      ((eq M _).mpr ((M.tm.holds_subst φ (Syn.inst i) ![x]).mp (h i hi)))
  intro y hy
  exact (eq M _).mp (all y hy)

#print axioms bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull
