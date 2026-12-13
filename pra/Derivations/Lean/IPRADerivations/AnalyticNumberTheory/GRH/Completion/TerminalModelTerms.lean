import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelSearch

/-! Restrict a countable model to values of unary terms at a given point. Term evaluation commutes with inclusion and quantifier-free truth is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)

variable {Γ : List (Fm PTm 1)}

variable (M : PRAModel) (x : M.V)

def carrier := { y : M.V // ∃ t : PTm 1, M.tm.eval t ![x] = y }

def name (t : PTm 1) : carrier M x := ⟨M.tm.eval t ![x],t,rfl⟩

def point : carrier M x := ⟨x,var 0,M.tm.eval_var 0 ![x]⟩

private theorem closed {k : ℕ} (s : PTm k) (e : Fin k → carrier M x) :
    ∃ t : PTm 1, M.tm.eval t ![x] = M.tm.eval s (fun i => (e i).val) := by
  choose σ h using fun i => (e i).property
  exact ⟨Syn.subst σ s, (M.tm.eval_subst σ s ![x]).trans (congrArg (M.tm.eval s) (funext h))⟩

def terms : TermModel PTm (carrier M x) where
  eval s e := ⟨_,closed M x s e⟩
  eval_var i _ := Subtype.ext (M.tm.eval_var i _)
  eval_subst σ s _ := Subtype.ext (M.tm.eval_subst σ s _)

theorem eval_inclusion {k : ℕ} (s : PTm k) (e : Fin k → carrier M x) :
    ((terms M x).eval s e).val = M.tm.eval s (fun i => (e i).val) := rfl

theorem truth : ∀ {k : ℕ} {φ : Fm PTm k}, φ.QF → ∀ e : Fin k → carrier M x,
    (terms M x).Holds φ e ↔ M.tm.Holds φ (fun i => (e i).val)
  | _, .eq _ _, _, _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  | _, .bot, _, _ => Iff.rfl
  | _, .and _ _, q, e => and_congr (truth q.1 e) (truth q.2 e)
  | _, .or _ _, q, e => or_congr (truth q.1 e) (truth q.2 e)
  | _, .imp _ _, q, e => imp_congr (truth q.1 e) (truth q.2 e)
  | _, .all _, q, _ => False.elim q
  | _, .ex _, q, _ => False.elim q

#print axioms eval_inclusion
#print axioms truth

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull
