import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelHull
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelNumerals

/-! The ordinary cofinal guard is universal and descends to the term model. The near estimate is quantifier-free and transfers back to the ambient model. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open OrdinaryInvolutionQueryRule (Request)

variable {Γ : List (Fm PTm 1)}

variable (M : PRAModel) (x : M.V)

private def restricts {k : ℕ} (a : Fm PTm k) :=
  ∀ e : Fin k → carrier M x, M.tm.Holds a (fun i => (e i).val) → (terms M x).Holds a e

private theorem atom {k : ℕ} {a : Fm PTm k} (q : a.QF) : restricts M x a :=
  fun e => (truth M x q e).mpr

private theorem both {k : ℕ} {a b : Fm PTm k} (ha : restricts M x a) (hb : restricts M x b) :
    restricts M x (a ⋏ b) := fun e h => ⟨ha e h.1,hb e h.2⟩

private theorem every {k : ℕ} {a : Fm PTm (k+1)} (ha : restricts M x a) :
    restricts M x (Fm.all a) := by
  intro e h y
  apply ha
  have eq : (fun i => (Fin.cases (motive := fun _ => carrier M x) y e i).val) = Fin.cases y.val (fun i => (e i).val) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [eq]
  exact h y.val

theorem guard (r : Request) (t : PTm 1) (h : M.tm.Holds (r.cofinalGuard t) ![x]) :
    (hull M x).tm.Holds (r.cofinalGuard t) ![point M x] := by
  have down : restricts M x (r.cofinalGuard t) := by
    refine both M x (both M x (atom M x (le_QF _ _)) (both M x
      (both M x (atom M x (le_QF _ _)) (every M x (atom M x ?_))) (atom M x ⟨trivial,trivial⟩)))
      (atom M x (le_QF _ _))
    exact ⟨le_QF _ _,lt_QF _ _,trivial,trivial⟩
  refine down ![point M x] ?_
  have e : (fun i => (![point M x] i).val) = ![x] := by funext i; fin_cases i; rfl
  exact (congrArg (M.tm.Holds (r.cofinalGuard t)) e).mpr h

theorem reflect {a : Fm PTm 1} (q : a.QF) (h : (hull M x).tm.Holds a ![point M x]) :
    M.tm.Holds a ![x] := by
  have up := (truth M x q ![point M x]).mp h
  have e : (fun i => (![point M x] i).val) = ![x] := by funext i; fin_cases i; rfl
  rwa [e] at up

#print axioms guard
#print axioms reflect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull
