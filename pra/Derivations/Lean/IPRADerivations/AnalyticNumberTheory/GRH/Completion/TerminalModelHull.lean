import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelTermAxioms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelNumerals

/-! The term values at one element form a countable PRA model. Every element of this new model has a unary term at the distinguished generator. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)

variable {Γ : List (Fm PTm 1)}

variable (M : PRAModel) (x : M.V)

theorem valid {k : ℕ} {a : Fm PTm k} (ax : PRAAx k a) (e : Fin k → carrier M x) :
    (terms M x).Holds a e := by
  have ambient := M.valid ax (fun i => (e i).val)
  cases ax with
  | ind φ q => exact induction_valid M x φ q e
  | _ => exact (truth M x (by simp [Fm.QF]) e).mpr ambient

def hull : PRAModel where
  V := carrier M x
  nonempty := ⟨point M x⟩
  countable := by unfold carrier; infer_instance
  tm := terms M x
  valid := valid M x

theorem generated : TerminalModelNumerals.Generated (hull M x) (point M x) := by
  intro y
  obtain ⟨t,ht⟩ := y.property
  refine ⟨t,Subtype.ext ?_⟩
  change M.tm.eval t (fun i => (![point M x] i).val) = y.val
  have e : (fun i => (![point M x] i).val) = ![x] := by funext i; fin_cases i; rfl
  rwa [e]

#print axioms valid
#print axioms generated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull
