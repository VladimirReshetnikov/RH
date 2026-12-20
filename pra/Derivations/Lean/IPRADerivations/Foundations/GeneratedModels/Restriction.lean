import IPRADerivations.Foundations.GeneratedModels.TermHull
import IPRADerivations.Foundations.Henkin.Threshold

/-! Restriction of formulas to a term hull. Quantifier-free formulas transfer
in both directions. Conjunction and universal quantification preserve downward transfer. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.GeneratedModels.TermHull

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable (M : PRAModel) (x : M.V)

theorem reflect {a : Fm PTm 1} (q : a.QF) (h : (hull M x).tm.Holds a ![point M x]) :
    M.tm.Holds a ![x] := (truth_at_point M x q).mp h

/-- A nonstandard value of a unary term stays nonstandard in the term hull. -/
theorem descend (t : PTm 1) (h : M.Nonstandard (M.tm.eval t ![x])) :
    (hull M x).Nonstandard ((hull M x).tm.eval t ![point M x]) :=
  Henkin.transfer_nonstandard M x (hull M x) (point M x)
    (fun _ q => (truth_at_point M x q).mpr) t h

/-- Truth in the ambient model implies truth in the hull for each assignment from the hull. -/
def Restricts {k : ℕ} (a : Fm PTm k) : Prop :=
  ∀ e : Fin k → carrier M x, M.tm.Holds a (fun i => (e i).val) → (terms M x).Holds a e

namespace Restricts

variable {M x} {k : ℕ}

theorem qf {a : Fm PTm k} (q : a.QF) : Restricts M x a :=
  fun e => (truth M x q e).mpr

theorem and {a b : Fm PTm k} (ha : Restricts M x a) (hb : Restricts M x b) :
    Restricts M x (a ⋏ b) := fun e h => ⟨ha e h.1, hb e h.2⟩

theorem all {a : Fm PTm (k+1)} (ha : Restricts M x a) :
    Restricts M x (Fm.all a) := by
  intro e h y
  apply ha
  have eq : (fun i => (Fin.cases (motive := fun _ => carrier M x) y e i).val) =
      Fin.cases y.val (fun i => (e i).val) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq]
  exact h y.val

theorem at_point {a : Fm PTm 1} (ha : Restricts M x a) (h : M.tm.Holds a ![x]) :
    (hull M x).tm.Holds a ![point M x] := by
  apply ha ![point M x]
  rwa [point_assignment]

end Restricts

#print axioms reflect
#print axioms descend
#print axioms Restricts.at_point

end LeanProofs.IPRA.Foundations.GeneratedModels.TermHull
