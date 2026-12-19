import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePrimeSelected

/-! Evaluate a reversed polynomial of the original determinant
before inverting. The basic cancellation is U^(j+k) X^k = U^j
when UX = I. The exponent and the matrix size are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk start subst_walk)
open TerminalIndexedMatrix (lift same sameRow mul compose refl trans symm assoc get subst_lift subst_mul subst_same)
open TerminalLatticeMap (cells)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open private check check_eq action_step from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCommuting
open private left_unit from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeLinearity

def orbit (X m j : PTm n) := lift (walk X (unit m) m j) m
ipra_subst orbit [subst_lift,subst_walk,subst_unit]

theorem right_next (U m j : PTm n) :
    Γ ⊢[PRAAx] same (mul (orbit U m j) (lift U m) m) (orbit U m (succ j)) m := by
  let S := check (Syn.shift U) (unit (Syn.shift m)) (Syn.shift m) (lift (Syn.shift U) (Syn.shift m))
    (Syn.shift U) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,check_eq,subst_acts,subst_walk,subst_unit,subst_lift,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      ipra_rw [start U (unit m) m] using [subst_acts]
      exact trans (TerminalLatticeNeutral.right U m) (left_unit U m)
    · simp only [S,check_eq,subst_acts,subst_walk,subst_unit,subst_lift,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih]
      ipra_rw [TerminalIndexedLattice.advance (Syn.shift U) (unit (Syn.shift m)) (Syn.shift m) (var 0)] using [subst_acts]
      exact action_step _ _ _ _ _ (refl _ _) ih
  simp only [S,check_eq] at all
  ipra_specialize all at j as a using [subst_acts,subst_walk,subst_lift,subst_unit]
  exact trans (symm a) (next U (unit m) m j)

def undo (X U m : PTm n) := same (mul (lift U m) (lift X m) m) (lift (unit m) m) m
def reduced (X U m j k : PTm n) :=
  same (mul (orbit U m (j+k)) (orbit X m k) m) (orbit U m j) m

ipra_subst undo [subst_same,subst_mul,subst_lift,subst_unit]
ipra_subst reduced [subst_same,subst_mul,subst_orbit]

private theorem reduce_step (X U m j k : PTm n)
    (h : Γ ⊢[PRAAx] undo X U m) (ih : Γ ⊢[PRAAx] reduced X U m j k) :
    Γ ⊢[PRAAx] reduced X U m j (succ k) := by
  let T := orbit U m (j+k)
  let R := orbit X m k
  have a := compose (symm (right_next (Γ := Γ) U m (j+k))) (symm (next X (unit m) m k))
  have b := assoc (Γ := Γ) T (lift U m) (mul (lift X m) R m) m
  have c := symm (assoc (Γ := Γ) (lift U m) (lift X m) R m)
  have d := compose h (refl R m)
  have e := symm (left_unit (Γ := Γ) (walk X (unit m) m k) m)
  have f := compose (refl T m) (trans (trans c d) e)
  unfold reduced at ih ⊢
  unfold T at f
  unfold orbit at f ih
  have step := trans f ih
  ipra_rw [add_succ j k] using [subst_same,subst_mul,subst_orbit]
  exact trans (trans a b) step

private def checkReduced (X U m j k : PTm n) : BFm n :=
  cells (mul (orbit U m (j+k)) (orbit X m k) m) (orbit U m j) m

private theorem check_reduced (X U m j k : PTm n) :
    formula (checkReduced X U m j k) = reduced X U m j k := rfl

theorem rewind (X U m j k : PTm n) (h : Γ ⊢[PRAAx] undo X U m) :
    Γ ⊢[PRAAx] reduced X U m j k := by
  let S := checkReduced (Syn.shift X) (Syn.shift U) (Syn.shift m) (Syn.shift j) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,check_reduced,subst_reduced,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold reduced orbit
      ipra_rw [add_zero j,start X (unit m) m] using [subst_same,subst_mul,subst_lift,subst_walk]
      exact TerminalLatticeNeutral.right _ _
    · simp only [S,check_reduced,subst_reduced,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [h] using [subst_undo]
      exact reduce_step _ _ _ _ _ h ih
  simp only [S,check_reduced] at all
  ipra_elim all at k using [subst_reduced]

#print axioms right_next
#print axioms rewind

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
