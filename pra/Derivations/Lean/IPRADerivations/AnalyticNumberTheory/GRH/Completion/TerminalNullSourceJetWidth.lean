import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialProduct

/-! The common width is the least bound on the filling lengths below
the word count. The empty family has width zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (mx le_mx mx_le mx_le_sum)
open TerminalFillingPolynomialProduct (fillingHorizon subst_fillingHorizon)

variable {n : ℕ}

variable (A : PTm 2) (r d : PTm 1)

def widthBody : PTm 2 :=
  succ (fillingHorizon A (succ (inst1 d (var 1))) (inst1 r (var 1)))

def commonWidth (W : PTm 1) := mx (widthBody A r d) W (var 0 : PTm 1)

theorem width_body_at (i x : PTm n) :
    Syn.subst ![i,x] (widthBody A r d) =
      succ (fillingHorizon (inst2 A i x) (succ (inst1 d x)) (inst1 r x)) := by
  simp only [widthBody,inst2,PTm.subst_succ,subst_fillingHorizon,subst_inst1,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem width_covered {Δ : List (Fm PTm 1)} (W i : PTm 1) (hi : Δ ⊢[PRAAx] lt i W) :
    Δ ⊢[PRAAx] le (succ (fillingHorizon (inst2 A i (var 0)) (succ d) r))
      (commonWidth A r d W) := by
  have h := le_mx (widthBody A r d) (x := var 0) hi
  rw [inst2, width_body_at, inst1_var, inst1_var] at h
  exact h

variable {Δ : List (Fm PTm 1)}

/-- It suffices to prove the requested bound separately for each filling. -/
theorem commonWidth_le (W J : PTm 1)
    (h : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶ le (widthBody A r d) (Syn.shift J))) :
    Δ ⊢[PRAAx] le (commonWidth A r d W) J := by
  refine mx_le (widthBody A r d) ?_
  rw [inst2_shift_var]
  exact h

/-- The former sum of the lengths remains a sufficient width. -/
theorem commonWidth_le_sum (W : PTm 1) :
    Δ ⊢[PRAAx] le (commonWidth A r d W) (ap2 (sumF (widthBody A r d)) W (var 0)) :=
  mx_le_sum (widthBody A r d) W (var 0)

#print axioms width_body_at
#print axioms width_covered
#print axioms commonWidth_le
#print axioms commonWidth_le_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
