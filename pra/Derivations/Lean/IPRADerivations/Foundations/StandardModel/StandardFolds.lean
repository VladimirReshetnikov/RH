import IPRADerivations.Foundations.StandardModel.StandardArithmetic
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation

/-! # Standard-model evaluation of indexed terms and finite products -/

namespace LeanProofs.IPRA.Foundations.StandardFolds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open StandardArithmetic (eval_ap2 eval_mul eval_succ eval_var eval_inst2 eval_zero)
open StandardNumeralEvaluation (eval_num)
open scoped BigOperators

set_option autoImplicit false

variable {n : ℕ}

/-- A numeral in the newest variable reads as the corresponding extended valuation. -/
theorem eval_inst_num (t : PTm (n+1)) (i : ℕ) (e : Fin n → ℕ) :
    termValue (Syn.subst (Syn.inst (num i)) t) e = termValue t (Fin.cases i e) := by
  rw [term_subst]
  congr 1
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j
  · simp only [Syn.inst_zero, Fin.cases_zero, eval_num]
  · rfl

/-- Read a proved body equation at a numeric index of a sum or product. -/
theorem eval_inst2_num {body : PTm 2} {i : ℕ} {x y : PTm n} (e : Fin n → ℕ)
    (h : ([] : List (Fm PTm n)) ⊢[PRAAx] inst2 body (num i) x ≐ y) :
    termValue body ![i,termValue x e] = termValue y e := by
  simpa only [eval_inst2, eval_num] using StandardArithmetic.eval_eq e h

/-- Read a compiled natural product as the corresponding finite product. -/
theorem eval_prodF (F : PTm 2) (N z : PTm n) (e : Fin n → ℕ) :
    termValue (ap2 (prodF F) N z) e = ∏ i ∈ Finset.range (termValue N e), termValue F ![i,termValue z e] := by
  rw [eval_ap2]
  generalize termValue z e = w
  generalize termValue N e = k
  induction k with
  | zero =>
    have h := StandardArithmetic.eval_eq (fun _ : Fin 1 => w) (prod_zero F (var 0 : PTm 1))
    simpa only [eval_ap2, eval_zero, eval_succ, eval_var, Finset.range_zero, Finset.prod_empty, Nat.zero_add] using h
  | succ k ih =>
    have step : ([] : List (Fm PTm 2)) ⊢[PRAAx]
        ap2 (prodF F) (succ (var 0)) (var 1) ≐ ap2 (prodF F) (var 0) (var 1) * inst2 F (var 0) (var 1) :=
      prod_succ F _ _
    have h := StandardArithmetic.eval_eq ![k,w] step
    simpa only [eval_ap2, eval_mul, eval_succ, eval_var, eval_inst2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Finset.prod_range_succ, ih] using h

end LeanProofs.IPRA.Foundations.StandardFolds
