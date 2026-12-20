import IPRADerivations.AnalyticNumberTheory.Riemann.StandardReading
import IPRADerivations.Core.Evaluation
import IPRADerivations.Core.Pairing

/-!
# Standard-model agreement with closed numeral evaluation

The standard-model evaluator `termValue` and the primitive-recursive evaluator `PTm.ev`
used by `Core.Evaluation` agree on every PR term, turning any standard-model equality at a
valuation into an object derivation at the corresponding closed numerals.
-/

namespace LeanProofs.IPRA.Foundations.StandardNumeralEvaluation

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (value)
open scoped Fm

set_option autoImplicit false

variable {k : ℕ}

theorem eval_num (m : ℕ) (e : Fin k → ℕ) : termValue (num m) e = m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

theorem eval_one (e : Fin k → ℕ) : termValue (one : PTm k) e = 1 := rfl

private theorem program_value_eq_ev (p : PR k) : ∀ e : Fin k → ℕ, value p e = PR.ev p e := by
  induction p with
  | zero => exact fun _ => rfl
  | succ => exact fun _ => rfl
  | proj i => exact fun _ => rfl
  | comp f gs hf hg =>
      intro e
      simp only [value, PR.ev, hf, hg]
  | prec f g hf hg =>
      intro e
      let params := Fin.tail e
      let left : ℕ → ℕ := Nat.rec (value f params)
        (fun j a => value g (Fin.cases j (Fin.cases a params)))
      let right : ℕ → ℕ := Nat.rec (PR.ev f (Fin.tail e))
        (fun j a => PR.ev g (Fin.cons j (Fin.cons a (Fin.tail e))))
      have agrees (fuel : ℕ) : left fuel = right fuel := by
        induction fuel with
        | zero => exact hf params
        | succ i ih =>
            change value g (Fin.cases i (Fin.cases (left i) params)) =
              PR.ev g (Fin.cons i (Fin.cons (right i) (Fin.tail e)))
            rw [ih, hg]
            apply congrArg (PR.ev g)
            funext j
            refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) j
      exact agrees (e 0)

theorem term_value_eq_ev (t : PTm k) (e : Fin k → ℕ) : termValue t e = PTm.ev e t := by
  induction t with
  | var i => rfl
  | app p ts ih => simp only [termValue, PTm.ev, program_value_eq_ev, ih]

/-- Equality at a fixed valuation gives an object derivation of the
closed substitution by those numerals. -/
theorem prove_eq_at_numerals (s t : PTm k) (e : Fin k → ℕ) (h : termValue s e = termValue t e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Syn.subst (fun i => num (e i)) s ≐ Syn.subst (fun i => num (e i)) t :=
  LeanProofs.IPRA.eval_eq e s t (by simpa only [term_value_eq_ev] using h)

end LeanProofs.IPRA.Foundations.StandardNumeralEvaluation
