import IPRADerivations.Foundations.StandardModel.StandardArithmetic
import IPRADerivations.AnalyticNumberTheory.Riemann.LogReading
import IPRADerivations.Core.Signum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Standard evaluation of unary natural-number operations

The compiled binary logarithm and the iPRA integer square root both
round down. The signum term records whether its argument is nonzero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.StandardIntegerReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (value value_logCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic
  (holds_le holds_lt eval_mul eval_add eval_succ eval_zero eval_monus)

variable {k : ℕ}

theorem eval_ap1 (f : PR 1) (x : PTm k) (e : Fin k → ℕ) :
    termValue (ap1 f x) e = value f (fun _ => termValue x e) := by
  change value f (fun i => termValue (![x] i) e) = _
  apply congrArg (value f)
  exact funext (Fin.cases rfl (fun i => i.elim0))

theorem eval_blog (y : PTm k) (e : Fin k → ℕ) :
    termValue (blog y) e = Nat.log 2 (termValue y e) := by
  rw [blog, eval_ap1, value_logCode]
  exact Nat.log2_eq_log_two

theorem eval_isqrt (y : PTm k) (e : Fin k → ℕ) :
    termValue (isqrt y) e = (termValue y e).sqrt := by
  have low := (holds_le _ _ e).1 (naturalTerms_sound
    (isqrt_le (Γ := ([] : List (Fm PTm k))) y) e (by simp))
  have high := (holds_lt _ _ e).1 (naturalTerms_sound
    (lt_isqrt_succ_sq (Γ := ([] : List (Fm PTm k))) y) e (by simp))
  simp only [eval_mul, eval_add, eval_succ, eval_zero] at low high
  exact Nat.eq_sqrt.mpr ⟨low, high⟩

theorem eval_signum (p : PTm k) (e : Fin k → ℕ) :
    termValue (LeanProofs.IPRA.Signum.sg p) e = if termValue p e = 0 then 0 else 1 := by
  simp only [LeanProofs.IPRA.Signum.sg,eval_monus,eval_succ,eval_zero]
  split <;> omega

end LeanProofs.IPRA.Foundations.StandardIntegerReading
