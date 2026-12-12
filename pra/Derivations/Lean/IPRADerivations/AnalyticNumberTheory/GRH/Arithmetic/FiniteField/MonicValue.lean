import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Horner

/-! Evaluate a prefix of the descending coefficients. The
implicit leading one is the value of the empty prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def step : PTm 7 :=
  combine (var 2) (var 3) (var 4) (var 6) (lower (var 2) (var 3) (var 5) (var 0)) (var 1)

def value (p d H w x k : PTm n) :=
  app (recDef (one : PTm 5) step) (Fin.cases k (five p d H w x))

theorem subst_value {r : ℕ} (σ : Fin n → PTm r) (p d H w x k : PTm n) :
    Syn.subst σ (value p d H w x k) =
      value (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H)
        (Syn.subst σ w) (Syn.subst σ x) (Syn.subst σ k) := by
  simp only [value,five,subst_counter_app,subst_counter_args]

theorem init (p d H w x : PTm n) : Γ ⊢[PRAAx] value p d H w x zero ≐ one := by
  simpa [value] using rec_zero (Γ := Γ) (one : PTm 5) step (five p d H w x)

theorem append (p d H w x k : PTm n) :
    Γ ⊢[PRAAx] value p d H w x (succ k) ≐
      combine p d H x (lower p d w k) (value p d H w x k) := by
  have h := rec_succ (Γ := Γ) (one : PTm 5) step k (five p d H w x)
  simp only [step,subst_combine,subst_lower,Syn.subst_var] at h
  exact h

theorem value_lt {p d H : PTm n} (h : Γ ⊢[PRAAx] valid p d H) (w x k : PTm n) :
    Γ ⊢[PRAAx] lt (value p d H w x k) (pw p d) := by
  ipra_cases (zero_or_succ k) as [z,s] with [h]
  · ipra_rw [z,init] using [subst_value]
    exact (identity h).andE₁
  · ipra_rw [s,append] using [subst_value]
    exact plus_lt h (lower_lt h _ _) (bound h _ _)

#print axioms append
#print axioms value_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
