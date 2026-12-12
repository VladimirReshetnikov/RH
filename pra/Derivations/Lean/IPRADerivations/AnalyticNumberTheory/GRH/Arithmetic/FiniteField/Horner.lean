import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Frobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Additive

/-! Evaluate a monic word of degree d at a polynomial
field element by Horner's rule. The leading coefficient
is implicit and the remaining digits are read downwards. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def hornerStep : PTm 7 :=
  plus (var 2) (var 3) (mul (var 2) (var 3) (var 4) (var 1) (var 6))
    (coef (var 2) (var 5) (monus (var 3) (succ (var 0))))

def horner (p d H w x k : PTm n) :=
  app (recDef (one : PTm 5) hornerStep) (Fin.cases k (five p d H w x))

theorem subst_horner {r : ℕ} (σ : Fin n → PTm r) (p d H w x k : PTm n) :
    Syn.subst σ (horner p d H w x k) =
      horner (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H)
        (Syn.subst σ w) (Syn.subst σ x) (Syn.subst σ k) := by
  simp only [horner,five,subst_counter_app,subst_counter_args]

theorem leading (p d H w x : PTm n) : Γ ⊢[PRAAx] horner p d H w x zero ≐ one := by
  simpa [horner] using rec_zero (Γ := Γ) (one : PTm 5) hornerStep (five p d H w x)

theorem coefficient (p d H w x k : PTm n) :
    Γ ⊢[PRAAx] horner p d H w x (succ k) ≐
      plus p d (mul p d H (horner p d H w x k) x) (coef p w (monus d (succ k))) := by
  have h := rec_succ (Γ := Γ) (one : PTm 5) hornerStep k (five p d H w x)
  simp only [hornerStep,subst_plus,subst_mul,subst_coef,PTm.subst_monus,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var] at h
  exact h

theorem horner_lt {p d H : PTm n} (h : Γ ⊢[PRAAx] valid p d H) (w x k : PTm n) :
    Γ ⊢[PRAAx] lt (horner p d H w x k) (pw p d) := by
  ipra_cases (zero_or_succ k) as [z,s] with [h]
  · ipra_rw [z,leading] using [subst_horner]
    exact (identity h).andE₁
  · ipra_rw [s,coefficient] using [subst_horner]
    exact plus_lt h (bound h _ _) (lt_of_lt_of_le (coef_lt _ _ _ (pos h)) (le_base_pw h.andE₂.andE₁))

def atPower (p d H g w a : PTm n) := horner p d H w (power p d H g a) d

def evaluation : PTm 2 :=
  let z := sndT (var 1)
  atPower (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z)))
    (sndT (sndT (sndT z))) (fstT (var 1)) (var 0)

ipra_subst atPower [subst_horner,subst_power]

theorem evaluate (p d H g w a : PTm n) :
    Γ ⊢[PRAAx] inst2 evaluation a (pairT w (args p d H g)) ≐ atPower p d H g w a := by
  unfold args
  ipra_eval [evaluation,subst_atPower]

#print axioms coefficient
#print axioms horner_lt
#print axioms evaluate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
