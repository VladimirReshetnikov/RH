import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Product

/-! Powering in the polynomial field. Iterate the reduced
product at its fixed width, including for exponents larger
than the number of field elements. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def next : PTm 6 := mul (var 2) (var 3) (var 4) (var 1) (var 5)

def power (p d H a i : PTm n) :=
  app (recDef (one : PTm 4) next) (Fin.cases i (four p d H a))

theorem subst_power {m : ℕ} (σ : Fin n → PTm m) (p d H a i : PTm n) :
    Syn.subst σ (power p d H a i) =
      power (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H) (Syn.subst σ a) (Syn.subst σ i) := by
  simp only [power,four,three,subst_counter_app,subst_counter_args]

theorem initial (p d H a : PTm n) : Γ ⊢[PRAAx] power p d H a zero ≐ one := by
  simpa [power] using rec_zero (Γ := Γ) (one : PTm 4) next (four p d H a)

theorem advance (p d H a i : PTm n) :
    Γ ⊢[PRAAx] power p d H a (succ i) ≐ mul p d H (power p d H a i) a := by
  have e := rec_succ (Γ := Γ) (one : PTm 4) next i (four p d H a)
  simp only [next,subst_mul,Syn.subst_var] at e
  exact e

variable {p d H a : PTm n}

theorem at_one (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] power p d H a one ≐ a := by
  refine (advance _ _ _ _ zero).eqTrans ?_
  ipra_rw [initial] using [subst_mul]
  exact left_one h ha

theorem power_lt (h : Γ ⊢[PRAAx] valid p d H) (a i : PTm n) :
    Γ ⊢[PRAAx] lt (power p d H a i) (pw p d) := by
  ipra_cases (zero_or_succ i) as [z,s] with [h]
  · ipra_rw [z,initial] using [subst_power]
    exact (identity h).andE₁
  · ipra_rw [s,advance] using [subst_power]
    exact bound h _ _

theorem power_mem (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) (i : PTm n) :
    Γ ⊢[PRAAx] member p d (power p d H a i) := by
  ipra_induct i (⟨trivial,trivial,trivial⟩) using [subst_power,subst_member]
  · ipra_rw [initial] using [subst_member]
    exact identity h
  · ipra_step [ih] with [h,ha] using [subst_power,subst_member,subst_valid]
    ipra_rw [advance] using [subst_member]
    exact closed h ih ha

theorem power_add (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) (i j : PTm n) :
    Γ ⊢[PRAAx] power p d H a (i+j) ≐ mul p d H (power p d H a i) (power p d H a j) := by
  ipra_induct j using [subst_power,subst_mul]
  · ipra_rw [add_zero,initial] using [subst_power,subst_mul]
    exact (right_one h (power_lt h _ _)).eqSymm
  · ipra_step [ih] with [h,ha] using [subst_power,subst_mul,subst_valid]
    ipra_rw [add_succ,advance,ih,advance] using [subst_power,subst_mul]
    exact assoc h (power_lt h _ _) (power_lt h _ _) ha

#print axioms advance
#print axioms power_mem
#print axioms power_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
