import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Pascal

/-! Partial sums of the m-th binomial row evaluated at x.
Each new entry is the previous-row entry plus x times its
left neighbor. The two boundary entries are read separately. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def term (p d H x m i : PTm n) := mul p d H (power p d H x i) (choose p m i)
ipra_subst term [subst_mul,subst_power]

private def termStep : PTm 7 :=
  plus (var 2) (var 3) (var 1) (term (var 2) (var 3) (var 4) (var 5) (var 6) (var 0))

def row (p d H x m k : PTm n) :=
  app (recDef (zero : PTm 5) termStep) (Fin.cases k (five p d H x m))

theorem subst_row {r : ℕ} (σ : Fin n → PTm r) (p d H x m k : PTm n) :
    Syn.subst σ (row p d H x m k) =
      row (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H)
        (Syn.subst σ x) (Syn.subst σ m) (Syn.subst σ k) := by
  simp only [row,five,subst_counter_app,subst_counter_args]

theorem row_zero (p d H x m : PTm n) : Γ ⊢[PRAAx] row p d H x m zero ≐ zero := by
  simpa [row] using rec_zero (Γ := Γ) (zero : PTm 5) termStep (five p d H x m)

theorem row_succ (p d H x m i : PTm n) :
    Γ ⊢[PRAAx] row p d H x m (succ i) ≐ plus p d (row p d H x m i) (term p d H x m i) := by
  have t := rec_succ (Γ := Γ) (zero : PTm 5) termStep i (five p d H x m)
  simp only [termStep,subst_plus,subst_term,Syn.subst_var] at t
  exact t

variable {p d H x m i : PTm n}

theorem row_lt (h : Γ ⊢[PRAAx] valid p d H) (x m k : PTm n) :
    Γ ⊢[PRAAx] lt (row p d H x m k) (pw p d) := by
  ipra_induct k using [subst_row]
  · ipra_rw [row_zero]
    exact zero_lt_pw (pos h) _
  · ipra_step [ih] with [h] using [subst_valid,subst_row]
    ipra_rw [row_succ]
    exact plus_lt h ih (bound h _ _)

theorem row_one (h : Γ ⊢[PRAAx] valid p d H) (x m : PTm n) :
    Γ ⊢[PRAAx] row p d H x m (succ zero) ≐ one := by
  refine (row_succ _ _ _ _ _ _).eqTrans ?_
  unfold term
  ipra_rw [row_zero,choose_first h,initial,left_one h (identity h).andE₁] using [subst_plus,subst_mul]
  exact zero_plus h (identity h).andE₁

theorem term_last (h : Γ ⊢[PRAAx] valid p d H) (x m : PTm n) :
    Γ ⊢[PRAAx] term p d H x m m ≐ power p d H x m := by
  unfold term
  ipra_rw [choose_last h] using [subst_mul]
  exact right_one h (power_lt h _ _)

theorem term_step (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] term p d H x (succ m) (succ i) ≐
      plus p d (mul p d H x (term p d H x m i)) (term p d H x m (succ i)) := by
  unfold term
  ipra_rw [choose_step h hi,distribute h,advance,comm h (power p d H x i) x,
    assoc h hx (power_lt h _ _) (choose_lt h m i)] using [subst_mul,subst_plus]

#print axioms row_succ
#print axioms row_lt
#print axioms row_one
#print axioms term_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
