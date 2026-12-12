import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.BinomialRow
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitColumn

/-! Sum Pascal's recurrence through the interior entries.
The final term supplies the missing x times the preceding
row's last power. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x m i : PTm n}

theorem congr_plus (p d : PTm n) {a b c e : PTm n}
    (u : Γ ⊢[PRAAx] a ≐ b) (v : Γ ⊢[PRAAx] c ≐ e) :
    Γ ⊢[PRAAx] plus p d a c ≐ plus p d b e := by
  ipra_rw [u,v] using [subst_plus]

theorem mul_congr_right (p d H x : PTm n) {a b : PTm n} (u : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] mul p d H x a ≐ mul p d H x b := by
  ipra_rw [u] using [subst_mul]

private theorem step_at (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hi : Γ ⊢[PRAAx] lt i m)
    (ih : Γ ⊢[PRAAx] row p d H x (succ m) (succ i) ≐
      plus p d (mul p d H x (row p d H x m i)) (row p d H x m (succ i))) :
    Γ ⊢[PRAAx] row p d H x (succ m) (succ (succ i)) ≐
      plus p d (mul p d H x (row p d H x m (succ i))) (row p d H x m (succ (succ i))) := by
  refine (row_succ _ _ _ _ _ _).eqTrans ?_
  have t := (mul_congr_right p d H x (row_succ (Γ := Γ) p d H x m i)).eqTrans
    (distribute h _ _ _)
  refine (congr_plus p d ih (term_step h hx hi)).eqTrans ?_
  exact (exchange h _ _ _ _).eqTrans (congr_plus p d t (row_succ p d H x m (succ i))).eqSymm

theorem row_shift (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (m : PTm n) :
    Γ ⊢[PRAAx] row p d H x (succ m) (succ m) ≐
      plus p d (mul p d H x (row p d H x m m)) (row p d H x m (succ m)) := by
  have aux (i : PTm n) (hi : Γ ⊢[PRAAx] le i m) :
      Γ ⊢[PRAAx] row p d H x (succ m) (succ i) ≐
        plus p d (mul p d H x (row p d H x m i)) (row p d H x m (succ i)) := by
    ipra_induct_upto i using [subst_row,subst_mul,subst_plus]
    · ipra_rw [row_one h,row_one h,row_zero,right_zero h] using [subst_plus,subst_mul]
      exact (zero_plus h (identity h).andE₁).eqSymm
    · ipra_step [ih,hj] with [h,hx,hi] using [subst_valid,subst_row,subst_mul,subst_plus]
      exact step_at h hx (lt_of_lt_of_le hj hi) ih
  exact aux m (le_refl m)

theorem row_next (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (m : PTm n) :
    Γ ⊢[PRAAx] row p d H x (succ m) (succ (succ m)) ≐
      mul p d H (plus p d one x) (row p d H x m (succ m)) := by
  refine (row_succ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [row_shift h hx,term_last h,advance,comm h (power p d H x m) x,
    swap h (mul _ _ _ x (row _ _ _ _ _ m)) _,group h,← distribute h x] using [subst_plus,subst_mul]
  have e := (row_succ (Γ := Γ) p d H x m m)
  ipra_rw [term_last h] at e using [subst_plus]
  ipra_rw [e.eqSymm,comm h (plus p d one x) _,distribute h,right_one h (row_lt h _ _ _),
    comm h (row p d H x m (succ m)) x] using [subst_plus,subst_mul]

#print axioms row_shift
#print axioms row_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
