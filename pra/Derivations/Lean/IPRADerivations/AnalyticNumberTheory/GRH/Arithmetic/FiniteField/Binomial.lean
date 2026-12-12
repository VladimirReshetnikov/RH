import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.BinomialStep

/-! Binomial expansion of (1+x)^m by a quantifier-free
induction. At m=p all the interior entries disappear. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x : PTm n}

theorem binomial (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (m : PTm n) :
    Γ ⊢[PRAAx] row p d H x m (succ m) ≐ power p d H (plus p d one x) m := by
  ipra_induct m using [subst_row,subst_plus,subst_power]
  · exact (row_one h _ _).eqTrans (initial _ _ _ _).eqSymm
  · ipra_step [ih] with [h,hx] using [subst_valid,subst_row,subst_plus,subst_power]
    ipra_rw [row_next h hx,ih,advance] using [subst_mul]
    exact comm h _ _

theorem interior (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n) :
    Γ ⊢[PRAAx] row p d H x p p ≐ one := by
  have a : Γ ⊢[PRAAx] row p d H x p (succ (pred p)) ≐ one := by
    ipra_induct_upto (pred p) using [subst_row]
    · exact row_one h _ _
    · ipra_step [ih,hi] with [h] using [subst_valid,subst_row]
      refine (row_succ _ _ _ _ _ _).eqTrans ?_
      unfold term
      ipra_rw [ih,choose_prime h hi,right_zero h] using [subst_plus,subst_mul]
      exact plus_zero h (identity h).andE₁
  ipra_rw [(Common.pos_of_one_le (pos h)).eqSymm] at a using [subst_row]
  exact a

theorem shift_power (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] power p d H (plus p d one x) p ≐ plus p d one (power p d H x p) := by
  refine (binomial h hx p).eqSymm.eqTrans ((row_succ _ _ _ _ _ _).eqTrans ?_)
  ipra_rw [interior h,term_last h] using [subst_plus]

#print axioms binomial
#print axioms interior
#print axioms shift_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
