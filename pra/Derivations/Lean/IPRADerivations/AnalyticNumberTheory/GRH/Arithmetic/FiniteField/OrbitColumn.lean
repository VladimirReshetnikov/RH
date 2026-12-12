import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitSum

/-! Compute the same rectangular sum by adjoining one
column at a time. The new column sums a geometric series
with ratio g^i and multiplier x^i. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x g : PTm n}

theorem exchange (h : Γ ⊢[PRAAx] valid p d H) (a b c e : PTm n) :
    Γ ⊢[PRAAx] plus p d (plus p d a b) (plus p d c e) ≐
      plus p d (plus p d a c) (plus p d b e) := by
  ipra_rw [group h a b _,← group h b c e,swap h b c,group h c b e,← group h a c _] using [subst_plus]

theorem rectangle_lt (h : Γ ⊢[PRAAx] valid p d H) (g x i k : PTm n) :
    Γ ⊢[PRAAx] lt (rectangle p d H g x i k) (pw p d) := by
  ipra_induct k using [subst_rectangle]
  · ipra_rw [no_rows]
    exact zero_lt_pw (pos h) _
  · ipra_step [ih] with [h] using [subst_valid,subst_rectangle]
    ipra_rw [add_row]
    exact plus_lt h ih (geom_lt h _ _)

theorem no_columns (h : Γ ⊢[PRAAx] valid p d H) (g x k : PTm n) :
    Γ ⊢[PRAAx] rectangle p d H g x zero k ≐ zero := by
  ipra_induct k using [subst_rectangle]
  · exact no_rows _ _ _ _ _ _
  · ipra_step [ih] with [h] using [subst_valid,subst_rectangle]
    ipra_rw [add_row,ih,geom_zero] using [subst_plus]
    exact plus_zero h (zero_lt_pw (pos h) _)

theorem add_column (h : Γ ⊢[PRAAx] valid p d H)
    (hg : Γ ⊢[PRAAx] lt g (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (i k : PTm n) :
    Γ ⊢[PRAAx] rectangle p d H g x (succ i) k ≐
      plus p d (rectangle p d H g x i k)
        (mul p d H (power p d H x i) (geom p d H (power p d H g i) k)) := by
  ipra_induct k using [subst_rectangle,subst_plus,subst_mul,subst_geom,subst_power]
  · ipra_rw [no_rows,no_rows,geom_zero,right_zero h] using [subst_plus,subst_mul]
    exact (plus_zero h (zero_lt_pw (pos h) _)).eqSymm
  · ipra_step [ih] with [h,hg,hx] using
      [subst_valid,subst_rectangle,subst_plus,subst_mul,subst_geom,subst_power]
    ipra_rw [add_row,add_row,ih,geom_succ,geom_succ,walk_power h hg hx,distribute h] using
      [subst_plus,subst_mul]
    exact exchange h _ _ _ _

#print axioms rectangle_lt
#print axioms no_columns
#print axioms add_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
