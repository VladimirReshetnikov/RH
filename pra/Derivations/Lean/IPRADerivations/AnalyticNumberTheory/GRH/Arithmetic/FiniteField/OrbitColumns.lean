import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Orthogonality

/-! For m the maximal order, sum (x g^j)^i over j < m
and a nonempty prefix of i < m. Only the constant column
survives. Its contribution is m reduced modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x : PTm n}

theorem exponent_pos (p d H : PTm n) : Γ ⊢[PRAAx] le one (exponent p d H) :=
  order_pos _ _ _ _

theorem column_step (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    {i : PTm n} (hi : Γ ⊢[PRAAx] le one i) (sm : Γ ⊢[PRAAx] lt i (exponent p d H)) :
    Γ ⊢[PRAAx] rectangle p d H (maximal p d H) x (succ i) (exponent p d H) ≐
      rectangle p d H (maximal p d H) x i (exponent p d H) := by
  refine (add_column h (maximal_mem h).andE₁ hx _ _).eqTrans ?_
  ipra_rw [geom_fixed h hi sm,right_zero h] using [subst_plus,subst_mul]
  exact plus_zero h (rectangle_lt h _ _ _ _)

theorem prefix_columns (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    {k : PTm n} (hk : Γ ⊢[PRAAx] lt k (exponent p d H)) :
    Γ ⊢[PRAAx] rectangle p d H (maximal p d H) x (succ k) (exponent p d H) ≐ rem (exponent p d H) p := by
  ipra_induct_upto k using [subst_rectangle,subst_maximal,subst_exponent]
  · refine (add_column h (maximal_mem h).andE₁ hx _ _).eqTrans ?_
    ipra_rw [no_columns h,initial,initial,zero_plus h (bound h _ _),left_one h (geom_lt h _ _)]
      using [subst_plus,subst_mul,subst_geom]
    exact geom_one h _
  · ipra_step [ih,hi] with [h,hx,hk] using [subst_rectangle,subst_maximal,subst_exponent,subst_valid]
    exact (column_step h hx (Common.one_le_succ _) (lt_of_le_of_lt hi hk)).eqTrans ih

theorem orbit_sum (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    let m := exponent p d H
    Γ ⊢[PRAAx] rectangle p d H (maximal p d H) x m m ≐ rem m p := by
  have e := Common.pos_of_one_le (exponent_pos (Γ := Γ) p d H)
  have b : Γ ⊢[PRAAx] lt (pred (exponent p d H)) (exponent p d H) :=
    le_congr e (.eqRefl _) (le_refl _)
  have t := prefix_columns h hx b
  ipra_rw [e.eqSymm] at t using [subst_rectangle]
  exact t

#print axioms column_step
#print axioms prefix_columns
#print axioms orbit_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
