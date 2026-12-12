import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorFrobenius

/-! Lift the fixed-point condition from X to all field
elements by bounded induction over their base-p digits. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p e W d k : PTm n}

theorem iterate_term (h : Γ ⊢[PRAAx] valid p e W)
    (fix : Γ ⊢[PRAAx] conjugate p e W (point p e W) d ≐ point p e W)
    (x : PTm n) (hk : Γ ⊢[PRAAx] lt k e) :
    Γ ⊢[PRAAx] conjugate p e W (mul p e W (coef p x k) (xw p k)) d ≐
      mul p e W (coef p x k) (xw p k) := by
  have hp := pos h
  have t := coef_lt p x k hp
  have a := iterate_const h t d
  have b := iterate_basis h fix hk
  unfold conjugate at a b ⊢
  refine (power_product h (lt_of_lt_of_le t (le_base_pw h.andE₂.andE₁))
    (full_lt_width (base h) (zero_lt_pw hp k) hk) _).eqTrans ?_
  ipra_rw [a,b] using [subst_mul]

theorem iterate_trunc (h : Γ ⊢[PRAAx] valid p e W)
    (fix : Γ ⊢[PRAAx] conjugate p e W (point p e W) d ≐ point p e W)
    (x : PTm n) (hk : Γ ⊢[PRAAx] le k e) :
    Γ ⊢[PRAAx] conjugate p e W (trunc p x k) d ≐ trunc p x k := by
  ipra_induct_upto k using [subst_trunc,subst_conjugate]
  · unfold trunc
    ipra_rw [pw_zero,rem_one] using [subst_conjugate]
    exact iterate_const h (pos h) d
  · ipra_step [ih,hi] with [h,fix,hk] using [subst_valid,subst_conjugate,subst_trunc,subst_point]
    have v := le_trans hi hk
    have u := trunc_next h (Syn.shift x) v
    refine Prf.eqTrans ?_ u
    ipra_rw [u.eqSymm] using [subst_conjugate]
    exact (iterate_add h (trunc_lt h _ (le_of_lt v)) (bound h _ _) _).eqTrans
      (congr_plus _ _ ih (iterate_term h fix _ v))

theorem iterate_field (h : Γ ⊢[PRAAx] valid p e W)
    (fix : Γ ⊢[PRAAx] conjugate p e W (point p e W) d ≐ point p e W)
    {x : PTm n} (hx : Γ ⊢[PRAAx] lt x (pw p e)) :
    Γ ⊢[PRAAx] conjugate p e W x d ≐ x := by
  have z : Γ ⊢[PRAAx] trunc p x e ≐ x :=
    (Division.div_mod_of_lt (Common.pos_of_one_le (zero_lt_pw (pos h) e)) hx).andE₂
  have t := iterate_trunc h fix x (le_refl e)
  ipra_rw [z] at t using [subst_conjugate]
  exact t

#print axioms iterate_term
#print axioms iterate_trunc
#print axioms iterate_field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
