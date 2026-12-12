import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.FrobeniusProduct

/-! If the d-th iterate of Frobenius fixes the class of X,
it fixes each of its scalar multiples and powers. The same
iterate preserves addition. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p e W d x y : PTm n}

theorem iterate_add (h : Γ ⊢[PRAAx] valid p e W) (hx : Γ ⊢[PRAAx] lt x (pw p e))
    (hy : Γ ⊢[PRAAx] lt y (pw p e)) (d : PTm n) :
    Γ ⊢[PRAAx] conjugate p e W (plus p e x y) d ≐
      plus p e (conjugate p e W x d) (conjugate p e W y d) := by
  ipra_induct d using [subst_conjugate,subst_plus]
  · exact (origin h (plus_lt h hx hy)).eqTrans
      (congr_plus _ _ (origin h hx).eqSymm (origin h hy).eqSymm)
  · ipra_step [ih] with [h,hx,hy] using [subst_valid,subst_plus,subst_conjugate]
    ipra_rw [conjugate_next h (plus_lt h hx hy),conjugate_next h hx,conjugate_next h hy,
      (conjugate_power h (plus_lt h hx hy) _).eqSymm,(conjugate_power h hx _).eqSymm,
      (conjugate_power h hy _).eqSymm,ih] using [subst_plus,subst_power]
    exact frobenius_add h (power_lt h _ _) (power_lt h _ _)

theorem iterate_const (h : Γ ⊢[PRAAx] valid p e W)
    (hx : Γ ⊢[PRAAx] lt x p) (d : PTm n) :
    Γ ⊢[PRAAx] conjugate p e W x d ≐ x := by
  ipra_induct d using [subst_conjugate]
  · exact origin h (lt_of_lt_of_le hx (le_base_pw h.andE₂.andE₁))
  · ipra_step [ih] with [h,hx] using [subst_valid,subst_conjugate]
    refine (conjugate_next h (lt_of_lt_of_le hx (le_base_pw h.andE₂.andE₁)) _).eqTrans ?_
    ipra_rw [scalar_fixed h hx] using [subst_conjugate]
    exact ih

theorem iterate_basis (h : Γ ⊢[PRAAx] valid p e W)
    (fix : Γ ⊢[PRAAx] conjugate p e W (point p e W) d ≐ point p e W)
    {k : PTm n} (hk : Γ ⊢[PRAAx] lt k e) :
    Γ ⊢[PRAAx] conjugate p e W (xw p k) d ≐ xw p k := by
  have u := point_lt h
  have a := (rmod_low (base h) h.andE₂.andE₂.andE₁ (fits e)
    (full_lt_width (base h) (zero_lt_pw (pos h) k) hk)).eqSymm.eqTrans
    (point_power h (le_refl e) (le_of_lt hk))
  ipra_rw [a] using [subst_conjugate]
  unfold conjugate at *
  refine (power_mul h u _ _).eqSymm.eqTrans ?_
  ipra_rw [mul_comm k (pw p d),power_mul h u,fix] using [subst_power]

#print axioms iterate_add
#print axioms iterate_const
#print axioms iterate_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
