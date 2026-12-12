import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorIrreducible

/-! Read X and products at the common width of the quotient
and its selected field. The field multiplication program
normally works at the smaller width determined by e. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports
open HeckeColengthMonicWordMultiplication (monic_remainder_widen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (p e W : PTm n) := rmod p (width e) e W (xw p one)
theorem subst_point {r : ℕ} (σ : Fin n → PTm r) (p e W : PTm n) :
    Syn.subst σ (point p e W) = point (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ W) := by
  simp only [point,subst_rmod,subst_xw,subst_width,one,ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

variable {p e W m x y : PTm n}

theorem wide_le (em : Γ ⊢[PRAAx] le e m) : Γ ⊢[PRAAx] le (width e) (width m) := by
  ipra_le! with [em] using [width]

theorem point_lt (h : Γ ⊢[PRAAx] valid p e W) : Γ ⊢[PRAAx] lt (point p e W) (pw p e) :=
  rmod_lt (base h) h.andE₂.andE₂.andE₁ (fits e) _
    (full_lt_width (base h) (zero_lt_pw (pos h) _) (lt_of_le_of_lt h.andE₂.andE₁ (room e)))

theorem point_at (h : Γ ⊢[PRAAx] valid p e W) (em : Γ ⊢[PRAAx] le e m) :
    Γ ⊢[PRAAx] rmod p (width m) e W (xw p one) ≐ point p e W :=
  monic_remainder_widen _ _ _ _ _ _ (base h) h.andE₂.andE₂.andE₁ (fits e) (wide_le em)
    (full_lt_width (base h) (zero_lt_pw (pos h) _) (lt_of_le_of_lt h.andE₂.andE₁ (room e)))

theorem product_at (h : Γ ⊢[PRAAx] valid p e W) (em : Γ ⊢[PRAAx] le e m)
    (hx : Γ ⊢[PRAAx] lt x (pw p e)) (hy : Γ ⊢[PRAAx] lt y (pw p e)) :
    Γ ⊢[PRAAx] rmod p (width m) e W (pmul p (width m) x y) ≐ mul p e W x y := by
  have a : Γ ⊢[PRAAx] le (e+e) (width e) := by ipra_le! using [width]
  have small := lt_of_lt_of_le (pmul_low (pos h) hx hy (le_trans a (wide_le em)))
    (pw_le_pw_exp (pos h) a)
  refine (monic_remainder_widen _ _ _ _ _ _ (base h) h.andE₂.andE₂.andE₁ (fits e)
    (wide_le em) small).eqTrans ?_
  exact rmod_congr_arg (pmul_shrink (pos h) (wide_le em) small)

#print axioms point_lt
#print axioms point_at
#print axioms product_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
