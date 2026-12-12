import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorPoint

/-! The powers of the class of X are precisely the remainders
of the corresponding monomials, up to the common degree bound. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p e W m k : PTm n}

theorem point_step (h : Γ ⊢[PRAAx] valid p e W) (em : Γ ⊢[PRAAx] le e m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] rmod p (width m) e W (xw p (succ k)) ≐
      mul p e W (rmod p (width m) e W (xw p k)) (point p e W) := by
  have he := h.andE₂.andE₁
  have hp := pos h
  have hw := h.andE₂.andE₂.andE₁
  have hn := le_trans em (fits m)
  have a := full_lt_width (base h) (zero_lt_pw hp k) (lt_of_lt_of_le hk (le_add_left m e))
  have b := full_lt (base h) (zero_lt_pw hp one)
  have u := rmod_lt (base h) hw hn _ (full_lt_width (base h) (zero_lt_pw hp k) (lt_of_lt_of_le hk (fits m)))
  have v := full_lt_width (base h) (zero_lt_pw hp one)
    (show Γ ⊢[PRAAx] lt one (e+one) by ipra_le! with [he])
  refine (rmod_congr_arg (xw_succ (base h) (le_trans (Order.succ_le_succ hk) (room m))).eqSymm).eqTrans ?_
  refine (rmod_congr_arg (pmul_comm _ _ _ _ hp)).eqTrans ?_
  refine (red_mul (base h) hw hn a b (by ipra_le! with [he,em] using [width])).eqTrans ?_
  refine (rmod_congr_arg (pmul_comm _ _ _ _ hp)).eqTrans ?_
  refine (red_mul (base h) hw hn v u (by ipra_le! with [he,em] using [width])).eqTrans ?_
  refine (rmod_congr_arg (pmul_comm _ _ _ _ hp)).eqTrans ?_
  refine (rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (point_at h em))).eqTrans ?_
  exact product_at h em u (point_lt h)

def basis (p m e W k : PTm n) := rmod p (width m) e W (xw p k)

theorem subst_basis {r : ℕ} (σ : Fin n → PTm r) (p m e W k : PTm n) :
    Syn.subst σ (basis p m e W k) =
      basis (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ e) (Syn.subst σ W) (Syn.subst σ k) := by
  simp only [basis,subst_rmod,subst_width,subst_xw]

theorem point_power (h : Γ ⊢[PRAAx] valid p e W) (em : Γ ⊢[PRAAx] le e m)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] basis p m e W k ≐ power p e W (point p e W) k := by
  ipra_induct_upto k using [subst_basis,subst_power,subst_point]
  · refine (rmod_congr_arg (xw_zero_eq p)).eqTrans ?_
    exact (rmod_low (base h) h.andE₂.andE₂.andE₁ (le_trans em (fits m))
      (identity h).andE₁).eqTrans (initial _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [h,em,hk] using
      [subst_valid,subst_basis,subst_power,subst_point]
    refine (point_step h em (le_trans hi hk)).eqTrans (Prf.eqTrans ?_ (advance _ _ _ _ _).eqSymm)
    exact rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) ih (.eqRefl _))

#print axioms point_step
#print axioms point_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
