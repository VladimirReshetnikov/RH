import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorLeast

/-! A polynomial of degree at most m and its remainder by the
selected monic act identically on the chosen residue. Thus the
monic divides every such polynomial killing this residue. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m H A e W b X : PTm n}

theorem act_add (h : Γ ⊢[PRAAx] ring p m H) (x y c : PTm n) :
    Γ ⊢[PRAAx] mul p m H (padd p (width m) x y) c ≐
      padd p (width m) (mul p m H x c) (mul p m H y c) :=
  (rmod_congr_arg (pmul_add_left _ _ (positive h) _ _ _)).eqTrans
    (red_add h.andE₁ h.andE₂.andE₂ (fits m) (pmul_lt _ _ _ _ (positive h))
      (pmul_lt _ _ _ _ (positive h)))

theorem remainder_action (h : Γ ⊢[PRAAx] least p m H A e W b)
    (hx : Γ ⊢[PRAAx] lt X (pw p (succ m))) :
    let c := mul p m H A b
    Γ ⊢[PRAAx] mul p m H X c ≐ mul p m H (rmod p (width m) e W X) c := by
  intro c
  ipra_obtain ⟨r,he,em,hw,_,_,_,kill⟩ := h
  have hp := positive r
  have hN := le_trans em (fits m)
  have hwN := lt_of_lt_of_le hx (pw_le_pw_exp hp (room m))
  have q := qmod_small r.andE₁ hw hN (v := m) (by ipra_le! with [em] using [width])
    (lt_of_lt_of_le hx (pw_le_pw_exp hp (by ipra_le! with [he])))
  have pr := act_product r q (full_lt_width r.andE₁ hw (Order.lt_succ_of_le em)) (act_lt r A b)
  ipra_rw [kill,act_zero r] at pr using [subst_mul]
  have dec := msplit r.andE₁ hw hN X hwN
  refine (rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) dec.eqSymm
    (.eqRefl c))).eqTrans ((act_add r _ _ c).eqTrans ?_)
  exact (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) pr).eqTrans
    (padd_zero_right _ _ hp (lt_of_lt_of_le (act_lt r _ _) (pw_le_pw_exp hp (fits m))))

theorem remainder_zero (h : Γ ⊢[PRAAx] least p m H A e W b)
    (hx : Γ ⊢[PRAAx] lt X (pw p (succ m)))
    (kill : Γ ⊢[PRAAx] mul p m H X (mul p m H A b) ≐ zero) :
    Γ ⊢[PRAAx] rmod p (width m) e W X ≐ zero := by
  have t := h.andE₂.andE₂.andE₂.andE₂.andE₂
  have low := rmod_lt h.andE₁.andE₁ h.andE₂.andE₂.andE₂.andE₁ (le_trans h.andE₂.andE₂.andE₁ (fits m)) X
    (lt_of_lt_of_le hx (pw_le_pw_exp (positive h.andE₁) (room m)))
  exact short_zero h low t.andE₁ t.andE₂.andE₁ ((remainder_action h hx).eqSymm.eqTrans kill)

theorem divides_modulus (h : Γ ⊢[PRAAx] least p m H A e W b) :
    Γ ⊢[PRAAx] rmod p (width m) e W (fullWord p m H) ≐ zero :=
  remainder_zero h (full_lt h.andE₁.andE₁ h.andE₁.andE₂.andE₂)
    (modulus_action h.andE₁ (act_lt h.andE₁ _ _))

#print axioms remainder_action
#print axioms remainder_zero
#print axioms divides_modulus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
