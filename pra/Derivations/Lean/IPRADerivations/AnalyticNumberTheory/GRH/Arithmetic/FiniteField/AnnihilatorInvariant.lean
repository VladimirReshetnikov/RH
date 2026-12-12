import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorUpper

/-! If the selected factor has degree e, the class of X
has order dividing p^e−1. Thus the selected residue in
the original quotient is fixed by this shift. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m e W A b : PTm n}

theorem point_member (h : Γ ⊢[PRAAx] least p m (monus p one) A e W b)
    (f : Γ ⊢[PRAAx] valid p e W) : Γ ⊢[PRAAx] member p e (point p e W) := by
  have z := root h f
  have u := Common.pos_of_one_le h.andE₁.andE₂.andE₁
  ipra_rw [u,advance] at z using [subst_power]
  refine .andI (point_lt f) (.impI ((identity f).andE₂.wk.impE ?_))
  exact z.wk.eqSymm.eqTrans ((mul_congr_right _ _ _ _ .hyp0).eqTrans (right_zero f.wk _))

theorem fixes_residue (h : Γ ⊢[PRAAx] least p m (monus p one) A e W b)
    (f : Γ ⊢[PRAAx] valid p e W) (fit : Γ ⊢[PRAAx] le (size p e) m) :
    let c := mul p m (monus p one) A b
    Γ ⊢[PRAAx] mul p m (monus p one) (xw p (size p e)) c ≐ c := by
  intro c
  have r := h.andE₁
  have a := (point_power f h.andE₂.andE₂.andE₁ fit).eqTrans (fermat f (point_member h f))
  have u := full_lt_width (base f) (zero_lt_pw (pos f) (size p e)) (Order.lt_succ_of_le fit)
  refine (remainder_action h u).eqTrans ?_
  exact (rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) a (.eqRefl c))).eqTrans
    (act_one r (act_lt r _ _))

#print axioms point_member
#print axioms fixes_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
