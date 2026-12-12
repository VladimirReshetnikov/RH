import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.RootCount

/-! For the quotient by X^m−1 the selected irreducible
factor has a root whose m-th power is one. No restriction on
m relative to the characteristic is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m A e W b : PTm n}

theorem cyclic_step (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    {N : PTm n} (hN : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] padd p N (fullWord p m (monus p one)) one ≐ xw p m := by
  have u := le_trans Common.one_le_two hp
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (cyc_word hp hm hN) (.eqRefl one)).eqTrans ?_
  refine (padd_assoc _ _ u _ _ _).eqTrans ?_
  have z := (padd_low_word u (pred_word_lt u) hp (le_trans hm (le_of_lt hN))).eqTrans
    (rem_pred_add_one u)
  exact (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) z).eqTrans
    (padd_zero_right _ _ u (full_lt_width hp (zero_lt_pw u _) hN))

theorem root (h : Γ ⊢[PRAAx] least p m (monus p one) A e W b)
    (f : Γ ⊢[PRAAx] valid p e W) :
    Γ ⊢[PRAAx] power p e W (point p e W) m ≐ one := by
  have hp := base f
  have em := h.andE₂.andE₂.andE₁
  have eN := le_trans em (fits m)
  have a := h.andE₁.andE₂.andE₁
  have u := (identity f).andE₁
  have w := f.andE₂.andE₂.andE₁
  refine (point_power f em (le_refl m)).eqSymm.eqTrans ?_
  refine (rmod_congr_arg (cyclic_step hp a (room m)).eqSymm).eqTrans ?_
  have small := lt_of_lt_of_le u (pw_le_pw_exp (pos f) eN)
  refine (red_add hp w eN (full_lt_width hp h.andE₁.andE₂.andE₂ (room m)) small).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (divides_modulus h)
    (rmod_low hp w eN u)).eqTrans ?_
  exact (padd_comm _ _ (pos f) _ _).eqTrans (padd_zero_right _ _ (pos f) small)

#print axioms cyclic_step
#print axioms root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
