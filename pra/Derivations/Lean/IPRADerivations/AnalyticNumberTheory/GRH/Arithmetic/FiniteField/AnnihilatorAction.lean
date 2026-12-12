import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.SumLaws
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Period

/-! A polynomial acts on the quotient by a monic of degree m.
The modulus may be reducible. At width 3m+1 we can apply a
polynomial of degree m to a residue before reducing. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ring (p m H : PTm n) := le two p ⋏ le one m ⋏ lt H (pw p m)
ipra_subst ring

variable {p m H x y z : PTm n}

theorem positive (h : Γ ⊢[PRAAx] ring p m H) : Γ ⊢[PRAAx] le one p :=
  le_trans Common.one_le_two h.andE₁

theorem unit_lt (h : Γ ⊢[PRAAx] ring p m H) : Γ ⊢[PRAAx] lt one (pw p m) :=
  lt_of_lt_of_le h.andE₁ (le_base_pw h.andE₂.andE₁)

theorem act_lt (h : Γ ⊢[PRAAx] ring p m H) (x y : PTm n) :
    Γ ⊢[PRAAx] lt (mul p m H x y) (pw p m) :=
  rmod_lt h.andE₁ h.andE₂.andE₂ (fits m) _ (pmul_lt _ _ _ _ (positive h))

theorem act_one (h : Γ ⊢[PRAAx] ring p m H) (hx : Γ ⊢[PRAAx] lt x (pw p m)) :
    Γ ⊢[PRAAx] mul p m H one x ≐ x :=
  (rmod_congr_arg (pmul_one_left _ _ _ h.andE₁ (lt_of_lt_of_le hx
    (pw_le_pw_exp (positive h) (fits m))))).eqTrans (rmod_low h.andE₁ h.andE₂.andE₂ (fits m) hx)

theorem act_comm (h : Γ ⊢[PRAAx] ring p m H) (x y : PTm n) :
    Γ ⊢[PRAAx] mul p m H x y ≐ mul p m H y x :=
  rmod_congr_arg (pmul_comm _ _ _ _ (positive h))

theorem act_zero (h : Γ ⊢[PRAAx] ring p m H) (x : PTm n) :
    Γ ⊢[PRAAx] mul p m H x zero ≐ zero :=
  (act_comm h _ _).eqTrans ((rmod_congr_arg (pmul_zero_left _ _ _ (positive h))).eqTrans
    (rmod_low h.andE₁ h.andE₂.andE₂ (fits m) (zero_lt_pw (positive h) _)))

theorem act_assoc (h : Γ ⊢[PRAAx] ring p m H)
    (hx : Γ ⊢[PRAAx] lt x (pw p m)) (hy : Γ ⊢[PRAAx] lt y (pw p m))
    (hz : Γ ⊢[PRAAx] lt z (pw p m)) :
    Γ ⊢[PRAAx] mul p m H (mul p m H x y) z ≐ mul p m H x (mul p m H y z) :=
  HeckeColengthMonicWordMultiplication.reduced_word_product_assoc _ _ _ _ _ _ _
    h.andE₁ h.andE₂.andE₂ (wide m) hx hy hz

theorem act_product (h : Γ ⊢[PRAAx] ring p m H)
    (hx : Γ ⊢[PRAAx] lt x (pw p m)) (hy : Γ ⊢[PRAAx] lt y (pw p (succ m)))
    (hz : Γ ⊢[PRAAx] lt z (pw p m)) :
    Γ ⊢[PRAAx] mul p m H (pmul p (width m) x y) z ≐ mul p m H x (mul p m H y z) := by
  have hp := positive h
  have v : Γ ⊢[PRAAx] le (m + succ m) (width m) := le_add_right _ _
  have b := pmul_low hp hz hy v
  have c := lt_congr (pmul_comm _ _ _ _ hp) (.eqRefl _) b
  refine (rmod_congr_arg (pmul_assoc _ _ _ _ _ hp)).eqTrans ?_
  refine (rmod_congr_arg (pmul_comm _ _ _ _ hp)).eqTrans ?_
  exact (red_mul h.andE₁ h.andE₂.andE₂ (fits m) c hx (le_refl _)).eqTrans (act_comm h _ _)

#print axioms act_one
#print axioms act_assoc
#print axioms act_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
