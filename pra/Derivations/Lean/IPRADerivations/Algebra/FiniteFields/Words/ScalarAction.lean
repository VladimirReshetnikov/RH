import IPRADerivations.Algebra.FiniteFields.Words.Constants

/-! The word product with a scalar needs no reduction. Read addition
and the scalar action at any digit below the extension degree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e W i a b : PTm n}

theorem constant_digit (hp : Γ ⊢[PRAAx] le one p) (x : PTm n) :
    Γ ⊢[PRAAx] coef p x zero ≐ rem x p := by
  have eq := coef_trunc (X := x) hp (show Γ ⊢[PRAAx] lt zero one from le_refl _)
  ipra_rw [pw_one_eq] at eq using [subst_coef]
  exact eq.eqSymm.eqTrans (coef_const_zero hp (rem_lt _ _ hp))

theorem sum_digit (h : Γ ⊢[PRAAx] valid p e W) (a b : PTm n) (hi : Γ ⊢[PRAAx] lt i e) :
    Γ ⊢[PRAAx] coef p (plus p e a b) i ≐ rem (coef p a i + coef p b i) p :=
  padd_coef _ _ _ _ (pos h) (lt_of_lt_of_le hi (fits e))

theorem scalar_action (h : Γ ⊢[PRAAx] valid p e W) (ha : Γ ⊢[PRAAx] lt a p)
    (hb : Γ ⊢[PRAAx] lt b (pw p e)) :
    Γ ⊢[PRAAx] mul p e W a b ≐ psmul p (width e) a b :=
  (rmod_congr_arg (pmul_const (pos h) ha)).eqTrans
    (rmod_low (base h) h.andE₂.andE₂.andE₁ (fits e) (psmul_low (pos h) hb (fits e)))

theorem scalar_digit (h : Γ ⊢[PRAAx] valid p e W) (ha : Γ ⊢[PRAAx] lt a p)
    (hb : Γ ⊢[PRAAx] lt b (pw p e)) (hi : Γ ⊢[PRAAx] lt i e) :
    Γ ⊢[PRAAx] coef p (mul p e W a b) i ≐ rem (a * coef p b i) p :=
  (coef_congr (.eqRefl _) (scalar_action h ha hb) (.eqRefl _)).eqTrans
    (psmul_coef _ _ _ _ (pos h) (lt_of_lt_of_le hi (fits e)))

#print axioms constant_digit
#print axioms sum_digit
#print axioms scalar_action
#print axioms scalar_digit

end LeanProofs.IPRA.Algebra.FiniteFields
