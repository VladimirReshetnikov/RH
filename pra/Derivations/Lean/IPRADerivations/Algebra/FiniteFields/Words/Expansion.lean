import IPRADerivations.Algebra.FiniteFields.Annihilators.AnnihilatorDigits
import IPRADerivations.Algebra.FiniteFields.Annihilators.AnnihilatorPowers

/-! # Multiplication in the polynomial basis, one digit at a time

When the next digit of the input is adjoined, its contribution to
the product is that digit times the product with the corresponding
monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.Annihilator (trunc trunc_next subst_trunc point point_step)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H a i j : PTm n}

theorem monomial_lt (h : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] lt (xw p i) (pw p d) :=
  full_lt_width (base h) (zero_lt_pw (pos h) i) hi

theorem monomial_digit (i j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] coef p (xw p i) j ≐ eqb i j :=
  (coef_congr (.eqRefl _) (zero_add _) (.eqRefl _)).eqTrans
    ((mono_coef_eqb (le_trans Common.one_le_two hp) hp).eqTrans (Common.mul_one_right _))

theorem point_monomial (h : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] mul p d H (point p d H) (xw p i) ≐ xw p (succ i) := by
  have e := point_step h (le_refl d) (le_of_lt hi)
  have a := rmod_low (base h) h.andE₂.andE₂.andE₁ (fits d) (monomial_lt h (le_of_lt hi))
  have b := rmod_low (base h) h.andE₂.andE₂.andE₁ (fits d) (monomial_lt h hi)
  ipra_rw [a,b] at e using [subst_mul]
  exact (comm h _ _).eqTrans e.eqSymm

theorem mul_digit_term (x : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] mul p d H a (mul p d H (coef p x i) (xw p i)) ≐
      mul p d H (coef p x i) (mul p d H a (xw p i)) := by
  have hx := lt_of_lt_of_le (coef_lt p x i (pos h)) (le_base_pw h.andE₂.andE₁)
  refine (assoc h ha hx (monomial_lt h hi)).eqSymm.eqTrans ?_
  ipra_rw [comm h a (coef p x i)] using [subst_mul]
  exact assoc h hx ha (monomial_lt h hi)

theorem mul_trunc_next (x : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] coef p (mul p d H a (trunc p x (succ i))) j ≐
      rem (coef p (mul p d H a (trunc p x i)) j +
        rem (coef p x i * coef p (mul p d H a (xw p i)) j) p) p := by
  ipra_rw [(trunc_next h x hi).eqSymm,distribute h,mul_digit_term x h ha hi] using [subst_coef,subst_mul,subst_plus]
  exact (sum_digit h _ _ hj).eqTrans
    (congrAp2 remF (congrAdd (.eqRefl _) (scalar_digit h (coef_lt _ _ _ (pos h)) (bound h _ _) hj))
      (.eqRefl _))

#print axioms point_monomial
#print axioms mul_trunc_next

end LeanProofs.IPRA.Algebra.FiniteFields
