import IPRADerivations.Algebra.FiniteFields.Words.MatrixChart

/-! # Invertibility of the companion except for the polynomial X

If the image of X vanishes, the defining polynomial divides the
irreducible monic X, so the degree is one and the lower word is
zero. In every other case the field inverse acts on the left. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.Annihilator (point point_lt room)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H a : PTm n}

theorem point_zero_only_linear (h : Γ ⊢[PRAAx] valid p d H)
    (hz : Γ ⊢[PRAAx] point p d H ≐ zero) :
    Γ ⊢[PRAAx] d ≐ one ⋏ H ≐ zero := by
  have e := linear h
  exact monic_factor_eq_of_rmod_zero (base h)
    (le_congr (.eqRefl _) e.andE₂.andE₂.andE₂.eqSymm (le_refl one))
    h.andE₂.andE₂.andE₁ e.andE₂.andE₂.andE₁ h.andE₂.andE₁ (fits d)
    (lt_of_le_of_lt h.andE₂.andE₁ (room d)) hz

theorem nonzero_point (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) :
    Γ ⊢[PRAAx] member p d (point p d H) :=
  .andI (point_lt h) (.impI (hn.wk.impE (point_zero_only_linear h.wk .hyp0)))

theorem matrix_left_inverse (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d d d (multiplicationMatrix p d H (back p d H a))
      (multiplicationMatrix p d H a) ≐ PackedRectangle.unit p d :=
  (matrix_commutes h (back_mem h ha).andE₁ ha.andE₁).eqTrans (matrix_right_inverse h ha)

theorem companion_inverse (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d d d (multiplicationMatrix p d H (back p d H (point p d H)))
      (companionMatrix p d H) ≐ PackedRectangle.unit p d :=
  matrix_left_inverse h (nonzero_point h hn)

#print axioms point_zero_only_linear
#print axioms companion_inverse

end LeanProofs.IPRA.Algebra.FiniteFields
