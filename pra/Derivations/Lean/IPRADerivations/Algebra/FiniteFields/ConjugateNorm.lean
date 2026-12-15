import IPRADerivations.Algebra.FiniteFields.ConjugateSquare
import IPRADerivations.Algebra.FiniteFields.Words.FrobeniusAdd

/-! Multiplying a scalar plus a trace-zero term by its conjugate. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x y z : PTm n}

theorem difference_of_squares (h : Γ ⊢[PRAAx] valid p d H)
    (opposite : Γ ⊢[PRAAx] plus p d y z ≐ zero) (x : PTm n) :
    Γ ⊢[PRAAx] plus p d (mul p d H (plus p d x y) (plus p d x z)) (mul p d H y y) ≐
      mul p d H x x := by
  have cancel (a b : PTm n) :
      Γ ⊢[PRAAx] plus p d (plus p d (mul p d H a b) (mul p d H a z)) (mul p d H a y) ≐
        mul p d H a b := by
    refine (group h _ _ _).eqTrans ?_
    ipra_rw [← distribute h a z y,swap h z y,opposite,right_zero h] using [subst_plus,subst_mul]
    exact plus_zero h (bound h _ _)
  ipra_rw [comm h _ (plus p d x z),distribute h,comm h _ x,comm h _ y,
    distribute h x x z,distribute h y x z] using [subst_plus,subst_mul]
  refine (group h _ _ _).eqTrans ?_
  ipra_rw [cancel y x,comm h y x] using [subst_plus]
  exact cancel x x

theorem norm_identity (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x p) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (ns : Γ ⊢[PRAAx] le p y) (sq : Γ ⊢[PRAAx] lt (mul p d H y y) p) :
    Γ ⊢[PRAAx] plus p d (power p d H (plus p d x y) (succ p)) (mul p d H y y) ≐
      rem (x*x) p := by
  have opp := conjugate_of_scalar_square h hy ns sq
  have xb := lt_of_lt_of_le hx (le_base_pw h.andE₂.andE₁)
  ipra_rw [advance,comm h,frobenius_add h xb hy,scalar_fixed h hx] using [subst_plus,subst_mul,subst_power]
  exact (difference_of_squares h opp x).eqTrans (scalar_product h hx hx)

#print axioms difference_of_squares
#print axioms norm_identity

end LeanProofs.IPRA.Algebra.FiniteFields
