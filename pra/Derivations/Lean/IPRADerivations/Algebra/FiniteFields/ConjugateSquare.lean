import IPRADerivations.Algebra.FiniteFields.Words.PrimeField
import IPRADerivations.Algebra.FiniteFields.Words.Orders

/-! If a nonscalar element has scalar square, its Frobenius image is its
additive inverse. The argument works in any degree. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H a b : PTm n}

theorem opposite_of_equal_squares (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (sq : Γ ⊢[PRAAx] mul p d H a a ≐ mul p d H b b)
    (ne : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] plus p d a b ≐ zero := by
  ipra_cases (eq_or_ne (plus p d a b) zero) as [z,nz] with [h,ha,hb,sq,ne]
  · exact z
  refine .botE _ (ne.impE (WordField.cancel h (.andI (plus_lt h ha hb) nz) ha hb ?_))
  refine (comm h _ a).eqTrans (Prf.eqTrans ?_ (comm h _ b).eqSymm)
  refine (distribute h a a b).eqTrans (Prf.eqTrans ?_ (distribute h b a b).eqSymm)
  ipra_rw [sq,comm h a b] using [subst_plus]
  exact swap h _ _

theorem conjugate_of_scalar_square (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (ns : Γ ⊢[PRAAx] le p a)
    (sq : Γ ⊢[PRAAx] lt (mul p d H a a) p) :
    Γ ⊢[PRAAx] plus p d a (power p d H a p) ≐ zero := by
  refine opposite_of_equal_squares h ha (power_lt h a p)
    ((scalar_fixed h sq).eqSymm.eqTrans (power_product h ha ha p)) ?_
  ipra_enter [fixed] with [h,ha,ns] using [neg]
  exact lt_irrefl _ _ (lt_of_lt_of_le (constant_of_fixed h ha fixed.eqSymm) ns)

#print axioms opposite_of_equal_squares
#print axioms conjugate_of_scalar_square

end LeanProofs.IPRA.Algebra.FiniteFields
