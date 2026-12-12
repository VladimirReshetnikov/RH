import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitSum
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Orthogonality

/-! If the least member of the orbit is larger than one,
each row sums to zero at the common exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x : PTm n}

theorem vanishing_row (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] member p d x)
    (miss : Γ ⊢[PRAAx] lt one (least p d H (maximal p d H) x)) (j : PTm n) :
    Γ ⊢[PRAAx] geom p d H (walk p d H (maximal p d H) x j) (exponent p d H) ≐ zero := by
  have a := closed h hx (power_mem h (maximal_mem h) j)
  have b := lt_of_lt_of_le miss (least_le h (maximal_mem h) x j)
  exact geom_vanishes h a.andE₁ (Order.ne_symm (Common.ne_of_lt b)) (common_return h a)

theorem vanishing_rows (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] member p d x)
    (miss : Γ ⊢[PRAAx] lt one (least p d H (maximal p d H) x)) (k : PTm n) :
    Γ ⊢[PRAAx] rectangle p d H (maximal p d H) x (exponent p d H) k ≐ zero := by
  ipra_induct k using [subst_rectangle,subst_maximal,subst_exponent]
  · exact no_rows _ _ _ _ _ _
  · ipra_step [ih] with [h,hx,miss] using
      [subst_valid,subst_member,subst_least,subst_rectangle,subst_maximal,subst_exponent]
    ipra_rw [add_row,ih,vanishing_row h hx miss] using [subst_plus]
    exact plus_zero h (zero_lt_pw (pos h) _)

#print axioms vanishing_row
#print axioms vanishing_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
