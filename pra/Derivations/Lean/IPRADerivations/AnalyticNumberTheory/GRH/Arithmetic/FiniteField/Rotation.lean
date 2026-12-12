import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.ConjugateShift

/-! Separate the first factor of the conjugate product.
For a full orbit it reappears as the last factor in the
product starting at the p-th power. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H u x : PTm n}

theorem product_head (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (k : PTm n) :
    Γ ⊢[PRAAx] product p d H u x (succ k) ≐
      mul p d H (minus p d x u) (product p d H (power p d H u p) x k) := by
  ipra_induct k using [subst_product,subst_minus,subst_mul,subst_power]
  · refine (extend _ _ _ _ _ _).eqTrans ?_
    ipra_rw [empty,empty,origin h hu] using [subst_mul,subst_minus]
    exact comm h _ _
  · ipra_step [ih] with [h,hu,hx] using
      [subst_valid,subst_product,subst_minus,subst_mul,subst_power]
    refine (extend _ _ _ _ _ _).eqTrans ?_
    ipra_rw [ih,conjugate_next h hu,extend] using [subst_mul,subst_minus]
    exact assoc h (minus_lt h hx hu) (product_lt h _ _ _) (minus_lt h hx (power_lt h _ _))

theorem rotate (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] product p d H (power p d H u p) x d ≐ product p d H u x d := by
  have ret := Common.pos_of_one_le h.andE₂.andE₁
  have c := conjugate_next h hu (pred d)
  ipra_rw [ret.eqSymm] at c using [subst_conjugate]
  have last := c.eqSymm.eqTrans (fixed h hu)
  have a := product_head h hu hx (pred d)
  have b := extend (Γ := Γ) p d H (power p d H u p) x (pred d)
  ipra_rw [ret.eqSymm] at a using [subst_product]
  ipra_rw [ret.eqSymm,last] at b using [subst_product,subst_mul,subst_minus]
  exact b.eqTrans ((comm h _ _).eqTrans a.eqSymm)

#print axioms product_head
#print axioms rotate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
