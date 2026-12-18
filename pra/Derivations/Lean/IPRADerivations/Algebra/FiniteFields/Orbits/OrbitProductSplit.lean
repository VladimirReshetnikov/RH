import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalDistinct

/-! # Splitting the product of consecutive Frobenius factors

A complete orbit repeated r times evaluates to the r-th power
of the polynomial of one orbit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H u x e : PTm n}

theorem product_split (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (e k : PTm n) :
    Γ ⊢[PRAAx] product p d H u x (e+k) ≐
      mul p d H (product p d H u x e) (product p d H (conjugate p d H u e) x k) := by
  ipra_induct k using [subst_product,subst_mul,subst_conjugate]
  · ipra_rw [add_zero,empty] using [subst_product,subst_mul]
    exact (right_one h (product_lt h _ _ _)).eqSymm
  · ipra_step [ih] with [h,hu,hx] using [subst_product,subst_mul,subst_conjugate,subst_valid]
    ipra_rw [add_succ,extend,extend,ih,Minimal.compose h hu] using [subst_product,subst_mul,subst_minus]
    exact assoc h (product_lt h _ _ _) (product_lt h _ _ _) (minus_lt h hx (power_lt h _ _))

theorem product_repeat (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (ret : Γ ⊢[PRAAx] conjugate p d H u e ≐ u) (r : PTm n) :
    Γ ⊢[PRAAx] product p d H u x (e*r) ≐ power p d H (product p d H u x e) r := by
  ipra_induct r using [subst_product,subst_power]
  · ipra_rw [mul_zero,empty,initial] using [subst_product]
  · ipra_step [ih] with [h,hu,hx,ret] using [subst_product,subst_power,subst_conjugate,subst_valid]
    ipra_rw [mul_succ,add_comm,product_split h hu hx,ret,ih,advance] using [subst_product,subst_mul]
    exact comm h _ _

#print axioms product_split
#print axioms product_repeat

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
