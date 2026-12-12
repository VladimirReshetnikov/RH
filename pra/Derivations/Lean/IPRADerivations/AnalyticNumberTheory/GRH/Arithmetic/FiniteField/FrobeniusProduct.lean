import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.FrobeniusAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Rotation

/-! Frobenius preserves the value of the conjugate product
in the sense F(x)^p = F(x^p). This is an identity of field
values before any choice of a coefficient encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x u : PTm n}

theorem restore (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (y : PTm n) :
    Γ ⊢[PRAAx] plus p d (minus p d x y) y ≐ x := by
  refine (group h x (pneg p (width d) y) y).eqTrans ?_
  have a := (swap h (pneg p (width d) y) y).eqTrans (minus_self h y)
  exact (congr_plus p d (.eqRefl x) a).eqTrans (plus_zero h hx)

theorem frobenius_sub (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] power p d H (minus p d x u) p ≐
      minus p d (power p d H x p) (power p d H u p) := by
  have t := frobenius_add h (minus_lt h hx hu) hu
  ipra_rw [restore h hx] at t using [subst_power]
  exact cancel_plus h (power_lt h _ _) (minus_lt h (power_lt h _ _) (power_lt h _ _))
    (t.eqSymm.eqTrans (restore h (power_lt h x p) (power p d H u p)).eqSymm)

theorem power_factors (h : Γ ⊢[PRAAx] valid p d H)
    (hu : Γ ⊢[PRAAx] lt u (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (k : PTm n) :
    Γ ⊢[PRAAx] power p d H (product p d H u x k) p ≐
      product p d H (power p d H u p) (power p d H x p) k := by
  ipra_induct k using [subst_power,subst_product]
  · ipra_rw [empty,empty,one_power h] using [subst_power]
  · ipra_step [ih] with [h,hu,hx] using [subst_valid,subst_product,subst_power]
    ipra_rw [extend,extend] using [subst_power]
    refine (power_product h (product_lt h _ _ _) (minus_lt h hx (power_lt h _ _)) _).eqTrans ?_
    ipra_rw [ih,frobenius_sub h hx (power_lt h _ _),conjugate_power h hu]
      using [subst_mul,subst_minus]

theorem frobenius_product (h : Γ ⊢[PRAAx] valid p d H)
    (hu : Γ ⊢[PRAAx] lt u (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] power p d H (product p d H u x d) p ≐ product p d H u (power p d H x p) d :=
  (power_factors h hu hx d).eqTrans (rotate h hu (power_lt h _ _))

#print axioms frobenius_sub
#print axioms power_factors
#print axioms frobenius_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
