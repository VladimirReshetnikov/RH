import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicPrefix

/-! At the end of the word the next coefficient is zero.
The prefix identity now gives multiplication by X+a, and
iterating it gives the evaluated conjugate product. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a x k w u : PTm n}

theorem value_adjoin (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hw : Γ ⊢[PRAAx] small p d k w) :
    Γ ⊢[PRAAx] value p d H (adjoin p d H a k w) x (succ k) ≐
      mul p d H (value p d H w x k) (plus p d x a) := by
  refine (prefix_adjoin h hx ha hw k).eqTrans ?_
  ipra_rw [append,missing h hw] using [subst_combine]
  unfold combine
  ipra_rw [zero_plus h (bound h _ _),distribute h] using [subst_plus]
  exact congr_plus p d (comm h _ _) (comm h _ _)

theorem minus_eq (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (u : PTm n) :
    Γ ⊢[PRAAx] plus p d x (opposite p d u) ≐ minus p d x u :=
  (group h x zero (pneg p (width d) u)).eqSymm.eqTrans
    (congr_plus p d (plus_zero h hx) (.eqRefl _))

theorem value_orbit (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (u k : PTm n) :
    Γ ⊢[PRAAx] value p d H (orbit p d H u k) x k ≐ product p d H u x k := by
  ipra_induct k using [subst_value,subst_orbit,subst_product]
  · exact (init _ _ _ _ _).eqTrans (empty _ _ _ _ _).eqSymm
  · ipra_step [ih] with [h,hx] using [subst_valid,subst_value,subst_orbit,subst_product]
    ipra_rw [push_factor,extend] using [subst_value]
    refine (value_adjoin h hx (opposite_lt h (power_lt h _ _)) (orbit_small h _ _)).eqTrans ?_
    ipra_rw [ih,minus_eq h hx] using [subst_mul]

#print axioms value_adjoin
#print axioms value_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
