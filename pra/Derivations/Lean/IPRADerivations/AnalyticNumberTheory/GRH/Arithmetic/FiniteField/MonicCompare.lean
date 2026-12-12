import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicEvaluate

/-! The prime-field word evaluates by the library Horner
recursion to the conjugate product at every field element. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H u x : PTm n}

theorem read_value (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) (x : PTm n)
    {k : PTm n} (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] horner p d H (encode p d H u) x k ≐ value p d H (orbit p d H u d) x k := by
  ipra_induct_upto k (trivial) using [subst_horner,subst_value,subst_encode,subst_orbit]
  · exact (leading _ _ _ _ _).eqTrans (init _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [h,hu,hk] using
      [subst_valid,subst_horner,subst_value,subst_encode,subst_orbit]
    refine (coefficient _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (append _ _ _ _ _ _).eqSymm)
    refine (swap h _ _).eqTrans ?_
    exact congr_plus _ _ (read_encode h hu (le_trans hi hk))
      ((comm h _ _).eqTrans (mul_congr_right _ _ _ _ ih))

theorem evaluate_product (h : Γ ⊢[PRAAx] valid p d H)
    (hu : Γ ⊢[PRAAx] lt u (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] horner p d H (encode p d H u) x d ≐ product p d H u x d :=
  (read_value h hu x (le_refl d)).eqTrans (value_orbit h hx u d)

#print axioms read_value
#print axioms evaluate_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
