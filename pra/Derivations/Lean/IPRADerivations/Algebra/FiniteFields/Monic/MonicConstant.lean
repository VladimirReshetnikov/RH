import IPRADerivations.Algebra.FiniteFields.Monic.MonicNormProduct
import IPRADerivations.Algebra.FiniteFields.Words.NormResidue

/-! # Constant coefficients of full Frobenius orbit polynomials -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H u v g : PTm n}

def constant (p d H u : PTm n) := coef p (encode p d H u) zero

ipra_subst constant [subst_coef,subst_encode]

theorem horner_zero (h : Γ ⊢[PRAAx] valid p d H) (w : PTm n) :
    Γ ⊢[PRAAx] horner p d H w zero d ≐ coef p w zero := by
  have e := Common.pos_of_one_le h.andE₂.andE₁
  have a := coefficient (Γ := Γ) p d H w zero (pred d)
  ipra_rw [e.eqSymm,right_zero h,monus_self] at a using [subst_horner,subst_plus,subst_coef]
  exact a.eqTrans (zero_plus h (lt_of_lt_of_le (coef_lt _ _ _ (pos h)) (le_base_pw h.andE₂.andE₁)))

theorem constant_product (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] constant p d H u ≐ product p d H u zero d :=
  (horner_zero h _).eqSymm.eqTrans (evaluate_product h hu (zero_lt_pw (pos h) d))

theorem constant_norm (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] constant p d H u ≐
      mul p d H (power p d H (opposite p d one) d) (fieldNorm p d H u) :=
  (constant_product h hu).eqTrans (product_zero h hu d)

theorem constant_test (h : Γ ⊢[PRAAx] valid p d H)
    (hu : Γ ⊢[PRAAx] lt u (pw p d)) (hv : Γ ⊢[PRAAx] lt v (pw p d)) :
    Γ ⊢[PRAAx] eqb (constant p d H u) (constant p d H v) ≐
      eqb (fieldNorm p d H u) (fieldNorm p d H v) := by
  refine (Common.congrEqb (constant_norm h hu) (constant_norm h hv)).eqTrans ?_
  exact GcdFiber.eqb_iff
    (.impI (cancel h.wk (sign_unit h.wk d) (power_lt h.wk _ _) (power_lt h.wk _ _) .hyp0))
    (.impI (mul_congr_right _ _ _ _ .hyp0))

theorem constant_residue (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (i j : PTm n) :
    Γ ⊢[PRAAx] eqb (constant p d H (power p d H g i)) (constant p d H (power p d H g j)) ≐
      eqb (rem i (monus p one)) (rem j (monus p one)) :=
  (constant_test h (power_lt h _ _) (power_lt h _ _)).eqTrans (norm_power_test h hg _ _)

#print axioms constant_norm
#print axioms constant_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
