import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Extract the unit factor of a weighted coefficient

If the weight clears a factor to p^m, multiply the congruence by
p^(k−m−v) to expose its unit part without dividing in the residue ring. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_weighted_input (p k m v F w fact u A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] le (m+v) k)
    (hfact : Γ ⊢[PRAAx] fact ≐ pw p v * u)
    (hw : Γ ⊢[PRAAx] rem (w*fact) (pw p k) ≐ rem (pw p m) (pw p k)) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F u (coeffScale q F (pw p (monus k m)) (coeffScale q F w A)) ≐
      coeffScale q F (pw p (monus k v)) A := by
  intro q
  have hq := pw_one_le hp k
  let t := monus k (m+v)
  have km : Γ ⊢[PRAAx] monus k m ≐ v+t :=
    Common.monus_of_eq ((eq_add_of_le h).eqTrans (add_assoc _ _ _))
  have kv : Γ ⊢[PRAAx] monus k v ≐ t+m :=
    Common.monus_of_eq ((eq_add_of_le h).eqTrans (by ipra_ring))
  have split : Γ ⊢[PRAAx] u * pw p (monus k m) * w ≐ pw p t * (w*fact) := by
    ipra_rw [(congrAp2 powF km (.eqRefl p)).eqTrans (pw_add _ _ _),hfact]
    ipra_ring
  have clear : Γ ⊢[PRAAx] coeffScale q F (w*fact) A ≐ coeffScale q F (pw p m) A := by
    refine (coeff_scale_rem _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ hq).eqSymm)
    ipra_rw [hw] using [subst_coeffScale]
  refine (scale_mul _ _ _ _ _ hq).eqTrans ((scale_mul _ _ _ _ _ hq).eqTrans ?_)
  ipra_rw [split,(congrAp2 powF kv (.eqRefl p)).eqTrans (pw_add _ _ _)] using [subst_coeffScale]
  exact (scale_mul _ _ _ _ _ hq).eqSymm.eqTrans
    ((scalar_right_congr _ _ _ clear).eqTrans (scale_mul _ _ _ _ _ hq))

theorem coeff_zero_of_unit_scale (q F u j A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (inv : Γ ⊢[PRAAx] rem (j*u) q ≐ one)
    (fix : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hz : Γ ⊢[PRAAx] coeffScale q F u A ≐ coeffZero q F) :
    Γ ⊢[PRAAx] A ≐ coeffZero q F := by
  refine fix.eqSymm.eqTrans ?_
  ipra_rw [inv.eqSymm] using [subst_coeffScale]
  refine (coeff_scale_rem _ _ _ _ hq).eqSymm.eqTrans ((scale_mul _ _ _ _ _ hq).eqSymm.eqTrans ?_)
  exact (scalar_right_congr _ _ _ hz).eqTrans (scalar_zero_vec _ _ _)

#print axioms coeff_weighted_input
#print axioms coeff_zero_of_unit_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
