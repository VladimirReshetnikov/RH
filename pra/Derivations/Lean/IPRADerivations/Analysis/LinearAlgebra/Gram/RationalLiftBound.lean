import IPRADerivations.Core.CommonLemmas

/-! # Cancelling the common positive factor in the lift estimate -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {J D E j d e δ T : PTm n}

theorem index_bound (hJ : Γ ⊢[PRAAx] le one J) (he : Γ ⊢[PRAAx] le one e)
    (eq : Γ ⊢[PRAAx] pw J two * D * e ≐ pw δ two * E * (pw j two * d))
    (cap : Γ ⊢[PRAAx] le (pw T two * E * pw j two) (pw J two * e)) :
    Γ ⊢[PRAAx] le (pw T two * D) (pw δ two * d) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le hJ two) he)
  have scale := congrMul (.eqRefl (pw T two)) eq
  exact le_congr (Prf.eqTrans (by ipra_ring) (scale.eqSymm.eqTrans (by ipra_ring)))
    (.eqRefl _) (mul_le_mul_right (pw δ two * d) cap)

theorem index_necessary (hδ : Γ ⊢[PRAAx] le one δ) (hd : Γ ⊢[PRAAx] le one d)
    (eq : Γ ⊢[PRAAx] pw J two * D * e ≐ pw δ two * E * (pw j two * d))
    (bound : Γ ⊢[PRAAx] le (pw T two * D) (pw δ two * d)) :
    Γ ⊢[PRAAx] le (pw T two * E * pw j two) (pw J two * e) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le hδ two) hd)
  have scale := congrMul (.eqRefl (pw T two)) eq
  exact le_congr (Prf.eqTrans (by ipra_ring) (scale.eqTrans (by ipra_ring)))
    (.eqRefl _) (mul_le_mul_right (pw J two * e) bound)

#print axioms index_bound
#print axioms index_necessary

end LeanProofs.IPRA.Analysis.RationalMetricGraph
