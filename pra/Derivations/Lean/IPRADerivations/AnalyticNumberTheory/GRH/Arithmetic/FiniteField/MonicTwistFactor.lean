import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicTwist

/-! Adjoining a linear factor commutes with Frobenius if
the constant of the factor is raised to the same power. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a x y w k : PTm n}

theorem combine_power (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hy : Γ ⊢[PRAAx] lt y (pw p d)) :
    Γ ⊢[PRAAx] power p d H (combine p d H a x y) p ≐
      combine p d H (power p d H a p) (power p d H x p) (power p d H y p) :=
  (frobenius_add h hx (bound h a y)).eqTrans
    (congr_plus p d (.eqRefl _) (power_product h ha hy p))

theorem twist_adjoin (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hw : Γ ⊢[PRAAx] small p d k w) :
    Γ ⊢[PRAAx] twist p d H (succ k) (adjoin p d H a k w) ≐
      adjoin p d H (power p d H a p) k (twist p d H k w) := by
  refine Monic.ext h (twist_small h _ _) (adjoin_small h _ _ _) ?_
  ipra_enter [hi] with [h,ha,hw] using [subst_valid,subst_small,subst_adjoin,subst_twist,subst_power]
  refine (twist_at h _ hi).eqTrans (Prf.eqTrans ?_ (adjoin_at h _ _ hi).eqSymm)
  ipra_rw [adjoin_at h _ _ hi,twist_all h hw,twist_slot h hw] using [subst_power,subst_combine]
  exact combine_power h ha (lower_lt h _ _) (slot_lt h _ _)

#print axioms combine_power
#print axioms twist_adjoin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
