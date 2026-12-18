import IPRADerivations.Combinatorics.FrameMoments.Interpolation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # Effect of a one-dimensional extension on the primary weight

Suppose the zero fiber has size Q^r and each of the Q−1 other fibers
has size L at most Q^r. If the total is again a power of Q, this forces
L to be zero or Q^r. In either case the new weight is 1−L times the
old one. This avoids separate tests for the existence of a lift. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_inj_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q r s L : PTm n}

def liftCount (Q r s L : PTm n) :=
  le L (pw Q r) ⋏ pw Q s ≐ pw Q r + monus Q one * L

ipra_subst liftCount

theorem lift_full (r : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] pw Q (succ r) ≐ pw Q r + monus Q one * pw Q r := by
  refine (pw_succ Q r).eqTrans ((congrMul (.eqRefl _) (eq_add_of_le hQ)).eqTrans ?_)
  ipra_ring

theorem lift_cases (hQ : Γ ⊢[PRAAx] le two Q) (h : Γ ⊢[PRAAx] liftCount Q r s L) :
    Γ ⊢[PRAAx] ((s ≐ r) ⋏ (L ≐ zero)) ⋎ ((s ≐ succ r) ⋏ (L ≐ pw Q r)) := by
  have h1 := le_trans Common.one_le_two hQ
  have pos := Common.pos_of_one_le (Common.one_le_monus_of_lt one Q hQ)
  have e := lift_full r h1
  ipra_cases (lt_or_le r s) as [bigger,smaller] with [hQ,h,h1,pos,e]
  · have a := le_antisymm
      (le_congr h.andE₂.eqSymm e.eqSymm (add_le_add_left _ (mul_le_mul_left _ h.andE₁)))
      (pw_le_pw_exp h1 bigger)
    exact .orI₂ (.andI (pw_inj_exp hQ a) (Common.mul_cancel_eq pos
      (add_left_cancel (h.andE₂.eqSymm.eqTrans (a.eqTrans e)))))
  have a := le_antisymm (pw_le_pw_exp h1 smaller) (le_of_eq_add h.andE₂)
  refine .orI₁ (.andI (pw_inj_exp hQ a) (Common.mul_cancel_eq pos ?_))
  exact add_left_cancel (h.andE₂.eqSymm.eqTrans (a.eqTrans (by ipra_ring)))

theorem product_congr (Q : PTm n) (e : Γ ⊢[PRAAx] s ≐ r) :
    ZT.toZ Γ (alternatingProduct Q s) = ZT.toZ Γ (alternatingProduct Q r) := by
  apply ZT.toZ_eq
  ipra_rw [e] using [ZT.subst_eq,subst_alternatingProduct]
  exact ZT.derive rfl

theorem lift_update (hQ : Γ ⊢[PRAAx] le two Q) (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] liftCount Q r s L) :
    Γ ⊢[PRAAx] ZT.eq (alternatingProduct Q (pred s))
      ((ZT.ofNat one - ZT.ofNat L) * alternatingProduct Q (pred r)) := by
  ipra_cases (lift_cases hQ h) as [same,more] with [hQ,hr]
  · apply ZT.derive
    rw [product_congr Q (congrPred same.andE₁),ZT.toZ_mul,ZT.toZ_sub,
      ZT.toZ_ofNat,ZT.toZ_ofNat,natEq same.andE₂]
    simp
  have e := Common.pos_of_one_le hr
  apply ZT.derive
  rw [product_congr Q (((congrPred more.andE₁).eqTrans (pred_succ _)).eqTrans e),
    product_next _ hQ,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq more.andE₂,
    natEq (congrAp2 powF e.eqSymm (.eqRefl Q))]
  simp

#print axioms lift_cases
#print axioms lift_update

end LeanProofs.IPRA.Combinatorics.FrameMoments
