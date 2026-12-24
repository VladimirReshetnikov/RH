import IPRADerivations.Core.CommonLemmas

/-! # Volume and coordinate bounds for scaling all but two rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTailScale

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {d r X w L U v : PTm n}

theorem dimension (dim : Γ ⊢[PRAAx] d ≐ two*r) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] d ≐ two + two * pred r :=
  dim.eqTrans ((congrMul (.eqRefl two) (Common.pos_of_one_le hr)).eqTrans (by ipra_ring))

theorem weight_budget (dim : Γ ⊢[PRAAx] d ≐ two*r) (hr : Γ ⊢[PRAAx] le one r)
    (cap : Γ ⊢[PRAAx] le w (pw L d)) :
    Γ ⊢[PRAAx] le (pw (pw X r) (two * pred r) * w) (pw (L * pw X (pred r)) d) := by
  have e : Γ ⊢[PRAAx] r * (two * pred r) ≐ pred r * d := by
    refine (congrMul (Common.pos_of_one_le hr) (.eqRefl _)).eqTrans ?_
    refine Prf.eqTrans ?_ (congrMul (.eqRefl _) (dimension dim hr).eqSymm)
    ipra_ring
  have scale := (pw_pow X r _).eqTrans
    ((congrAp2 powF e (.eqRefl X)).eqTrans (pw_pow X (pred r) d).eqSymm)
  exact le_congr ((mul_comm _ _).eqTrans (congrMul scale.eqSymm (.eqRefl w)))
    (pw_mul_bases _ _ _).eqSymm (mul_le_mul_right (pw (pw X (pred r)) d) cap)

theorem tail_cancel (hr : Γ ⊢[PRAAx] le one r) (hx : Γ ⊢[PRAAx] le one X)
    (h : Γ ⊢[PRAAx] le (pw X r * v) (U * pw X (pred r))) :
    Γ ⊢[PRAAx] le (X * v) U := by
  have e := (congrAp2 powF (Common.pos_of_one_le hr) (.eqRefl X)).eqTrans (pw_succ X (pred r))
  exact Common.mul_cancel_le (pw_one_le hx (pred r))
    (le_congr ((congrMul e (.eqRefl v)).eqTrans (mul_assoc _ _ _)) (mul_comm _ _) h)

#print axioms dimension
#print axioms weight_budget
#print axioms tail_cancel

end LeanProofs.IPRA.Analysis.RationalTailScale
