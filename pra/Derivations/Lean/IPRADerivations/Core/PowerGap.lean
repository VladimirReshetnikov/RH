import IPRADerivations.Core.CommonLemmas

/-! # Bounding an exponent when the bases differ by a factor of two -/

set_option autoImplicit false

namespace LeanProofs.IPRA.PowerGap

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponent_le {B C T m N H h₀ : PTm n}
    (b : Γ ⊢[PRAAx] le one B) (c : Γ ⊢[PRAAx] le one C)
    (f : Γ ⊢[PRAAx] le one h₀) (gap : Γ ⊢[PRAAx] le (two * B * C) T)
    (mn : Γ ⊢[PRAAx] le m N)
    (cmp : Γ ⊢[PRAAx] le (pw T N * h₀) (pw C m * (H * (pw B N * h₀)))) :
    Γ ⊢[PRAAx] le N H := by
  have lower := le_congr ((pw_mul_bases (two * B) C N).eqTrans
    (congrMul (pw_mul_bases two B N) (.eqRefl _))) (.eqRefl _) (pw_le_pw N gap)
  have bound := le_trans (mul_le_mul_right h₀ lower)
    (le_trans cmp (mul_le_mul_right _ (pw_le_pw_exp c mn)))
  have strong : Γ ⊢[PRAAx] le (pw two N) H := by
    apply Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le c N)
      (Common.one_le_mul _ _ (pw_one_le b N) f))
    exact le_congr (by ipra_ring) (by ipra_ring) bound
  refine le_trans ?_ strong
  refine .orE (zero_or_succ N) (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)) ?_
  refine le_congr ?_ (congrAp2 powF Prf.hyp0 (.eqRefl two)).eqSymm
    (le_trans (le_add_left _ _) (pw_bernoulli_unit one (pred N)))
  exact ((congrMul (.eqRefl _) (pw_base_one _)).eqTrans (Common.mul_one_right _)).eqTrans
    Prf.hyp0.eqSymm

#print axioms exponent_le

end LeanProofs.IPRA.PowerGap
