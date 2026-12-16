import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenExponent

/-! # Eliminate the degree and volume factors from an open-cell estimate

A/B is the product of the pairing bounds before division by the
discriminant power. Both the loss at the real places and the change
of normalization use at most one quarter of the exponent k f. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B G H d K L b k f t W Z : PTm n}

private theorem combine_fourths {C D R Y : PTm n}
    (hc : Γ ⊢[PRAAx] le one C)
    (ha : Γ ⊢[PRAAx] le (A*C) (B*D*R))
    (hd : Γ ⊢[PRAAx] le (pw (D*W) (num 4)) (Y*pw (C*Z) (num 4)))
    (hr : Γ ⊢[PRAAx] le (pw R (num 4)) Y) :
    Γ ⊢[PRAAx] le (pw (A*W) two) (Y*pw (B*Z) two) := by
  apply Common.le_of_sq_le
  apply Common.mul_cancel_le (pw_one_le hc (num 4))
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (pw_le_pw (num 4) (mul_le_mul_right W ha))) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (pw B (num 4)) (Common.mul_le_mul hd hr))

theorem open_scale
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b)
    (ht : Γ ⊢[PRAAx] le (num 376) t)
    (hk : Γ ⊢[PRAAx] le (num 32000*pw t (num 9)) k)
    (hg : Γ ⊢[PRAAx] le one G) (hl : Γ ⊢[PRAAx] le one L)
    (places : Γ ⊢[PRAAx] le (A*G*pw L two)
      (B*H*pw d two*pw K two*(pw two (k*f)*pw b (lossAt t*f))))
    (volume : Γ ⊢[PRAAx] le (pw (H*pw d two*pw K two*W) (num 4))
      (pw b (k*f)*pw (G*pw L two*Z) (num 4))) :
    Γ ⊢[PRAAx] le (pw (A*W) two) (pw b (k*f)*pw (B*Z) two) :=
  combine_fourths (Common.one_le_mul _ _ hg (pw_one_le hl two))
    (le_congr (by ipra_ring) (by ipra_ring) places) volume (open_loss f ht hk hb)

#print axioms open_scale

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
