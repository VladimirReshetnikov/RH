import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Foundations.DyadicSize

/-! # What remains after charging a squared dyadic bound

For B ≥ 4, squaring a quantity bounded by 2^d costs at most d
powers of B. If x copies of d fit into N, the unused power of B
raised to x covers x − 1 copies of the original bound. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16200

namespace LeanProofs.IPRA.Foundations.DyadicSize

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_reserve {B C d x N : PTm n} (base : Γ ⊢[PRAAx] le (two+two) B)
    (cap : Γ ⊢[PRAAx] le C (pw two d)) (hx : Γ ⊢[PRAAx] le one x)
    (room : Γ ⊢[PRAAx] le (x*d) N) :
    let R := pw B (monus N d)
    Γ ⊢[PRAAx] le one R ⋏ le (C*C*R) (pw B N) ⋏
      le (pw (pw B N) (pred x)) (pw R x) := by
  intro R
  have hb := le_trans (le_trans Common.one_le_two (le_add_right _ _)) base
  have size : Γ ⊢[PRAAx] le (C*C) (pw B d) :=
    le_trans (Common.mul_le_mul cap cap)
      (le_congr (pw_mul_bases two two d) (.eqRefl _)
        (pw_le_pw d (le_congr (by ipra_ring) (.eqRefl B) base)))
  have step : Γ ⊢[PRAAx] le d N :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right d hx)) room
  have split := eq_add_of_le step
  refine .andI (pw_one_le hb _) (.andI ?_ ?_)
  · exact le_congr (.eqRefl _) (((pw_add B d (monus N d)).eqSymm).eqTrans
      (congrAp2 powF split.eqSymm (.eqRefl B))) (mul_le_mul_right R size)
  have exp : Γ ⊢[PRAAx] le (N*pred x) (monus N d*x) := by
    ipra_le sl room with 𝔞 N*natEq (Common.pos_of_one_le hx) - 𝔞 x*natEq split
  exact le_congr (pw_pow _ _ _).eqSymm (pw_pow _ _ _).eqSymm (pw_le_pw_exp hb exp)

#print axioms square_reserve

end LeanProofs.IPRA.Foundations.DyadicSize
