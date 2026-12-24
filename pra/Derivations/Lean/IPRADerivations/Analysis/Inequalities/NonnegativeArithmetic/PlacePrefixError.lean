import IPRADerivations.Core.Header
import IPRADerivations.Core.CommonLemmas

/-! # Height growth and the error budget for a prefix of cells -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PlacePrefixError

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {X A k r D c Q u v z : PTm n}

theorem height_succ (cell : Γ ⊢[PRAAx] le u A)
    (prior : Γ ⊢[PRAAx] le v (c * pw A k)) (prod : Γ ⊢[PRAAx] le z (u * v)) :
    Γ ⊢[PRAAx] le z (c * pw A (succ k)) := by
  refine le_trans prod (le_congr (.eqRefl _) ?_ (Common.mul_le_mul cell prior))
  exact (mul_comm A _).eqTrans ((mul_assoc _ _ _).eqTrans
    (congrMul (.eqRefl c) (pw_succ A k).eqSymm))

/-- The final precision absorbs the scaled multiplication error at every step. -/
theorem error (hx : Γ ⊢[PRAAx] le one X) (ha : Γ ⊢[PRAAx] le one A)
    (hk : Γ ⊢[PRAAx] lt k r)
    (precision : Γ ⊢[PRAAx] le (pw X r * D * c * pw A r) Q)
    (cell : Γ ⊢[PRAAx] le u A) (prior : Γ ⊢[PRAAx] le v (c * pw A k)) :
    Γ ⊢[PRAAx] le (pw X (succ k) * (Q * D * u * v)) (Q * Q) := by
  have cost := le_trans (height_succ cell prior (le_refl _))
    (mul_le_mul_left c (pw_le_pw_exp ha (m := succ k) hk))
  have bound := Common.mul_le_mul (pw_le_pw_exp hx (m := succ k) hk)
    (mul_le_mul_left (Q * D) cost)
  refine le_trans ?_ (mul_le_mul_left Q precision)
  exact le_congr (by ipra_ring) (by ipra_ring) bound

#print axioms height_succ
#print axioms error

end LeanProofs.IPRA.Analysis.PlacePrefixError
