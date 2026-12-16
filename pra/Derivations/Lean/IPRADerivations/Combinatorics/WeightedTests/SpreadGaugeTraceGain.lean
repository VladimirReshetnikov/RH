import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeSplitting

/-! # Cancelling a common trace factor in the two discriminant bounds -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D G F T I J τ σ A B K L z e R δ : PTm n}

theorem trace_gain (it : Γ ⊢[PRAAx] le I σ) (jt : Γ ⊢[PRAAx] le J τ)
    (ht : Γ ⊢[PRAAx] le one τ) (hs : Γ ⊢[PRAAx] le one σ) (hδ : Γ ⊢[PRAAx] le one δ)
    (left : Γ ⊢[PRAAx] splitBound D (δ*G) T z I τ A K)
    (right : Γ ⊢[PRAAx] splitBound D (δ*F) T z J σ B L)
    (pairing : Γ ⊢[PRAAx] le (pw δ two*pw e (num 4)*(K*L)) (pw R (num 4)*(A*B))) :
    Γ ⊢[PRAAx] gain D G F T (e*z) R := by
  unfold gain
  apply Common.mul_cancel_le (pw_one_le hδ two)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ left.andE₁ right.andE₁)
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_left (pw (D*(z*T*(z*T))) two) pairing)) ?_
  exact le_congr (by ipra_ring) (by ipra_pow_eq)
    (mul_le_mul_left (pw R (num 4)) (split_product it jt ht hs left right))

#print axioms trace_gain

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
