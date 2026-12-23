import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderTactics

/-! # Products controlled by a common upper bound

The square comparison uses no division by a scale factor. The pair
estimate bounds both repeated copies of a base with overhead and
a pair of overheads repeated over a rectangle. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ProductBounds

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {u a L x b N B J s : PTm n}

theorem mul_le_of_scaled_squares (size : Γ ⊢[PRAAx] le (L*L) (u*x))
    (cap : Γ ⊢[PRAAx] le (u*a*a) x) : Γ ⊢[PRAAx] le (a*L) x := by
  apply Common.le_of_sq_le
  ipra_le 𝔞 (a*a)*sl size + 𝔞 x*sl cap

theorem repeated_pair_le (hx : Γ ⊢[PRAAx] le two x) (half : Γ ⊢[PRAAx] le (two*L) x)
    (left : Γ ⊢[PRAAx] le B s) (right : Γ ⊢[PRAAx] le J s)
    (small : Γ ⊢[PRAAx] le s b) (total : Γ ⊢[PRAAx] le (N*L*s) b) :
    Γ ⊢[PRAAx] le (L*(b+B)) (x*b) ⋏ le (N*L*(B+J)) (x*b) := by
  refine .andI ?_ ?_
  · ipra_le 𝔞 L*sl (le_trans left small) + 𝔞 b*sl half
  ipra_le 𝔞 (N*L)*sl left + 𝔞 (N*L)*sl right + 𝔞 two*sl total + 𝔞 b*sl hx

#print axioms mul_le_of_scaled_squares
#print axioms repeated_pair_le

end LeanProofs.IPRA.Analysis.ProductBounds
