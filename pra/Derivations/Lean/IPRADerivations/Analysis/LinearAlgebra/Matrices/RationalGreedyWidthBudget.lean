import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyIndependentBlock

/-! # Accounting for the initial source width

The translated block may consist of only part of the source. A
retained rank fraction of at least one half suffices to charge
the original width in the three-unit translate allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RootFreeGreedyRank (greedyStepCount199 greedyStepCount199_budget)
open GeometricSequenceDecay (one_le_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem original_width (K d s : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] le (K*d) ((K+one)*s)) :
    Γ ⊢[PRAAx] le d (two*s) :=
  Common.mul_cancel_le hk (by ipra_le sl h + 𝔞 s * sl hk)

theorem width_budget (d s v j B D : PTm n)
    (width : Γ ⊢[PRAAx] le d (two*s))
    (cost : Γ ⊢[PRAAx] le (num 199*j*s*D) (num 240*v*B)) :
    Γ ⊢[PRAAx] le (j*d*D) (num 3*v*B) := by
  apply Common.mul_cancel_le (by ipra_le! : Γ ⊢[PRAAx] le one (num 199))
  ipra_le 199 * 𝔞 j * 𝔞 D * sl width + 2 * sl cost + 117 * 𝔞 v * 𝔞 B

theorem original_budget (K d s v B D : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (K*d) ((K+one)*s)) :
    let j := greedyStepCount199 v s B D
    Γ ⊢[PRAAx] le one s ⋏ le (j*d*D) (num 3*v*B) := by
  have hs := one_le_rank _ _ _ _ hk hd h
  exact .andI hs (width_budget _ _ _ _ _ _ (original_width K d s hk h)
    (greedyStepCount199_budget _ _ _ _ hs hD))

#print axioms original_budget

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
