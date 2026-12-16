import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairWitness
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormTransfer

/-! # Change the numerator and denominator of a matrix size bound

Only the ratio between the two variable factors matters. Keep the
common multipliers, even when some of them vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open RationalEnergyComparison (transfer_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H Z m P G v u t W X Y J : PTm n}

theorem rescale_size (pos : Γ ⊢[PRAAx] le one u)
    (cost : Γ ⊢[PRAAx] le (u*X) (v*Y))
    (h : Γ ⊢[PRAAx] sizeTest H Z m P G v t (W*X*J)) :
    Γ ⊢[PRAAx] sizeTest H Z m P G u t (W*Y*J) := by
  have pg := OrderTactics.one_le_of_mul_right
    (le_congr (.eqRefl _) (mul_assoc v P G) h.andE₁)
  refine .andI (le_congr (.eqRefl _) (mul_assoc u P G).eqSymm
    (Common.one_le_mul _ _ pos pg)) ?_
  exact transfer_bound h.andE₁ h.andE₂
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (P*G*t*W*J) cost))

#print axioms rescale_size

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
