import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceJoint

/-! # Cell ranks sufficient for the two projected image bounds

The joint projection has more rows than the original constraint, but
the number of standard columns has not changed. Thus a cell allowing
one generator per standard column needs no extra image estimate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalIntegralProjection (rank_le)
open RationalMatrixAlgebra (matMul_id_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : MotionPair n} {j f : PTm n}

theorem image_count_le (g X : PTm n) (room : Γ ⊢[PRAAx] le z.blocks j) :
    Γ ⊢[PRAAx] le (z.imageCount g (two*f) X) (two*j*f) := by
  have dim : Γ ⊢[PRAAx] j*(two*f) ≐ two*j*f := by ipra_ring
  exact le_trans (rank_le (matMul_id_right _ _ _))
    (le_congr (.eqRefl _) dim (mul_le_mul_right (two*f) room))

theorem cell_ranks_of_blocks (d : TraceDiagram n) {r : PairRow n}
    (left : Γ ⊢[PRAAx] le z.blocks r.x.cut.rank)
    (right : Γ ⊢[PRAAx] le z.blocks r.y.cut.rank) :
    Γ ⊢[PRAAx] z.cellRanks d r :=
  .andI (image_count_le d.g z.X left) (image_count_le d.g z.Y right)

#print axioms cell_ranks_of_blocks
#print axioms image_count_le

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
