import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualRankImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedSpans
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZeroProduct

/-! # Dimension and inclusion for field block columns

The rational rank equals the number of pivots times the block size.
A full count forces the kernel projection to vanish, so the retraction
computed by the scan already gives a field-linear left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (rank_dimensions rank_of_factor rank_of_fixed fixes_of_equal_rank
  rank_add_of_zero_product zero_of_selected_rank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matEq_of_matSub_zero)
open RationalTensorPower (span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A X C u v w h : PTm n}

theorem count_dimensions (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) :
    Γ ⊢[PRAAx] le (count A u v h) u ⋏ le (count A u v h) v := by
  have r := rank field ha (sym _) (pivots _)
  have b := rank_dimensions A (v*h) (Γ := Γ) (sym (u*h)) (pivots _)
  exact .andI (Common.mul_cancel_le hh (le_congr r (mul_comm u h) b.andE₁))
    (Common.mul_cancel_le hh (le_congr r (mul_comm v h) b.andE₂))

theorem count_of_factor (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hx : Γ ⊢[PRAAx] isBlockAlgMat E a u w h X)
    (fac : Γ ⊢[PRAAx] matEq (matMul A C (u*h) (v*h) (w*h)) X (u*h) (w*h)) :
    Γ ⊢[PRAAx] le (count X u w h) (count A u v h) :=
  Common.mul_cancel_le hh (le_congr (rank field hx (sym _) (pivots _))
    (rank field ha (sym _) (pivots _)) (rank_of_factor (sym _) (pivots _) fac))

theorem count_of_fixed (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hx : Γ ⊢[PRAAx] isBlockAlgMat E a u w h X)
    (fix : Γ ⊢[PRAAx] matEq (matMul (span A (u*h) (v*h)) X (u*h) (u*h) (w*h)) X (u*h) (w*h)) :
    Γ ⊢[PRAAx] le (count X u w h) (count A u v h) :=
  Common.mul_cancel_le hh (le_congr (rank field hx (sym _) (pivots _))
    (rank field ha (sym _) (pivots _)) (rank_of_fixed (sym _) (pivots _) fix))

theorem fixes_of_count_le (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hx : Γ ⊢[PRAAx] isBlockAlgMat E a u w h X)
    (fix : Γ ⊢[PRAAx] matEq (matMul (span A (u*h) (v*h)) X (u*h) (u*h) (w*h)) X (u*h) (w*h))
    (bound : Γ ⊢[PRAAx] le (count A u v h) (count X u w h)) :
    Γ ⊢[PRAAx] matEq (matMul (span X (u*h) (w*h)) A (u*h) (u*h) (v*h)) A (u*h) (v*h) := by
  have back := le_congr (rank field ha (sym _) (pivots _)).eqSymm
    (rank field hx (sym _) (pivots _)).eqSymm (mul_le_mul_left h bound)
  exact fixes_of_equal_rank (sym _) (pivots _) fix
    (le_antisymm (rank_of_fixed (sym _) (pivots _) fix) back)

theorem left_inverse_of_count (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (full : Γ ⊢[PRAAx] count A u v h ≐ v) :
    Γ ⊢[PRAAx] matEq (matMul (fstT (scan A u v h v)) A (v*h) (u*h) (v*h))
      (identityMat (v*h)) (v*h) (v*h) := by
  have r := (rank field ha (sym _) (pivots _)).eqTrans
    ((congrMul (.eqRefl h) full).eqTrans (mul_comm h v))
  have b := rank_add_of_zero_product (sym _) (pivots _) (sym _) (pivots _) (projection_zero field ha)
  have z := le_of_add_le_add_right (le_congr ((congrAdd r (.eqRefl _)).eqTrans (add_comm _ _))
    (zero_add _).eqSymm b)
  exact matEq_symm (matEq_of_matSub_zero
    (zero_of_selected_rank (sym _) (pivots _) (le_antisymm z (zero_le _))))

#print axioms count_dimensions
#print axioms count_of_factor
#print axioms count_of_fixed
#print axioms fixes_of_count_le
#print axioms left_inverse_of_count

end LeanProofs.IPRA.Analysis.RationalBlockRank
