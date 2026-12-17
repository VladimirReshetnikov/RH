import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexStacks
import IPRADerivations.Analysis.Polynomials.Products.RationalMixedEvaluation

/-! # Mixed changes on the two polynomial stacks

The same stored polynomial table works on either side of the pairing.
The left coordinate matrix is transposed because it acts on the adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose)
open RationalMixedColumns (mixed_right_dot mixed_left_dot)
open TerminalCrossStack (at_stack at_adjoint)
open TerminalIndexSplit (leftChange rightChange rect)
open TerminalIndexedMatrix (sameRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mixed_right (A B X h k l d : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] rightChange (pad A d h l) (mixed A B X h k l d) (d+d) h l
      (basis (RationalConstantMatrix.padded B k d) k d X l) d := by
  unfold rightChange rect sameRow
  ipra_enter [ht,hi] with [hk]
  refine (right_map_cell _ _ _ _ _ _ _ ht hi).eqTrans
    ((mixed_right_dot _ _ _ _ _ _ _ _ _ _ _ hk ht hi ?_).eqTrans (at_stack false _ _ _ _ _ _ _ ht hi).eqSymm)
  ipra_enter [hj] with [ht]
  exact read_right _ _ _ _ _ _ _ ht hj

theorem mixed_left (A B X h k l d : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] leftChange (pad A d h l) (mixed A B X h k l d) (d+d) h l
      (basis (RationalConstantMatrix.padded (transpose B k k) k d) k d X l) d := by
  unfold leftChange rect sameRow
  ipra_enter [hi,ht] with [hk]
  refine (right_map_cell _ _ _ _ _ _ _ hi ht).eqTrans
    ((mixed_left_dot _ _ _ _ _ _ _ _ _ _ _ hk ht hi ?_).eqTrans (at_adjoint _ _ _ _ _ _ _ hi ht).eqSymm)
  ipra_enter [hj] with [ht]
  exact read_left _ _ _ _ _ _ _ hj ht

#print axioms mixed_right
#print axioms mixed_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
