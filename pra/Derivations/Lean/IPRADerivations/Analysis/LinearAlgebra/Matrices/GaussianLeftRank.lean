import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-! A Gaussian rational matrix with a left inverse has full column rank. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankKernelComparison (rank_le_rank_of_null_inclusion)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRightInverseRank (identityCells)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRightMapRank (rightMap right_map_shape subst_rightMap)
open GaussianRationalRowElimination (shape)
open GaussianRationalTransposeRank (identity_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rank_of_left (A S b N : PTm n) (s : Γ ⊢[PRAAx] shape A b N)
    (h : Γ ⊢[PRAAx] identityCells (rightMap S A N b N) N) :
    Γ ⊢[PRAAx] rank A b N ≐ N := by
  have u := right_map_shape (Γ := Γ) S A N b N
  refine le_antisymm (rank_bound A b N)
    (le_congr (identity_rank _ _ u h) (.eqRefl _) (rank_le_rank_of_null_inclusion _ _ _ _ _ u s ?_))
  ipra_enter [v] using [subst_rightMap]
  exact left_map_preserves_null _ _ _ _ _ _ v

#print axioms rank_of_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
