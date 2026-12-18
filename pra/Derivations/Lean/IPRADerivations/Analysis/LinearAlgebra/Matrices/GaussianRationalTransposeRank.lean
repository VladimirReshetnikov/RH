import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRightInverse
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding
import IPRADerivations.Core.LogicTactics

/-! Full computed rank of a square matrix passes to its transpose.
The right inverse of the transpose gives an identity right map.
Its computed rank is full since the returned annihilator for a
deficient rank would have all its coordinates zero. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.GaussianRationalTransposeRank

open_ipra
open GaussianRationalAnnihilatorVector (returned_certificate)
open GaussianRationalRankKernelComparison (rank_eq_of_same_kernel null_iff_of_row_dots rowDotsAgree)
open GaussianRationalRankNullityCriterion (rank rank_bound zero_nonzero_absurd zeroVector)
open GaussianRationalRightInverseRank (identityCells identity_dot subst_identityCells)
open GaussianRationalRightMapRank (rightMap right_map_shape rank_right_map_le)
open GaussianRationalRowElimination (shape nullRows null_at dotBody dotData dot_body_at subst_dotData
  subst_nullRows subst_rowDot)
open GaussianRationalRowIndependence (transpose transpose_lookup transpose_shape subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTransposeRightInverse (transposeRightInverse transpose_right_inverse_identity)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup matrix_shape subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An identity block in the first rows witnesses full column rank. -/
theorem identity_prefix_rank (A b m : PTm n) (ha : Γ ⊢[PRAAx] shape A b m)
    (hm : Γ ⊢[PRAAx] le m b) (h : Γ ⊢[PRAAx] identityCells A m) : Γ ⊢[PRAAx] rank A b m ≐ m := by
  ipra_cases (lt_or_eq_of_le (rank_bound A b m)) as [bad,eq] with [ha,h,hm]
  · have witness := returned_certificate A b m (.andI ha bad)
    refine .botE _ (zero_nonzero_absurd _ _ ?_ witness.andE₂.andE₁)
    have vanishes := witness.andE₂.andE₂
    unfold zeroVector
    ipra_enter [hi] with [h,vanishes,hm] using [subst_identityCells,subst_nullRows]
    exact (identity_dot _ _ _ _ h hi).eqSymm.eqTrans (null_at _ _ _ _ _ vanishes (lt_of_lt_of_le hi hm))
  · exact eq

theorem identity_rank (A m : PTm n) (ha : Γ ⊢[PRAAx] shape A m m)
    (h : Γ ⊢[PRAAx] identityCells A m) : Γ ⊢[PRAAx] rank A m m ≐ m :=
  identity_prefix_rank A m m ha (le_refl _) h

theorem full (A m : PTm n) (ha : Γ ⊢[PRAAx] shape A m m)
    (h : Γ ⊢[PRAAx] rank A m m ≐ m) : Γ ⊢[PRAAx] rank (transpose A m m) m m ≐ m := by
  let B := transpose A m m
  let C := transposeRightInverse A m
  have id := identity_rank (rightMap B C m m m) m (right_map_shape _ _ _ _ _)
    (transpose_right_inverse_identity A m ha h)
  exact le_antisymm (rank_bound B m m) (le_congr id (.eqRefl _)
    (rank_right_map_le B C m m m (transpose_shape A m m)))

theorem embedded_rows (B m v : PTm n) :
    Γ ⊢[PRAAx] rowDotsAgree (matrix (transpose B m m) m m) (transpose (matrix B m m) m m) m m v := by
  unfold rowDotsAgree
  ipra_enter [hi] using [subst_rowDot,subst_matrix,subst_transpose]
  ipra_scope i sh Δ shifting [B,m,v]
  apply GaussianRationalFiniteSum.sum_congr_bounded dotBody dotBody m'
    (dotData (matrix (transpose B' m' m') m' m') v' i) (dotData (transpose (matrix B' m' m') m' m') v' i)
  ipra_enter [hj] with [hi] using [subst_dotData,subst_matrix,subst_transpose]
  ipra_scope j lift Θ shifting [i,B',m',v']
  have e := (matrix_lookup (transpose B'' m'' m'') m'' m'' i' j hi hj).eqTrans
    ((embed_congr (transpose_lookup B'' m'' m'' i' j hi hj)).eqTrans
      ((matrix_lookup B'' m'' m'' j i' hj hi).eqSymm.eqTrans
        (transpose_lookup (matrix B'' m'' m'') m'' m'' i' j hi hj).eqSymm))
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans (dot_body_at _ _ _ _).eqSymm)

theorem embedded (B m : PTm n) (h : Γ ⊢[PRAAx] rank (matrix B m m) m m ≐ m) :
    Γ ⊢[PRAAx] rank (matrix (transpose B m m) m m) m m ≐ m := by
  refine Prf.eqTrans (t := rank (transpose (matrix B m m) m m) m m)
    (rank_eq_of_same_kernel _ _ m m m (matrix_shape _ _ _) (transpose_shape _ _ _) ?_)
    (full _ _ (matrix_shape _ _ _) h)
  refine .allI ?_
  simp only [Syn.shift,subst_matrix,subst_transpose]
  exact null_iff_of_row_dots _ _ _ _ _ (embedded_rows (Syn.shift B) (Syn.shift m) (var 0))

#print axioms identity_prefix_rank
#print axioms full
#print axioms embedded

end LeanProofs.IPRA.Analysis.GaussianRationalTransposeRank
