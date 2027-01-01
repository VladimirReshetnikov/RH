import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionPairing
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-! Move the rows of a rectangular matrix by a finite map.
Precomposing rows with a bounded map commutes with every
right multiplication, including multiplication by the dual
of a frame. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPermutationSum (range_at inverse_at)
open SpreadOrthogonalProjector (projector subst_projector adjoint subst_adjoint adjoint_at dual subst_dual)
open SpreadMatrixTrace (same subst_same row subst_row read chain flip post pre assoc star reverse_product)
open SpreadProjectionPairing (orthogonal of_frame)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

def movedEntry (f : PTm 2) : PTm 3 :=
  cell (fstT (var 2)) (inst2 f (var 0) (sndT (var 2))) (var 1)

def move (f : PTm 2) (A M N z : PTm n) := table (movedEntry f) M N (pairT A z)

ipra_subst move

theorem move_at (f : PTm 2) (A M N z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (move f A M N z) i j ≐ cell A (inst2 f i z) j := by
  refine (table_lookup (movedEntry f) _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [movedEntry,subst_cell,subst_inst2]
  change Γ ⊢[PRAAx] cell A (inst2 f i (sndT (pairT A z))) j ≐ _
  ipra_rw [snd_pair] using [subst_cell,subst_inst2]

theorem move_product (f : PTm 2) (A B M N K z : PTm n)
    (hf : Γ ⊢[PRAAx] boundedRange f M z) :
    Γ ⊢[PRAAx] same (move f (rightMap A B M N K) M K z)
      (rightMap (move f A M N z) B M N K) M K := by
  unfold same row
  ipra_enter [hi,hj] with [hf] using [subst_cell,subst_move,subst_rightMap,subst_boundedRange]
  have h := range_at _ _ _ _ hf hi
  refine (move_at _ _ _ _ _ _ _ hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ h hj).eqTrans
      (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))
  ipra_qsum_congr [ht] with [hi] using [GaussianRationalMatrixFiniteSums.scalarDot,subst_scalarData,subst_move]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (move_at _ _ _ _ _ _ _ hi ht).eqSymm (.eqRefl _)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms move_at
#print axioms move_product

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
