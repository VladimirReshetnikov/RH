import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorProduct

/-! A finite rank identity for products of rectangular tables. When U = A B and U A = d A, the projection Q onto A satisfies Q U = U and U Q = d Q. Cyclicity computes the trace without spectral theory. -/

set_option autoImplicit false
set_option maxHeartbeats 218000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadPivotCoordinates (frame_shape frame_rank)
open SpreadProjectorSize (onto)
open SpreadMatrixTrace (same assoc pre post flip chain trace_eq tr cyclic)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianScalarDiagonalDeterminant (diagonal_left_action weight_upper subst_diagonal)
open GaussianRationalMatrixFiniteSums (product_lookup)
open SpreadMatrixTrace (diagonal_at dimension ones)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j A U B D M N : PTm n}

theorem compress_trace (hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A M N)
    (h : Γ ⊢[PRAAx] same U (rightMap A B M N M) M M)
    (g : Γ ⊢[PRAAx] same (rightMap U A M M N) (rightMap D A M M N) M N) :
    Γ ⊢[PRAAx] tr U M ≐ tr (rightMap D (onto A M N) M M M) M := by
  let Q := onto A M N
  let T := solver A M N
  have b := presented (Γ := Γ) A M N
  have left := chain (pre Q M h) (chain (preserves B M hA) (flip h))
  have right := chain (pre U M b) (chain (flip (assoc U A T M M N M))
    (chain (post T M g) (chain (assoc D A T M M N M) (pre D M (flip b)))))
  exact (trace_eq left).eqSymm.eqTrans ((cyclic Q U M M).eqTrans (trace_eq right))

def diag (d M : PTm n) := GaussianScalarDiagonalDeterminant.diagonal d M M

ipra_subst diag [subst_diagonal]

theorem scale_cell (d A : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (rightMap (diag d M) A M M M) i j ≐ qmul d (cell A i j) :=
  (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((product_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
      ((diagonal_left_action _ _ _ _ _ _ hi hj).eqTrans
        (qmul_congr (weight_upper _ _ _ hi) (.eqRefl _))))

theorem scale_trace (d A M : PTm n) :
    Γ ⊢[PRAAx] tr (rightMap (diag d M) A M M M) M ≐ qmul d (tr A M) := by
  refine Prf.eqTrans ?_ (sum_multiply SpreadMatrixTrace.diagonal d M A)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_rightMap,subst_diag]
  rw [diagonal_at]
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  rw [diagonal_at]
  exact scale_cell _ _ hi hi

theorem trace_rank (q : PTm n) (hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A M M)
    (h : Γ ⊢[PRAAx] same U (rightMap A B M M M) M M)
    (g : Γ ⊢[PRAAx] same (rightMap U A M M M) (rightMap (diag (naturalPoint q) M) A M M M) M M) :
    Γ ⊢[PRAAx] tr U M ≐ naturalPoint (q * rank A M M) := by
  have projected := dimension _ _ _ (frame_shape A M M) (frame_rank A M M hA)
  exact (compress_trace hA h g).eqTrans ((scale_trace _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) projected).eqTrans (natural_point_mul _ _)))

#print axioms compress_trace
#print axioms scale_cell
#print axioms scale_trace
#print axioms trace_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
