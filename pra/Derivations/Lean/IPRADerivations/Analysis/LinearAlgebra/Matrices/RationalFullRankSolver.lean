import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalOriginalSpanRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! Compute the coordinates of a rational matrix C in a local basis B.
Solve each transposed column by the original elimination program.
Taking real parts of the Gaussian weights gives rational coordinates,
even though the solver itself works over Gaussian rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup scalarBody scalarData scalar_body_at)
open GaussianRationalOriginalSpanRank (weights original_witness)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalRowSpan (columnData columnBody column_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_equal embed_congr)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup matrix_shape realVector
  combination_lookup combination_embedding membership_real_part membership_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def full (B m : PTm n) := rank (matrix (transpose B m m) m m) m m ≐ m

def column (B C m j : PTm n) :=
  let v := entry (transpose C m m) j
  realVector (weights (matrix (transpose B m m) m m) m m (coefficients v m)) m

def body : PTm 3 :=
  let x := var 2
  entry (column (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 1)) (var 0)

def solve (B C m : PTm n) := table body m m (pairT B (pairT C m))

ipra_subst full
ipra_subst column
ipra_subst solve

theorem solve_at (B C m k j : PTm n) (hk : Γ ⊢[PRAAx] lt k m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (solve B C m) k j ≐ entry (column B C m j) k := by
  refine (table_lookup body m m (pairT B (pairT C m)) k j hk hj).eqTrans ?_
  ipra_eval [body]

theorem coordinates (B C m i j : PTm n) (h : Γ ⊢[PRAAx] full B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell C i j) ≐
      embed (RationalRowSpanGaussianEmbedding.combinationAt (transpose B m m) m (column B C m j) i) := by
  let T := transpose B m m
  let v := entry (transpose C m m) j
  have witness := original_witness (matrix T m m) m m (coefficients v m)
    (matrix_shape T m m) h (coefficients_length v m)
  have mem := membership_real_part T m m _ v witness.andE₂.andE₂.andE₂
  exact (embed_congr (transpose_lookup C m m j i hj hi).eqSymm).eqTrans
    ((embed_equal _ _ (membership_at _ _ _ _ _ i mem hi)).eqTrans
      (embed_congr (combination_lookup _ _ _ _ i hi)))

theorem equation (B C m i j : PTm n) (h : Γ ⊢[PRAAx] full B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell C i j) ≐
      cell (matrixProduct (matrix B m m) (matrix (solve B C m) m m) m) i j := by
  refine (coordinates _ _ _ _ _ h hi hj).eqTrans
    ((combination_embedding _ _ _ _ i hi).eqTrans (Prf.eqTrans ?_ (product_lookup _ _ _ _ _ hi hj).eqSymm))
  apply GaussianRationalFiniteSum.sum_congr_bounded columnBody scalarBody m
    (columnData (matrix (transpose B m m) m m) (coefficients (column B C m j) m) i)
    (scalarData (matrix B m m) (matrix (solve B C m) m m) i j)
  ipra_enter [hk] with [hi,hj] using [subst_transpose,subst_solve,subst_column]
  ipra_scope k sh Δ shifting [B,C,m,i,j]
  have x := (matrix_lookup (solve B' C' m') m' m' k j' hk hj).eqTrans
    ((embed_congr (solve_at B' C' m' k j' hk hj)).eqTrans (coefficient_lookup _ _ _ hk).eqSymm)
  have y := (matrix_lookup (transpose B' m' m') m' m' k i' hk hi).eqTrans
    ((embed_congr (transpose_lookup B' m' m' k i' hk hi)).eqTrans (matrix_lookup B' m' m' i' k hi hk).eqSymm)
  exact (column_body_at _ _ _ _).eqTrans ((qmul_congr x.eqSymm y).eqTrans
    ((qmul_commutative _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

#print axioms equation

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
