import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramColumnBound

/-! # Positive-definite symmetric Hadamard inequalities and determinant ceilings

Combines the Schur-complement Cholesky certificate from `RationalSymmetricFactorization`
with the per-column Gram Hadamard pipeline from `RationalGramColumnBound` to obtain
rational Hadamard inequalities, Gram determinant bounds, and denominator-cleared integer
ceilings directly from symmetry (`symmetric H m`) and positive pivots (`positivePivots H m`)
along with bounds on matrix diagonal entries.

All public `symmetric_positive_*` theorems hold unconditionally for all `m` (`m = 0` as well
as `m ≥ 1`). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalPositiveDefiniteHadamard

open_ipra
open GaussianPositiveRealArithmetic (sign)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_order)
open GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal (diagonalValue
  diagonal_value_nonnegative weighted_gram_diagonal_value)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram (weightedGram subst_weightedGram)
open RationalArgmin (eq_le rationalEq rationalEq_congr rationalLE reflexive subst_rationalLE)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_nonzero)
open RationalDivision (rationalEq_trans)
open RationalEmbeddedBound (cross_bound)
open RationalGaussianEmbedding (embed embed_eq_iff scalarOne)
open RationalGramCertificate (factored_frame factored_matrix factored_gram_matrix sameCells)
open RationalGramColumnBound (fraction_product_bounded natProd natProd_pos positiveDens ratioBody)
open RationalGramDiagonal (certified)
open RationalGramFrame (framed framed_determinant cell_of_matrix_eq)
open RationalGramHadamard (bound_of_weighted_det)
open RationalOrderLaws (rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant empty_determinant product_zero)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalSymmetricFactorization (pivotWeight positivePivots
  scaledFactor symmetric symmetric_positive_certificate symmetric_positive_nonzero)
open RationalTriangularDeterminant (diagCellBody)
open RowGramColumnHadamard (columnCaps column_weighted_gram_hadamard nonnegCaps nonneg_of_column_caps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sign_of_nonneg {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (natCode zero) a) :
    Γ ⊢[PRAAx] sign a :=
  GaussianRationalL1.nonnegative_of_lower (natCode zero) a (natCode_nonnegative zero) h

/-! ## Cellwise and diagonal identities for factored Gram matrices -/

/-- Read a diagonal value from any weighted Gram representation, including rectangular frames. -/
theorem diagonal_of_gram_code {w : PTm 2} {M A b m x i : PTm n}
    (h : Γ ⊢[PRAAx] matrix M m m ≐ weightedGram w A b m x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell M i i) (diagonalValue w A b x i) :=
  (embed_eq_iff _ _).iffMp
    ((cell_of_matrix_eq h hi hi).eqTrans (weighted_gram_diagonal_value w A b m x i hi))

/-- Each cell `(i, j)` (`i, j < m`) of a factored Gram matrix `Yᵀ H Y` (with
`sameCells H (certified w L m x) m`) embeds to the corresponding cell of the weighted Gram matrix
of the framed matrix `framed (matrix L m m) Y m m = L Y`. -/
theorem factored_gram_cell_eq_weighted_gram (w : PTm 2) (H L Y m x i j : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (gramMatrix H Y m) i j) ≐
      cell (weightedGram w (framed (matrix L m m) Y m m) m m x) i j :=
  cell_of_matrix_eq (factored_gram_matrix w H L Y m x cert) hi hj

/-- Each diagonal entry `i < m` of `gramMatrix H Y m` has the same rational value as
`diagonalValue w (framed (matrix L m m) Y m m) m x i`. -/
theorem factored_gram_diagonal_eq (w : PTm 2) (H L Y m x i : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell (gramMatrix H Y m) i i)
      (diagonalValue w (framed (matrix L m m) Y m m) m x i) :=
  diagonal_of_gram_code (factored_gram_matrix w H L Y m x cert) hi

/-- Each diagonal entry `i < m` of a certified matrix `H` has the same rational value as
`diagonalValue w (matrix L m m) m x i`. -/
theorem factored_self_diagonal_eq (w : PTm 2) (H L m x i : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell H i i) (diagonalValue w (matrix L m m) m x i) :=
  diagonal_of_gram_code (factored_matrix w H L m x cert) hi

/-! ## Diagonal caps on matrix entries and transfer to weighted-Gram column caps -/

/-- Every diagonal entry `cell M i i` (`i < m`) of a rational matrix `M` is bounded above by
the cap `inst2 c i y`. -/
def gramDiagonalCaps (c : PTm 2) (M m y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    rationalLE (cell (Syn.shift M) (var 0) (var 0)) (inst2 c (var 0) (Syn.shift y)))

ipra_subst gramDiagonalCaps [subst_rationalLE, subst_cell, subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem gram_diagonal_cap_at (c : PTm 2) (M m y i : PTm n)
    (h : Γ ⊢[PRAAx] gramDiagonalCaps c M m y) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (cell M i i) (inst2 c i y) := by
  ipra_elim h at i with [hi] using [gramDiagonalCaps, subst_rationalLE, subst_cell, subst_inst2,
    Syn.subst_shift, Syn.shift_subst]

/-- Every matrix `M` satisfies `gramDiagonalCaps diagCellBody M m M`. -/
theorem gram_diagonal_caps_self (M m : PTm n) :
    Γ ⊢[PRAAx] gramDiagonalCaps diagCellBody M m M := by
  unfold gramDiagonalCaps
  ipra_enter [_hi] using [diagCellBody, inst2, subst_cell]
  exact reflexive _

/-- Every diagonal entry `i < m` of `gramMatrix H Y m` (with a certificate for `H`) is
nonnegative both in `rationalLE (natCode zero)` and in `GaussianPositiveRealArithmetic.sign`. -/
theorem factored_gram_diagonal_nonneg (w : PTm 2) (H L Y m x i : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (cell (gramMatrix H Y m) i i) ⋏
      sign (cell (gramMatrix H Y m) i i) := by
  have hEq := factored_gram_diagonal_eq w H L Y m x i cert hi
  have hNN := diagonal_value_nonnegative (Γ := Γ) w (framed (matrix L m m) Y m m) m x i
  have hLe := rationalLE_of_rationalEq_right hEq.eqSymm hNN
  exact .andI hLe (sign_of_nonneg hLe)

/-- Every diagonal entry `i < m` of a certified matrix `H` is nonnegative both in
`rationalLE (natCode zero)` and in `GaussianPositiveRealArithmetic.sign`. -/
theorem factored_self_diagonal_nonneg (w : PTm 2) (H L m x i : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (cell H i i) ⋏ sign (cell H i i) := by
  have hEq := factored_self_diagonal_eq w H L m x i cert hi
  have hNN := diagonal_value_nonnegative (Γ := Γ) w (matrix L m m) m x i
  have hLe := rationalLE_of_rationalEq_right hEq.eqSymm hNN
  exact .andI hLe (sign_of_nonneg hLe)

/-- Diagonal bounds become column norm bounds for any frame of the given metric. -/
theorem column_caps_of_gram_code {w c : PTm 2} {M A b m x y : PTm n}
    (h : Γ ⊢[PRAAx] matrix M m m ≐ weightedGram w A b m x)
    (caps : Γ ⊢[PRAAx] gramDiagonalCaps c M m y) :
    Γ ⊢[PRAAx] columnCaps w c A b m x y := by
  unfold columnCaps
  ipra_enter [hi] with [h,caps] using [subst_matrix, subst_weightedGram, subst_gramDiagonalCaps]
  exact rationalLE_of_rationalEq_left (diagonal_of_gram_code h hi)
    (gram_diagonal_cap_at c _ _ _ _ caps hi)

/-- Matrix diagonal caps on `gramMatrix H Y m` transfer to `columnCaps` on the framed matrix
`framed (matrix L m m) Y m m`. -/
theorem factored_column_caps_of_gram_diagonal (w c : PTm 2) (H L Y m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c (gramMatrix H Y m) m y) :
    Γ ⊢[PRAAx] columnCaps w c (framed (matrix L m m) Y m m) m m x y :=
  column_caps_of_gram_code (factored_gram_matrix w H L Y m x cert) hCaps

/-- Matrix diagonal caps on `gramMatrix H Y m` (for a certified matrix `H`) automatically yield
`nonnegCaps c m y`. -/
theorem factored_gram_nonneg_caps_of_diagonal (w c : PTm 2) (H L Y m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c (gramMatrix H Y m) m y) :
    Γ ⊢[PRAAx] nonnegCaps c m y :=
  nonneg_of_column_caps (factored_column_caps_of_gram_diagonal w c H L Y m x y cert hCaps)

/-- Matrix diagonal caps on a certified matrix `H` transfer to `columnCaps` on `matrix L m m`. -/
theorem factored_self_column_caps_of_diagonal (w c : PTm 2) (H L m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c H m y) :
    Γ ⊢[PRAAx] columnCaps w c (matrix L m m) m m x y :=
  column_caps_of_gram_code (factored_matrix w H L m x cert) hCaps

/-- Matrix diagonal caps on a certified matrix `H` automatically yield `nonnegCaps c m y`. -/
theorem factored_self_nonneg_caps_of_diagonal (w c : PTm 2) (H L m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c H m y) :
    Γ ⊢[PRAAx] nonnegCaps c m y :=
  nonneg_of_column_caps (factored_self_column_caps_of_diagonal w c H L m x y cert hCaps)

/-! ## Factored and positive-definite Hadamard bounds for all dimensions `m` -/

private theorem empty_det_eq_one (A m : PTm n) (hm : Γ ⊢[PRAAx] zero ≐ m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) scalarOne := by
  have hm0 : Γ ⊢[PRAAx] determinant A m ≐ determinant A zero := by
    ipra_congr_app determinant [.eqRefl A, hm.eqSymm]
  exact rationalEq_congr hm0.eqSymm (.eqRefl _) (empty_determinant A)

private theorem empty_prod_eq_one (c : PTm 2) (m y : PTm n) (hm : Γ ⊢[PRAAx] zero ≐ m) :
    Γ ⊢[PRAAx] rationalEq (RationalScalarDeterminantGaussianEmbedding.product c m y) scalarOne := by
  have hm0 : Γ ⊢[PRAAx] RationalScalarDeterminantGaussianEmbedding.product c m y ≐
      RationalScalarDeterminantGaussianEmbedding.product c zero y := by
    ipra_congr (RationalScalarDeterminantGaussianEmbedding.product c (var 0) (var 1) : PTm 2)
      with [hm.eqSymm, .eqRefl y]
  exact rationalEq_trans (RationalDivision.rationalEq_of_eq hm0)
    (RationalDivision.rationalEq_of_eq (product_zero c y))

/-- Per-column bound for a square frame. In dimension zero both products are one. -/
theorem square_frame_hadamard {w c : PTm 2} {M A m x y : PTm n}
    (h : Γ ⊢[PRAAx] embed (determinant M m) ≐ scalarDet (weightedGram w A m m x) m)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (caps : Γ ⊢[PRAAx] columnCaps w c A m m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant M m) ⋏
      rationalLE (determinant M m) (RationalScalarDeterminantGaussianEmbedding.product c m y) := by
  ipra_cases lt_or_eq_of_le (zero_le m) as [pos,empty] with [h,hNN,caps]
  · exact bound_of_weighted_det pos h (column_weighted_gram_hadamard w c A m m x y hNN caps)
  · have d := empty_det_eq_one M m empty
    exact .andI (rationalLE_of_rationalEq_right d.eqSymm (natCode_order zero one (zero_le one)))
      (rationalLE_of_rationalEq_right (empty_prod_eq_one c m y empty).eqSymm (eq_le d))

/-- Hadamard inequality directly for a certified matrix `H` (`0 ≤ det H ≤ ∏ c(i, y)`),
valid for all `m ≥ 0`. -/
theorem factored_self_column_hadamard (w c : PTm 2) (H L m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c (matrix L m m) m m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant H m) ⋏
      rationalLE (determinant H m) (RationalScalarDeterminantGaussianEmbedding.product c m y) :=
  square_frame_hadamard (factored_frame w H L m x cert) hNN hCaps

/-- Factored Gram Hadamard inequality (`0 ≤ det(Yᵀ H Y) ≤ ∏ c(i, y)`), valid for all `m ≥ 0`. -/
theorem factored_gram_column_hadamard (w c : PTm 2) (H L Y m x y : PTm n)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (hNN : Γ ⊢[PRAAx] nonnegCaps c m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w c (framed (matrix L m m) Y m m) m m x y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (RationalScalarDeterminantGaussianEmbedding.product c m y) :=
  square_frame_hadamard
    (framed_determinant w (matrix L m m) H Y m m x (factored_frame w H L m x cert)) hNN hCaps

/-- Schur-complement certificate caps for a symmetric rational matrix with positive pivots:
all diagonal entries of `H` are nonnegative and bound the diagonal entries of the associated
weighted Gram representation `scaledFactor H m`. -/
theorem symmetric_positive_hadamard_caps (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx]
      nonnegCaps diagCellBody m H ⋏
      columnCaps pivotWeight diagCellBody (matrix (scaledFactor H m) m m) m m (pairT H m) H := by
  have cert := symmetric_positive_certificate H m hSym hPos
  have caps := factored_self_column_caps_of_diagonal pivotWeight diagCellBody H (scaledFactor H m)
    m (pairT H m) H cert (gram_diagonal_caps_self H m)
  exact .andI (nonneg_of_column_caps caps) caps

/-- Positive-definite Hadamard inequality with arbitrary matrix-diagonal caps `c`:
if `H` is symmetric with positive pivots and `H_{i, i} ≤ c(i, y)` for `i < m`, then
`0 ≤ det H ≤ ∏_{i < m} c(i, y)`. -/
theorem symmetric_positive_hadamard_with_caps (c : PTm 2) (H m y : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c H m y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant H m) ⋏
      rationalLE (determinant H m) (RationalScalarDeterminantGaussianEmbedding.product c m y) := by
  have cert := symmetric_positive_certificate H m hSym hPos
  have caps := factored_self_column_caps_of_diagonal pivotWeight c H (scaledFactor H m)
    m (pairT H m) y cert hCaps
  exact factored_self_column_hadamard pivotWeight c H (scaledFactor H m) m (pairT H m) y cert
    (nonneg_of_column_caps caps) caps

/-- **Hadamard's inequality for positive-definite symmetric rational matrices**:
if `H` is symmetric (`symmetric H m`) with strictly positive Schur-complement pivots
(`positivePivots H m`), then `0 ≤ det H ≤ ∏_{i < m} H_{i, i}`. -/
theorem symmetric_positive_hadamard (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant H m) ⋏
      rationalLE (determinant H m) (RationalTriangularDeterminant.diagonalProduct H m) :=
  symmetric_positive_hadamard_with_caps diagCellBody H m H hSym hPos (gram_diagonal_caps_self H m)

/-- Gram Hadamard inequality for positive-definite symmetric rational matrices:
if `H` is symmetric with positive pivots and `(Yᵀ H Y)_{i, i} ≤ c(i, y)` for `i < m`, then
`0 ≤ det(Yᵀ H Y) ≤ ∏_{i < m} c(i, y)`. -/
theorem symmetric_positive_gram_hadamard (c : PTm 2) (H Y m y : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps c (gramMatrix H Y m) m y) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (RationalScalarDeterminantGaussianEmbedding.product c m y) := by
  have cert := symmetric_positive_certificate H m hSym hPos
  have caps := factored_column_caps_of_gram_diagonal pivotWeight c H (scaledFactor H m)
    Y m (pairT H m) y cert hCaps
  exact factored_gram_column_hadamard pivotWeight c H (scaledFactor H m) Y m (pairT H m) y cert
    (nonneg_of_column_caps caps) caps

/-- Gram diagonal Hadamard inequality: if `H` is symmetric with positive pivots, then for any `Y`,
`0 ≤ det(Yᵀ H Y) ≤ ∏_{i < m} (Yᵀ H Y)_{i, i}`. -/
theorem symmetric_positive_gram_diagonal_hadamard (H Y m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (determinant (gramMatrix H Y m) m) ⋏
      rationalLE (determinant (gramMatrix H Y m) m)
        (RationalTriangularDeterminant.diagonalProduct (gramMatrix H Y m) m) :=
  symmetric_positive_gram_hadamard diagCellBody H Y m (gramMatrix H Y m) hSym hPos
    (gram_diagonal_caps_self (gramMatrix H Y m) m)

/-- Metric bound for `det(Yᵀ H Y)` when `H` is symmetric with positive pivots and the diagonal
entries of `Yᵀ H Y` are bounded by `a(i, y) / d(i, y)`. -/
theorem symmetric_positive_gram_bounded (a d : PTm 2) (H Y m y : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps (ratioBody a d) (gramMatrix H Y m) m y) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix H Y m) m)) (natProd a m y) (natProd d m y) := by
  have hHad := symmetric_positive_gram_hadamard (ratioBody a d) H Y m y hSym hPos hCaps
  exact fraction_product_bounded (determinant (gramMatrix H Y m) m) a d m y hd hHad.andE₁ hHad.andE₂

/-- Nonvanishing and denominator-cleared integer ceiling for `Q = det(Yᵀ H Y)` from symmetry,
positive pivots, `det Y ≠ 0`, positive-denominator column caps on `Yᵀ H Y`, and a rational product
cross bound `(∏ a) · bot ≤ top · (∏ d)`. -/
theorem symmetric_positive_gram_ceiling (a d : PTm 2) (H Y m y bot top : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps (ratioBody a d) (gramMatrix H Y m) m y)
    (cross : Γ ⊢[PRAAx] le (natProd a m y * bot) (top * natProd d m y)) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ le (zabs (numeratorOf Q) * bot) (top * denominatorOf Q) := by
  intro Q
  have hH := symmetric_positive_nonzero H m hSym hPos
  have hNZ := gram_matrix_nonzero hH hY
  have hBnd := symmetric_positive_gram_bounded a d H Y m y hSym hPos hd hCaps
  exact .andI hNZ (cross_bound Q (natProd a m y) (natProd d m y) bot top
    (natProd_pos d m y hd) hBnd cross)

/-- Nonvanishing and denominator-cleared integer ceiling directly for `Q = det H` from symmetry,
positive pivots, positive-denominator column caps on `H`, and `(∏ a) · bot ≤ top · (∏ d)`. -/
theorem symmetric_positive_ceiling (a d : PTm 2) (H m y bot top : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] gramDiagonalCaps (ratioBody a d) H m y)
    (cross : Γ ⊢[PRAAx] le (natProd a m y * bot) (top * natProd d m y)) :
    let Q := determinant H m
    Γ ⊢[PRAAx] nonzero Q ⋏ le (zabs (numeratorOf Q) * bot) (top * denominatorOf Q) := by
  intro Q
  have hNZ := symmetric_positive_nonzero H m hSym hPos
  have hHad := symmetric_positive_hadamard_with_caps (ratioBody a d) H m y hSym hPos hCaps
  have hBnd := fraction_product_bounded Q a d m y hd hHad.andE₁ hHad.andE₂
  exact .andI hNZ (cross_bound Q (natProd a m y) (natProd d m y) bot top
    (natProd_pos d m y hd) hBnd cross)

#print axioms diagonal_of_gram_code
#print axioms column_caps_of_gram_code
#print axioms square_frame_hadamard
#print axioms factored_gram_cell_eq_weighted_gram
#print axioms factored_gram_diagonal_eq
#print axioms factored_self_diagonal_eq
#print axioms gram_diagonal_cap_at
#print axioms gram_diagonal_caps_self
#print axioms factored_gram_diagonal_nonneg
#print axioms factored_self_diagonal_nonneg
#print axioms factored_column_caps_of_gram_diagonal
#print axioms factored_gram_nonneg_caps_of_diagonal
#print axioms factored_self_column_caps_of_diagonal
#print axioms factored_self_nonneg_caps_of_diagonal
#print axioms factored_self_column_hadamard
#print axioms factored_gram_column_hadamard
#print axioms symmetric_positive_hadamard_caps
#print axioms symmetric_positive_hadamard_with_caps
#print axioms symmetric_positive_hadamard
#print axioms symmetric_positive_gram_hadamard
#print axioms symmetric_positive_gram_diagonal_hadamard
#print axioms symmetric_positive_gram_bounded
#print axioms symmetric_positive_gram_ceiling
#print axioms symmetric_positive_ceiling

end LeanProofs.IPRA.Analysis.RationalPositiveDefiniteHadamard
