import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramPullback
import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-!
# Trace, orthogonal projectors and metric adjoints of rational matrices

For a matrix `A` of size `M × N`, the adjoint for metrics `G₁` and `G₂` is
`A* = G₂⁻¹ Aᵀ G₁`. The proof of `hsNormSq_nonneg` establishes that
`tr(A* A) ≥ 0` when both metrics are symmetric with positive Schur pivots.
Taking the same metric on both sides gives the square adjoint laws.
For a self-adjoint matrix this also proves `0 ≤ tr(A²)`.

The projection arguments use the Gram matrix `K = Vᵀ G V`. When `K` is
invertible the projector `P = V K⁻¹ Vᵀ G` fixes `V`. For any rectangular
`A`, `metricGram_pythagoras` splits `Aᵀ G A` into the contributions from
`P A` and `(I - P) A`. A single column gives the quadratic form identity.

The rectangular adjoints and Hilbert–Schmidt lemmas live in the
`RationalMetricTraceInequalities` namespace. The remaining results,
including matrix subtraction, transpose linearity and rectangular trace
cyclicity, live in `RationalMatrixTraceAndProjectors`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Order (zero_lt_one)
open LeanProofs.IPRA (one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode add_monotone)
open RationalAlgebra (add_congr multiply_congr negative_congr multiply_commutative multiply_negative)
open RationalArgmin (rationalLE rationalEq reflexive)
open RationalArithmetic (add multiply negative recode multiply_guard negative_guard subst_add
  subst_multiply subst_negative)
open RationalBlockTriangular
  (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg matNeg_at matNeg_congr_matEq matAdd subst_matAdd
   matAdd_at matAdd_congr_matEq matAdd_zero_left)
open RationalDivision (subtract subst_subtract rationalEq_of_eq rationalEq_symm rationalEq_trans
  rationalEq_recode recode_eq_of_rationalEq rationalEq_negative_congr add_zero_right multiply_zero_left
  multiply_one_left multiply_one_right positive positive_nonzero)
open RationalFiniteFubini (row column rowFirst columnFirst rowSumBody columnSumBody
  row_sum_at column_sum_at)
open RationalFiniteSum (sum subst_sum term sum_ext sum_well_formed termwiseEq)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalGramDiagonal (metric weightList subst_metric subst_weightList)
open RationalLocalExceptional (matNeg_eq_scaleMat)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalMatrixAlgebra
  (identityMat subst_identityMat identityMat_diag matMul_diag_left matEq matEq_refl matEq_at matEq_symm
   matEq_trans subst_matEq matMul subst_matMul matMul_cell matMul_term matMul_cell_eq_sum matEq_matMul
   matMul_congr_left matMul_congr_right matMul_assoc)
open RationalNonnegativeFiniteSums (sum_nonnegative product_nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalNormalForm (normalize_well_formed normalize_fixed_point wellFormed)
open RationalPositiveDefiniteInverse (weight_at_positive ratInv subst_ratInv ratInv_mul_right
  ratInv_mul_left ratInv_symmetric metric_eq_diagMat symmetric_to_matEq_transpose sq_nonneg
  positive_nonneg positive_reciprocal rationalLE_of_rationalEq rationalLE_of_rationalEq_right
  bilinearForm subst_bilinearForm quadForm subst_quadForm bilinearForm_stdBasisVec quadForm_nonneg
  stdBasisVec subst_stdBasisVec)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSumAdditivity (addedBody sum_additive)
open RationalSumConstants (constantBody term_constant sum_constant)
open RationalSumLinearity (scaledBody sum_homogeneous)
open RationalSymmetricFactorization (symmetric positivePivots scaledFactor subst_scaledFactor
  pivotWeight symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMatrixTraceAndProjectors

private theorem scalarZero_wellFormed : Γ ⊢[PRAAx] wellFormed (scalarZero : PTm n) :=
  normalize_well_formed (ZT.ofNat zero) one (le_refl one)

private theorem scalarOne_wellFormed : Γ ⊢[PRAAx] wellFormed (scalarOne : PTm n) :=
  normalize_well_formed (ZT.ofNat one) one (le_refl one)

private theorem natCode_wellFormed (k : PTm n) : Γ ⊢[PRAAx] wellFormed (natCode k) :=
  normalize_well_formed (ZT.ofNat k) one (le_refl one)

private theorem eq_of_rationalEq_wellFormed {a b : PTm n}
    (ha : Γ ⊢[PRAAx] wellFormed a) (hb : Γ ⊢[PRAAx] wellFormed b)
    (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] a ≐ b :=
  (normalize_fixed_point a ha).eqSymm.eqTrans
    ((recode_eq_of_rationalEq h).eqTrans (normalize_fixed_point b hb))

private theorem neg_scalarOne_mul (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (negative scalarOne) x) (negative x) := by
  have h1 : Γ ⊢[PRAAx] multiply (negative scalarOne) x ≐ negative (recode x) :=
    (multiply_commutative (negative scalarOne) x).eqTrans
      ((multiply_negative x scalarOne).eqTrans (negative_congr (multiply_one_right x)))
  have h2 : Γ ⊢[PRAAx] rationalEq (negative (recode x)) (negative x) :=
    rationalEq_negative_congr (rationalEq_recode x)
  exact rationalEq_trans (rationalEq_of_eq h1) h2

/-! ## Section 1: Matrix Subtraction and Transpose Linearity -/

theorem matSub_congr {A A' B B' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] matSub A B M N ≐ matSub A' B' M' N' := by
  ipra_congr_app matSub [hA, hB, hM, hN]

theorem matSub_at (A B M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matSub A B M N) i j ≐ subtract (cell A i j) (cell B i j) := by
  have hA : Γ ⊢[PRAAx] cell (matAdd A (matNeg B M N) M N) i j ≐
      add (cell A i j) (cell (matNeg B M N) i j) :=
    matAdd_at A (matNeg B M N) M N i j hi hj
  have hB : Γ ⊢[PRAAx] cell (matNeg B M N) i j ≐ negative (cell B i j) :=
    matNeg_at B M N i j hi hj
  exact hA.eqTrans (add_congr (.eqRefl (cell A i j)) hB)

theorem matSub_congr_matEq {A A' B B' M N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M N) (hB : Γ ⊢[PRAAx] matEq B B' M N) :
    Γ ⊢[PRAAx] matEq (matSub A B M N) (matSub A' B' M N) M N :=
  matAdd_congr_matEq hA (matNeg_congr_matEq hB)

theorem matSub_zero_right (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A (zeroMat M N) M N) A M N := by
  ipra_mat_expr

theorem matSub_zero_left (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (zeroMat M N) A M N) (matNeg A M N) M N := by
  ipra_mat_expr

theorem matSub_self (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A A M N) (zeroMat M N) M N := by
  ipra_mat_expr

theorem scaleMat_sub (s A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (matSub A B M N) M N)
      (matSub (scaleMat s A M N) (scaleMat s B M N) M N) M N := by
  ipra_mat_expr

theorem matSub_sub_cancel (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A (matSub A B M N) M N) B M N := by
  ipra_mat_expr

theorem matSub_common_right (A B C m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matSub A C m k) (matSub B C m k) m k) (matSub A B m k) m k := by
  ipra_mat_expr

theorem matSub_anti (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub B A M N) (matNeg (matSub A B M N) M N) M N := by
  ipra_mat_expr

theorem matAdd_exchange (A B C D m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B m k) (matAdd C D m k) m k)
      (matAdd (matAdd A C m k) (matAdd B D m k) m k) m k := by
  ipra_mat_expr

theorem matSub_add_cancel (A B m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd A B m k) B m k) A m k := by
  ipra_mat_expr

/-- Remove a known summand, allowing an equivalent representative of that summand. -/
theorem matSub_eq_of_add {X Y A B m k : PTm n}
    (sum : Γ ⊢[PRAAx] matEq X (matAdd A B m k) m k) (h : Γ ⊢[PRAAx] matEq Y B m k) :
    Γ ⊢[PRAAx] matEq (matSub X Y m k) A m k :=
  matEq_trans (matSub_congr_matEq sum h) (matSub_add_cancel A B m k)

theorem matAdd_cancel_right {A B S m k : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matAdd A S m k) (matAdd B S m k) m k) :
    Γ ⊢[PRAAx] matEq A B m k :=
  matEq_trans (matEq_symm (matSub_add_cancel A S m k)) (matSub_eq_of_add h (matEq_refl S m k))

theorem matAdd_sub_cancel (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matSub A B M N) B M N) A M N := by
  ipra_mat_expr

theorem matEq_of_matSub_zero {A B b m : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matSub A B b m) (zeroMat b m) b m) :
    Γ ⊢[PRAAx] matEq A B b m :=
  ipra_chain matEq_trans [
    matEq_symm (matAdd_sub_cancel A B b m),
    matAdd_congr_matEq h (matEq_refl B b m), matAdd_zero_left B b m]

theorem matMul_sub_left (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matSub A B M K) C M K N)
      (matSub (matMul A C M K N) (matMul B C M K N) M N) M N := by
  ipra_mat_expr

theorem matMul_sub_right (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matSub B C K N) M K N)
      (matSub (matMul A B M K N) (matMul A C M K N) M N) M N := by
  ipra_mat_expr

export RationalMatrixDistributivity (transpose_matAdd transpose_matNeg)

theorem transpose_matSub (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matSub A B M N) M N)
      (matSub (transpose A M N) (transpose B M N) N M) N M := by
  ipra_mat_expr

theorem transpose_scaleMat (s A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (scaleMat s A M N) M N)
      (scaleMat s (transpose A M N) N M) N M := by
  ipra_mat_expr

/-! ## Section 2: Rational Matrix Trace (`matTrace`) and Rectangular Cyclicity -/

/-- Term body reading diagonal entry `(var 0, var 0)` of matrix `(var 1)`. -/
def diagSumBody : PTm 2 := cell (var 1) (var 0) (var 0)

@[simp] theorem inst2_diagSumBody (k A : PTm n) :
    inst2 diagSumBody k A = cell A k k := by
  simp only [diagSumBody, inst2, subst_cell, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Trace `tr(A) = ∑_{i < m} A_{i, i}` of an `m × m` rational matrix `A`. -/
def matTrace (A m : PTm n) : PTm n := sum diagSumBody m A

ipra_subst matTrace [subst_sum]

theorem matTrace_congr {A A' m m' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] matTrace A m ≐ matTrace A' m' := by
  ipra_congr_app matTrace [hA, hm]

theorem matTrace_well_formed (A m : PTm n) :
    Γ ⊢[PRAAx] wellFormed (matTrace A m) :=
  sum_well_formed diagSumBody m A

/-- Sum a different presentation of the diagonal entries. -/
theorem matTrace_eq_sum (A m : PTm n) (f : PTm 2) (x : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      term f (var 0) (Syn.shift x) ≐ cell (Syn.shift A) (var 0) (var 0))) :
    Γ ⊢[PRAAx] matTrace A m ≐ sum f m x := by
  refine sum_ext diagSumBody f m A x ?_
  unfold termwiseEq
  ipra_enter [hi]
  rw [term, inst2_diagSumBody]
  exact rationalEq_of_eq (rows.allOpen.wk.impE hi).eqSymm

theorem matTrace_congr_matEq {A B m : PTm n} (hAB : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] matTrace A m ≐ matTrace B m := by
  refine sum_ext diagSumBody diagSumBody m A B ?_
  unfold termwiseEq
  ipra_enter [hi] with [hAB] using [subst_matEq]
  simp only [term, inst2_diagSumBody]
  exact matEq_at hAB hi hi

theorem matTrace_zero (m : PTm n) :
    Γ ⊢[PRAAx] matTrace (zeroMat m m) m ≐ scalarZero := by
  refine (matTrace_eq_sum (zeroMat m m) m constantBody scalarZero ?_).eqTrans
    ((sum_constant m scalarZero scalarZero_wellFormed).eqTrans (multiply_zero_left _))
  ipra_enter [hi] using [subst_zeroMat, subst_scalarZero]
  rw [term_constant]
  exact (zeroMat_at _ _ _ _ hi hi).eqSymm

theorem matTrace_id (m : PTm n) :
    Γ ⊢[PRAAx] matTrace (identityMat m) m ≐ natCode m := by
  refine (matTrace_eq_sum (identityMat m) m constantBody scalarOne ?_).eqTrans
    ((sum_constant m scalarOne scalarOne_wellFormed).eqTrans
      ((multiply_one_left _).eqTrans (normalize_fixed_point (natCode m) (natCode_wellFormed m))))
  ipra_enter [hi] using [subst_identityMat, subst_scalarOne]
  rw [term_constant]
  exact (identityMat_diag _ _ _ hi hi (.eqRefl _)).eqSymm

theorem matTrace_add (A B m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matAdd A B m m) m ≐ add (matTrace A m) (matTrace B m) := by
  refine (matTrace_eq_sum (matAdd A B m m) m (addedBody diagSumBody diagSumBody) (pairT A B)
    ?_).eqTrans (sum_additive diagSumBody diagSumBody m A B)
  ipra_enter [hi] using [subst_pairT, subst_matAdd]
  ipra_scope i _ Δ shifting [A, B, m]
  have row := RationalSumAdditivity.added_term (Γ := Δ) diagSumBody diagSumBody i A' B'
  simp only [term, inst2_diagSumBody] at row
  exact row.eqTrans (matAdd_at A' B' m' m' i i hi hi).eqSymm

theorem matTrace_scale (s A m : PTm n) :
    Γ ⊢[PRAAx] matTrace (scaleMat s A m m) m ≐ multiply s (matTrace A m) := by
  refine (matTrace_eq_sum (scaleMat s A m m) m (scaledBody diagSumBody) (pairT s A)
    ?_).eqTrans (sum_homogeneous diagSumBody m s A)
  ipra_enter [hi] using [subst_pairT, subst_scaleMat]
  ipra_scope i _ Δ shifting [s, A, m]
  have row := RationalSumLinearity.scaled_term (Γ := Δ) diagSumBody i s' A'
  simp only [term, inst2_diagSumBody] at row
  exact row.eqTrans (scaleMat_at s' A' m' m' i i hi hi).eqSymm

theorem matTrace_neg (A m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matNeg A m m) m ≐ negative (matTrace A m) := by
  have h1 : Γ ⊢[PRAAx] matTrace (matNeg A m m) m ≐
      matTrace (scaleMat (negative scalarOne) A m m) m :=
    matTrace_congr_matEq (matNeg_eq_scaleMat A m m)
  have h2 : Γ ⊢[PRAAx] matTrace (scaleMat (negative scalarOne) A m m) m ≐
      multiply (negative scalarOne) (matTrace A m) :=
    matTrace_scale (negative scalarOne) A m
  have h3 : Γ ⊢[PRAAx] multiply (negative scalarOne) (matTrace A m) ≐ negative (matTrace A m) :=
    eq_of_rationalEq_wellFormed (multiply_guard _ _) (negative_guard _)
      (neg_scalarOne_mul (matTrace A m))
  exact h1.eqTrans (h2.eqTrans h3)

theorem matTrace_sub (A B m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matSub A B m m) m ≐ subtract (matTrace A m) (matTrace B m) := by
  have h1 : Γ ⊢[PRAAx] matTrace (matSub A B m m) m ≐
      add (matTrace A m) (matTrace (matNeg B m m) m) :=
    matTrace_add A (matNeg B m m) m
  exact h1.eqTrans (add_congr (.eqRefl _) (matTrace_neg B m))

theorem matTrace_transpose (A m : PTm n) :
    Γ ⊢[PRAAx] matTrace (transpose A m m) m ≐ matTrace A m := by
  refine matTrace_eq_sum (transpose A m m) m diagSumBody A ?_
  ipra_enter [hi] using [subst_transpose]
  rw [term, inst2_diagSumBody]
  exact (transpose_lookup _ _ _ _ _ hi hi).eqSymm

private def mulTraceTripleBody : PTm 3 :=
  multiply (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 1) (var 0))

private theorem row_mulTrace_eq_cell (A B M N i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] row mulTraceTripleBody i N (pairT A B) ≐ cell (matMul A B M N M) i i := by
  refine Prf.eqSymm (matMul_cell_eq_sum (GaussianRationalFubini.rowBody mulTraceTripleBody)
    (pairT i (pairT A B)) hi hi ?_)
  ipra_enter [_hj] using [subst_pairT, subst_cell, subst_multiply, subst_inst2]
  ipra_eval [mulTraceTripleBody, subst_multiply, subst_cell]

private theorem column_mulTrace_eq_cell (A B M N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] column mulTraceTripleBody j M (pairT A B) ≐ cell (matMul B A N M N) j j := by
  refine Prf.eqSymm (matMul_cell_eq_sum (GaussianRationalFubini.columnBody mulTraceTripleBody)
    (pairT j (pairT A B)) hj hj ?_)
  ipra_enter [_hi] using [subst_pairT, subst_cell, subst_multiply, subst_inst2]
  refine Prf.eqTrans ?_ (multiply_commutative _ _)
  ipra_eval [mulTraceTripleBody, subst_multiply, subst_cell]

/-- Summing `Aᵢⱼ Bⱼᵢ` by rows or by columns proves rectangular trace cyclicity. -/
theorem matTrace_mul_cyclic (A B M N : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul A B M N M) M ≐ matTrace (matMul B A N M N) N := by
  have hRow : Γ ⊢[PRAAx] matTrace (matMul A B M N M) M ≐
      rowFirst mulTraceTripleBody M N (pairT A B) := by
    refine matTrace_eq_sum _ _ (rowSumBody mulTraceTripleBody) (pairT N (pairT A B)) ?_
    ipra_enter [hi] using [subst_pairT, subst_matMul]
    ipra_scope i _ _ shifting [A, B, M, N]
    exact (row_sum_at mulTraceTripleBody i N' (pairT A' B')).eqTrans
      (row_mulTrace_eq_cell A' B' M' N' i hi)
  have hCol : Γ ⊢[PRAAx] matTrace (matMul B A N M N) N ≐
      columnFirst mulTraceTripleBody M N (pairT A B) := by
    refine matTrace_eq_sum _ _ (columnSumBody mulTraceTripleBody) (pairT M (pairT A B)) ?_
    ipra_enter [hj] using [subst_pairT, subst_matMul]
    ipra_scope j _ _ shifting [A, B, M, N]
    exact (column_sum_at mulTraceTripleBody j M' (pairT A' B')).eqTrans
      (column_mulTrace_eq_cell A' B' M' N' j hj)
  exact hRow.eqTrans ((RationalFiniteFubini.fubini mulTraceTripleBody M N (pairT A B)).eqTrans hCol.eqSymm)

/-- A diagonal Gram entry is a sum of rational squares. -/
theorem gram_diagonal_nonneg (V m r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalLE scalarZero (cell (matMul (transpose V m r) V r m r) j j) := by
  refine rationalLE_of_rationalEq_right
    (rationalEq_of_eq (matMul_cell (transpose V m r) V r m r j j hj hj).eqSymm) ?_
  unfold RationalRowSpanGaussianEmbedding.combinationAt
  apply sum_nonnegative
  unfold nonnegativeRows
  ipra_enter [hi] with [hj] using [GaussianRationalRowSpan.subst_columnData, subst_entry,
    subst_transpose, subst_inst2]
  ipra_scope i _ Δ shifting [V, m, r, j]
  have e := (matMul_term (Γ := Δ) (transpose V' m' r') V' j' j' i).eqTrans
    (multiply_congr (transpose_lookup V' m' r' j' i hj hi) (.eqRefl _))
  exact rationalLE_of_rationalEq_right (rationalEq_of_eq e.eqSymm) (sq_nonneg _)

/-- Trace of a Gram matrix `Vᵀ V` is nonnegative: `0 ≤ tr(Vᵀ V)`. -/
theorem matTrace_gram_nonneg (V m r : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul (transpose V m r) V r m r) r) := by
  apply sum_nonnegative
  unfold nonnegativeRows
  ipra_enter [hj] using [subst_matMul, subst_transpose, subst_inst2, inst2_diagSumBody]
  exact gram_diagonal_nonneg _ _ _ _ hj

theorem matTrace_right_gram_nonneg (V m r : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul V (transpose V m r) m r m) m) :=
  rationalLE_of_rationalEq_right (rationalEq_of_eq (matTrace_mul_cyclic (transpose V m r) V r m))
    (matTrace_gram_nonneg V m r)

/-! ## Section 3: Metric Orthogonal Projectors (`G`-Gram, `P`, `I - P`) -/

/-- The `G`-orthogonal projector `P = V (Vᵀ G V)⁻¹ Vᵀ G` onto `col(V)`. -/
def metricProjector (G V m r : PTm n) : PTm n :=
  matMul (matMul (matMul V (ratInv (metricGram G V m r) r) m r r) (transpose V m r) m r m) G m m m

/-- Complementary `G`-orthogonal projector `Q = I_m - P`. -/
def metricComplementProjector (G V m r : PTm n) : PTm n :=
  matSub (identityMat m) (metricProjector G V m r) m m

ipra_subst metricProjector [subst_matMul, subst_ratInv, subst_metricGram, subst_transpose]
ipra_subst metricComplementProjector [subst_matSub, subst_identityMat, subst_metricProjector]

theorem metricGram_symmetric (G V m r : PTm n) (hGsym : Γ ⊢[PRAAx] symmetric G m) :
    Γ ⊢[PRAAx] symmetric (metricGram G V m r) r := by
  apply RationalPositiveDefiniteInverse.symmetric_of_matEq_transpose
  unfold metricGram
  ipra_mat_expr [symmetric_to_matEq_transpose hGsym]

private theorem metricGram_basis_diag (G V m r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (matMul V (stdBasisVec r j) m r one) m)
      (cell (metricGram G V m r) j j) := by
  refine rationalEq_trans ?_ (bilinearForm_stdBasisVec (metricGram G V m r) r j j hj hj)
  unfold quadForm bilinearForm metricGram
  refine matEq_at ?_ zero_lt_one zero_lt_one
  ipra_mat_mul [transpose_matMul V (stdBasisVec r j) m r one]

theorem matTrace_metric_gram_nonneg (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (metricGram G V m r) r) := by
  apply sum_nonnegative
  unfold nonnegativeRows
  refine .allI (.impI ?_)
  let G₁ := Syn.shift G
  let V₁ := Syn.shift V
  let m₁ := Syn.shift m
  let r₁ := Syn.shift r
  let j : PTm (n + 1) := var 0
  let Δ := lt j r₁ :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j r₁ := Prf.hyp0
  have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
    simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_symmetric]
      using hGsym.shift.wk
  have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
    simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_positivePivots]
      using hGpos.shift.wk
  let K₁ := metricGram G₁ V₁ m₁ r₁
  let ej := stdBasisVec r₁ j
  let vj := matMul V₁ ej m₁ r₁ one
  have hDiag := metricGram_basis_diag G₁ V₁ m₁ r₁ j hj
  have hs : Δ ⊢[PRAAx] inst2 diagSumBody j (Syn.shift (metricGram G V m r)) ≐ cell K₁ j j := by
    rw [inst2_diagSumBody]
    simp only [K₁, G₁, V₁, m₁, r₁, Syn.shift, subst_metricGram]
    exact .eqRefl _
  have hNN : Δ ⊢[PRAAx] rationalLE scalarZero (quadForm G₁ vj m₁) :=
    quadForm_nonneg G₁ vj m₁ hGsym₁ hGpos₁
  exact rationalLE_of_rationalEq_right (rationalEq_trans hDiag (rationalEq_of_eq hs.eqSymm)) hNN

theorem metricProjector_mul_V (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matEq (matMul (metricProjector G V m r) V m m r) V m r := by
  have cancel := ratInv_mul_left (metricGram G V m r) r hGramNZ
  unfold metricProjector
  unfold metricGram at cancel ⊢
  ipra_mat_mul [cancel]

/-- A map that fixes every column of `V` fixes its metric projector on the left.
The factorization through `V` alone suffices, even when its Gram matrix is singular. -/
theorem metricProjector_fixed_by (G : PTm n) {P V m r : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul P V m m r) V m r) :
    Γ ⊢[PRAAx] matEq (matMul P (metricProjector G V m r) m m m)
      (metricProjector G V m r) m m := by
  unfold metricProjector
  ipra_mat_mul [h]

/-- A map annihilating every column of `V` annihilates its metric projector.
The map can have any number of rows. -/
theorem matMul_metricProjector_zero (G : PTm n) {P V k m r : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul P V k m r) (zeroMat k r) k r) :
    Γ ⊢[PRAAx] matEq (matMul P (metricProjector G V m r) k m m) (zeroMat k m) k m := by
  unfold metricProjector
  ipra_mat_expr [h]

theorem metricProjector_idempotent (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul P P m m m) P m m :=
  metricProjector_fixed_by G (metricProjector_mul_V G V m r hGramNZ)

/-- For any idempotent, its complement is idempotent and the two products vanish.
This needs neither a metric nor a choice of basis. -/
theorem idempotent_complement {P m : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul P P m m m) P m m) :
    let Q := matSub (identityMat m) P m m
    Γ ⊢[PRAAx] matEq (matMul Q Q m m m) Q m m ⋏
      matEq (matMul P Q m m m) (zeroMat m m) m m ⋏
      matEq (matMul Q P m m m) (zeroMat m m) m m := by
  intro Q
  dsimp only [Q]
  refine .andI ?_ (.andI ?_ ?_) <;> ipra_mat_expr [h]

theorem metricProjector_complement_zero (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    let Q := metricComplementProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul P Q m m m) (zeroMat m m) m m ⋏
      matEq (matMul Q P m m m) (zeroMat m m) m m :=
  (idempotent_complement (metricProjector_idempotent G V m r hGramNZ)).andE₂

theorem metricComplement_idempotent (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let Q := metricComplementProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul Q Q m m m) Q m m :=
  (idempotent_complement (metricProjector_idempotent G V m r hGramNZ)).andE₁

theorem metricComplement_mul_V (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matEq (matMul (metricComplementProjector G V m r) V m m r) (zeroMat m r) m r := by
  unfold metricComplementProjector
  ipra_mat_expr [metricProjector_mul_V G V m r hGramNZ]

theorem metricProjector_self_adjoint (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul G P m m m) (matMul (transpose P m m) G m m m) m m := by
  intro P
  have sym := ratInv_symmetric (metricGram G V m r) r (metricGram_symmetric G V m r hGsym) hGramNZ
  dsimp only [P, metricProjector]
  ipra_mat_expr [symmetric_to_matEq_transpose hGsym, symmetric_to_matEq_transpose sym]

end RationalMatrixTraceAndProjectors

/-! ## Rectangular adjoints and Hilbert–Schmidt positivity

These results also give the square adjoint identities and trace positivity below.
We keep the namespace shared with the subsequent trace inequalities. -/

namespace RationalMetricTraceInequalities

open RationalMatrixTraceAndProjectors
open RationalArgmin (subst_rationalLE)
open RationalLocalInversion (diagInvVec diagInvVec_at diagInvMat subst_diagInvMat)
open RationalPositiveDefiniteInverse (pd_inv_factor_matEq)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)

/-- Rectangular `G₁, G₂`-metric adjoint `A* := G₂⁻¹ Aᵀ G₁ : N × M` for `A : M × N`. -/
def rectMetricAdjoint (G₁ G₂ A M N : PTm n) : PTm n :=
  matMul (matMul (ratInv G₂ N) (transpose A M N) N N M) G₁ N M M

/-- Metric Hilbert–Schmidt inner product `⟨A, B⟩_{G₁,G₂} := tr(A* B)` for `M × N` matrices. -/
def hsInner (G₁ G₂ A B M N : PTm n) : PTm n :=
  matTrace (matMul (rectMetricAdjoint G₁ G₂ A M N) B N M N) N

/-- Metric Hilbert–Schmidt squared norm `‖A‖²_{G₁,G₂} := ⟨A, A⟩_{G₁,G₂}`. -/
def hsNormSq (G₁ G₂ A M N : PTm n) : PTm n := hsInner G₁ G₂ A A M N

/-- Predicate that square `m × m` matrix `A` is `G`-self-adjoint: `G A = Aᵀ G`. -/
def selfAdjoint (G A m : PTm n) : Fm PTm n :=
  matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m

/-- Predicate that square `m × m` matrix `P` is a `G`-orthogonal projector: `P² = P ∧ G P = Pᵀ G`. -/
def orthProjector (G P m : PTm n) : Fm PTm n :=
  matEq (matMul P P m m m) P m m ⋏ selfAdjoint G P m

ipra_subst rectMetricAdjoint [subst_matMul, subst_ratInv, subst_transpose]
ipra_subst hsInner [subst_matTrace, subst_matMul, subst_rectMetricAdjoint]
ipra_subst hsNormSq [subst_hsInner]
ipra_subst selfAdjoint [subst_matEq, subst_matMul, subst_transpose]
ipra_subst orthProjector [Fm.subst_and, subst_matEq, subst_matMul, subst_selfAdjoint]

/-- The metric adjoint satisfies G₂ A* = Aᵀ G₁. -/
theorem rectMetricAdjoint_pair (G₁ G₂ A M N : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] matEq (matMul G₂ (rectMetricAdjoint G₁ G₂ A M N) N N M)
      (matMul (transpose A M N) G₁ N M M) N M := by
  unfold rectMetricAdjoint
  ipra_mat_mul [ratInv_mul_right G₂ N hG₂nz]

/-- An invertible domain metric determines the adjoint uniquely. -/
theorem rectMetricAdjoint_eq_of_pair {G₁ G₂ A U M N : PTm n}
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N))
    (h : Γ ⊢[PRAAx] matEq (matMul G₂ U N N M) (matMul (transpose A M N) G₁ N M M) N M) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ A M N) U N M := by
  unfold rectMetricAdjoint
  ipra_mat_mul [matEq_symm h, ratInv_mul_left G₂ N hG₂nz]

/-- Transposition exchanges the two sides of an adjoint pair for symmetric metrics. -/
theorem adjoint_pair_flip {G₁ G₂ A U M N : PTm n}
    (hG₁ : Γ ⊢[PRAAx] symmetric G₁ M) (hG₂ : Γ ⊢[PRAAx] symmetric G₂ N)
    (h : Γ ⊢[PRAAx] matEq (matMul G₂ U N N M) (matMul (transpose A M N) G₁ N M M) N M) :
    Γ ⊢[PRAAx] matEq (matMul G₁ A M M N) (matMul (transpose U N M) G₂ M N N) M N := by
  have left := matEq_trans (transpose_matMul (transpose A M N) G₁ N M M)
    (matEq_matMul (symmetric_to_matEq_transpose hG₁) (transpose_transpose A M N))
  have right := matEq_trans (transpose_matMul G₂ U N N M)
    (matMul_congr_right (transpose U N M) M N N (symmetric_to_matEq_transpose hG₂))
  exact ipra_chain matEq_trans [matEq_symm left, transpose_congr_matEq (matEq_symm h), right]

/-- Adjoint pairs compose in reverse order, even when the metrics are singular. -/
theorem adjoint_pair_mul {G₁ G₂ G₃ A B U V M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq (matMul G₂ U K K M) (matMul (transpose A M K) G₁ K M M) K M)
    (hB : Γ ⊢[PRAAx] matEq (matMul G₃ V N N K) (matMul (transpose B K N) G₂ N K K) N K) :
    Γ ⊢[PRAAx] matEq (matMul G₃ (matMul V U N K M) N N M)
      (matMul (transpose (matMul A B M K N) M N) G₁ N M M) N M := by
  ipra_mat_mul [hB, hA, transpose_matMul A B M K N]

/-- A supplied adjoint of the first factor suffices to reverse a product. -/
theorem rectMetricAdjoint_mul_of_pair (G₁ G₂ G₃ A B U M K N : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul G₂ U K K M) (matMul (transpose A M K) G₁ K M M) K M) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₃ (matMul A B M K N) M N)
      (matMul (rectMetricAdjoint G₂ G₃ B K N) U N K M) N M := by
  unfold rectMetricAdjoint
  ipra_mat_mul [transpose_matMul A B M K N, h]

theorem rectMetricAdjoint_invol (G₁ G₂ A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁nz : Γ ⊢[PRAAx] nonzero (determinant G₁ M))
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₂ G₁ (rectMetricAdjoint G₁ G₂ A M N) N M) A M N :=
  rectMetricAdjoint_eq_of_pair hG₁nz
    (adjoint_pair_flip hG₁sym hG₂sym (rectMetricAdjoint_pair G₁ G₂ A M N hG₂nz))

theorem rectMetricAdjoint_mul (G₁ G₂ G₃ A B M K N : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ K)) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₃ (matMul A B M K N) M N)
      (matMul (rectMetricAdjoint G₂ G₃ B K N) (rectMetricAdjoint G₁ G₂ A M K) N K M) N M :=
  rectMetricAdjoint_mul_of_pair G₁ G₂ G₃ A B _ M K N (rectMetricAdjoint_pair G₁ G₂ A M K hG₂nz)

theorem selfAdjoint_id (G m : PTm n) : Γ ⊢[PRAAx] selfAdjoint G (identityMat m) m := by
  unfold selfAdjoint
  ipra_mat_expr

theorem selfAdjoint_add {G A B m : PTm n}
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m) (hB : Γ ⊢[PRAAx] selfAdjoint G B m) :
    Γ ⊢[PRAAx] selfAdjoint G (matAdd A B m m) m := by
  unfold selfAdjoint at hA hB ⊢
  ipra_mat_expr [hA, hB]

theorem selfAdjoint_neg {G A m : PTm n} (hA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint G (matNeg A m m) m := by
  unfold selfAdjoint at hA ⊢
  ipra_mat_expr [hA]

theorem selfAdjoint_sub {G A B m : PTm n}
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m) (hB : Γ ⊢[PRAAx] selfAdjoint G B m) :
    Γ ⊢[PRAAx] selfAdjoint G (matSub A B m m) m :=
  selfAdjoint_add hA (selfAdjoint_neg hB)

theorem orthProjector_complement {G P m : PTm n}
    (hP : Γ ⊢[PRAAx] orthProjector G P m) :
    Γ ⊢[PRAAx] orthProjector G (matSub (identityMat m) P m m) m :=
  .andI (idempotent_complement hP.andE₁).andE₁ (selfAdjoint_sub (selfAdjoint_id G m) hP.andE₂)

theorem orthProjector_metricProjector (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] orthProjector G (metricProjector G V m r) m :=
  .andI (metricProjector_idempotent G V m r hGramNZ)
    (metricProjector_self_adjoint G V m r hGsym hGramNZ)

theorem matTrace_selfAdjoint_sq_eq_hsNormSq (G A m : PTm n)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hSA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] matTrace (matMul A A m m m) m ≐ hsNormSq G G A m m :=
  matTrace_congr_matEq (matMul_congr_left A m m m
    (matEq_symm (rectMetricAdjoint_eq_of_pair hGnz hSA)))

private theorem positive_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b)
    (ha : Γ ⊢[PRAAx] positive a) : Γ ⊢[PRAAx] positive b := by
  ipra_eqSubsts (positive (var 0) : Fm PTm 1) with [h] from ha
    using [RationalDivision.subst_positive]

/-- Nonnegativity of the squared Hilbert–Schmidt norm uses only positive
semidefiniteness of the target form. The inverse of the source metric still
requires positive pivots. The displayed hypothesis is `posSemiDef G₁ M`. -/
theorem hsNormSq_nonneg_of_psd (G₁ G₂ A M N : PTm n)
    (hQ : Γ ⊢[PRAAx] Fm.all (rationalLE scalarZero (quadForm (Syn.shift G₁) (var 0) (Syn.shift M))))
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ N) :
    Γ ⊢[PRAAx] rationalLE scalarZero (hsNormSq G₁ G₂ A M N) := by
  let L₂ := scaledFactor G₂ N
  let L₂inv := ratInv L₂ N
  let D₂ := metric pivotWeight N (pairT G₂ N)
  let D₂inv := diagInvMat D₂ N
  let C := matMul A L₂inv M N N
  let K := metricGram G₁ C M N
  have hG₂inv : Γ ⊢[PRAAx] matEq (ratInv G₂ N)
      (matMul (matMul L₂inv D₂inv N N N) (transpose L₂inv N N) N N N) N N :=
    pd_inv_factor_matEq G₂ N hG₂sym hG₂pos
  let P₂ := matMul D₂inv (matMul (matMul (transpose C M N) G₁ N M M) A N M N) N N N
  have hSplit : Γ ⊢[PRAAx] matEq
      (matMul (rectMetricAdjoint G₁ G₂ A M N) A N M N) (matMul L₂inv P₂ N N N) N N := by
    dsimp only [rectMetricAdjoint, P₂, C]
    ipra_mat_mul [hG₂inv, transpose_matMul A L₂inv M N N]
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul L₂inv P₂ N N N) N ≐
      matTrace (matMul P₂ L₂inv N N N) N :=
    matTrace_mul_cyclic L₂inv P₂ N N
  have hRHS : Γ ⊢[PRAAx] matEq (matMul P₂ L₂inv N N N) (matMul D₂inv K N N N) N N := by
    dsimp only [P₂, K, metricGram, C]
    ipra_mat_mul
  have hTrEq : Γ ⊢[PRAAx] hsNormSq G₁ G₂ A M N ≐ matTrace (matMul D₂inv K N N N) N :=
    (matTrace_congr_matEq hSplit).eqTrans (hCyc.eqTrans (matTrace_congr_matEq hRHS))
  have hNN : Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul D₂inv K N N N) N) := by
    apply sum_nonnegative
    unfold nonnegativeRows
    refine .allI (.impI ?_)
    let G₁s := Syn.shift G₁
    let G₂s := Syn.shift G₂
    let As := Syn.shift A
    let Ms := Syn.shift M
    let Ns := Syn.shift N
    let L₂s := scaledFactor G₂s Ns
    let L₂invs := ratInv L₂s Ns
    let D₂s := metric pivotWeight Ns (pairT G₂s Ns)
    let W₂s := weightList pivotWeight Ns (pairT G₂s Ns)
    let D₂invs := diagInvMat D₂s Ns
    let Cs := matMul As L₂invs Ms Ns Ns
    let Ks := metricGram G₁s Cs Ms Ns
    let j : PTm (n + 1) := var 0
    let Δ := lt j Ns :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j Ns := Prf.hyp0
    have hG₂posS : Δ ⊢[PRAAx] positivePivots G₂s Ns := by
      simpa only [Δ, G₂s, Ns, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_positivePivots]
        using hG₂pos.shift.wk
    have hs : Δ ⊢[PRAAx] inst2 diagSumBody j (Syn.shift (matMul D₂inv K N N N)) ≐
        cell (matMul D₂invs Ks Ns Ns Ns) j j := by
      rw [inst2_diagSumBody]
      have hss : Syn.shift (matMul D₂inv K N N N) = matMul D₂invs Ks Ns Ns Ns := by
        simp only [D₂invs, Ks, Cs, D₂s, L₂invs, L₂s, G₁s, G₂s, As, Ms, Ns, D₂inv, K, C, D₂, L₂inv, L₂,
          Syn.shift, subst_matMul, subst_diagInvMat, subst_metric, subst_pairT, subst_metricGram,
          subst_ratInv, RationalSymmetricFactorization.subst_scaledFactor, subst_transpose]
      rw [hss]
      exact .eqRefl _
    have hDiagCell : Δ ⊢[PRAAx] rationalEq (cell (matMul D₂invs Ks Ns Ns Ns) j j)
        (multiply (entry (diagInvVec D₂s Ns) j) (cell Ks j j)) :=
      matMul_diag_left (diagInvVec D₂s Ns) Ks Ns Ns j j hj hj
    have hDkk : Δ ⊢[PRAAx] rationalEq (cell D₂s j j) (entry W₂s j) :=
      rationalEq_trans (matEq_at (metric_eq_diagMat pivotWeight Ns (pairT G₂s Ns)) hj hj)
        (rationalEq_of_eq (RationalMatrixAlgebra.diagMat_diag Ns W₂s j j hj hj (.eqRefl j)))
    have hWjPos : Δ ⊢[PRAAx] positive (entry W₂s j) := weight_at_positive G₂s Ns j hG₂posS hj
    have hDnz : Δ ⊢[PRAAx] nonzero (cell D₂s j j) :=
      nonzero_of_rationalEq (positive_nonzero hWjPos) hDkk
    have hInvEntryPos : Δ ⊢[PRAAx] positive (entry (diagInvVec D₂s Ns) j) :=
      positive_congr ((diagInvVec_at D₂s Ns j hj).eqTrans
        (RationalDivision.reciprocal_rationalEq_congr hDnz hDkk)).eqSymm
        (positive_reciprocal hWjPos)
    have hInvNN : Δ ⊢[PRAAx] rationalLE scalarZero (entry (diagInvVec D₂s Ns) j) :=
      positive_nonneg hInvEntryPos
    let ej := stdBasisVec Ns j
    let vj := matMul Cs ej Ms Ns one
    have hDiag := metricGram_basis_diag G₁s Cs Ms Ns j hj
    have hv : Δ ⊢[PRAAx] rationalLE scalarZero (quadForm G₁s vj Ms) := by
      have q : Δ ⊢[PRAAx] Fm.all (rationalLE scalarZero
          (quadForm (Syn.shift G₁s) (var 0) (Syn.shift Ms))) := by
        simpa only [G₁s, Ms, Fm.shift, Fm.subst_all, subst_rationalLE, subst_scalarZero,
          RationalPositiveDefiniteInverse.subst_quadForm, Syn.subst_var, Syn.up_zero,
          Syn.subst_up_shift, InductTactics.subst_var_succ] using hQ.shift.wk
      simpa only [subst_rationalLE, subst_scalarZero, RationalPositiveDefiniteInverse.subst_quadForm,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using q.allE vj
    have hKjjNN : Δ ⊢[PRAAx] rationalLE scalarZero (cell Ks j j) :=
      rationalLE_of_rationalEq_right hDiag hv
    have hCellNN : Δ ⊢[PRAAx] rationalLE scalarZero (cell (matMul D₂invs Ks Ns Ns Ns) j j) :=
      rationalLE_of_rationalEq_right (rationalEq_symm hDiagCell) (product_nonnegative _ _ hInvNN hKjjNN)
    exact rationalLE_of_rationalEq_right (rationalEq_of_eq hs.eqSymm) hCellNN
  exact rationalLE_of_rationalEq_right (rationalEq_of_eq hTrEq.eqSymm) hNN

/-- **Root-free nonnegativity of rectangular Hilbert–Schmidt norm (`0 ≤ ‖A‖²_{G₁,G₂}`)**:
for symmetric positive-pivot metrics `G₁` (`M × M`) and `G₂` (`N × N`),
`0 ≤ hsNormSq G₁ G₂ A M N`. -/
theorem hsNormSq_nonneg (G₁ G₂ A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ N) :
    Γ ⊢[PRAAx] rationalLE scalarZero (hsNormSq G₁ G₂ A M N) := by
  refine hsNormSq_nonneg_of_psd G₁ G₂ A M N (.allI ?_) hG₂sym hG₂pos
  apply quadForm_nonneg
  · simpa only [Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_symmetric]
      using hG₁sym.shift
  · simpa only [Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_positivePivots]
      using hG₁pos.shift

end RationalMetricTraceInequalities

namespace RationalMatrixTraceAndProjectors

open RationalMetricTraceInequalities (orthProjector orthProjector_complement orthProjector_metricProjector
  rectMetricAdjoint_invol rectMetricAdjoint_mul rectMetricAdjoint_eq_of_pair
  matTrace_selfAdjoint_sq_eq_hsNormSq hsNormSq_nonneg)

/-! ## Complementary projections and the metric Pythagorean identity -/

theorem metricComplement_self_adjoint (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let Q := metricComplementProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul G Q m m m) (matMul (transpose Q m m) G m m m) m m :=
  (orthProjector_complement (orthProjector_metricProjector G V m r hGsym hGramNZ)).andE₂

theorem metricProjector_trace (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matTrace (metricProjector G V m r) m ≐ natCode r := by
  let K := metricGram G V m r
  let Kinv := ratInv K r
  let A := matMul V Kinv m r r
  let B := matMul (transpose V m r) G r m m
  have hSplit : Γ ⊢[PRAAx] matEq (metricProjector G V m r) (matMul A B m r m) m m :=
    matMul_assoc A (transpose V m r) G m r m m
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul A B m r m) m ≐ matTrace (matMul B A r m r) r :=
    matTrace_mul_cyclic A B m r
  have hBA : Γ ⊢[PRAAx] matEq (matMul B A r m r) (identityMat r) r r :=
    matEq_trans (matEq_symm (matMul_assoc B V Kinv r m r r))
      (ratInv_mul_right K r hGramNZ)
  exact (matTrace_congr_matEq hSplit).eqTrans
    (hCyc.eqTrans ((matTrace_congr_matEq hBA).eqTrans (matTrace_id r)))

theorem metricComplement_trace (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matTrace (metricComplementProjector G V m r) m ≐ subtract (natCode m) (natCode r) :=
  (matTrace_sub (identityMat m) (metricProjector G V m r) m).eqTrans
    (RationalDivision.subtract_congr (matTrace_id m) (metricProjector_trace G V m r hGramNZ))

/-- Expand both Gram matrices and use `Pᵀ G = G P` and `P² = P` to cancel the cross terms. -/
theorem metricGram_pythagoras (G P A M N : PTm n)
    (hP : Γ ⊢[PRAAx] orthProjector G P M) :
    let Q := matSub (identityMat M) P M M
    Γ ⊢[PRAAx] matEq (metricGram G A M N)
      (matAdd (metricGram G (matMul P A M M N) M N)
              (metricGram G (matMul Q A M M N) M N) N N) N N := by
  intro Q
  dsimp only [Q, metricGram]
  ipra_mat_expr [matEq_symm hP.andE₂, hP.andE₁]

/-- **Metric Pythagoras identity**: for any `m × 1` vector `u`, writing `p = P u` and `q = Q u`,
`uᵀ G u = pᵀ G p + qᵀ G q`. -/
theorem metricProjector_pythagoras (G V u m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    let Q := metricComplementProjector G V m r
    let p := matMul P u m m one
    let q := matMul Q u m m one
    Γ ⊢[PRAAx] rationalEq (quadForm G u m) (add (quadForm G p m) (quadForm G q m)) := by
  intro P Q p q
  have split := metricGram_pythagoras G P u m one (orthProjector_metricProjector G V m r hGsym hGramNZ)
  exact rationalEq_trans (matEq_at split zero_lt_one zero_lt_one)
    (rationalEq_of_eq (matAdd_at (metricGram G p m one) (metricGram G q m one)
      one one zero zero zero_lt_one zero_lt_one))

/-- **Metric projector energy contraction**: `quadForm G (P u) m ≤ quadForm G u m`. -/
theorem metricProjector_energy_le (G V u m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul P u m m one) m) (quadForm G u m) := by
  intro P
  let Q := metricComplementProjector G V m r
  let p := matMul P u m m one
  let q := matMul Q u m m one
  have hQnn : Γ ⊢[PRAAx] rationalLE scalarZero (quadForm G q m) := quadForm_nonneg G q m hGsym hGpos
  have hLe : Γ ⊢[PRAAx] rationalLE (add (quadForm G p m) scalarZero) (add (quadForm G p m) (quadForm G q m)) :=
    add_monotone (quadForm G p m) (quadForm G p m) scalarZero (quadForm G q m) (reflexive _) hQnn
  have hP0 : Γ ⊢[PRAAx] rationalEq (add (quadForm G p m) scalarZero) (quadForm G p m) :=
    rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)
  exact rationalLE_of_rationalEq hP0 (rationalEq_symm (metricProjector_pythagoras G V u m r hGsym hGramNZ)) hLe

/-! ## Section 4: Metric `G`-Adjoint & Self-Adjoint Square Trace Positivity -/

/-- The `G`-metric adjoint `A* := G⁻¹ Aᵀ G` satisfying `⟨A u, v⟩_G = ⟨u, A* v⟩_G`. -/
def metricAdjoint (G A m : PTm n) : PTm n :=
  matMul (matMul (ratInv G m) (transpose A m m) m m m) G m m m

ipra_subst metricAdjoint [subst_matMul, subst_ratInv, subst_transpose]

theorem metricAdjoint_invol (G A m : PTm n) (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G (metricAdjoint G A m) m) A m m :=
  rectMetricAdjoint_invol G G A m m hGsym hGnz hGsym hGnz

theorem metricAdjoint_mul (G A B m : PTm n) (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G (matMul A B m m m) m)
      (matMul (metricAdjoint G B m) (metricAdjoint G A m) m m m) m m :=
  rectMetricAdjoint_mul G G G A B m m m hGnz

theorem metricAdjoint_eq_of_self_adjoint (G A m : PTm n)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hSA : Γ ⊢[PRAAx] matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G A m) A m m :=
  rectMetricAdjoint_eq_of_pair hGnz hSA

theorem metricAdjoint_projector (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] matEq (metricAdjoint G P m) P m m :=
  metricAdjoint_eq_of_self_adjoint G _ m hGnz (metricProjector_self_adjoint G V m r hGsym hGramNZ)

/-- For a self-adjoint matrix, `tr(A²)` is its squared Hilbert–Schmidt norm. -/
theorem matTrace_self_adjoint_sq_nonneg (G A m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hSA : Γ ⊢[PRAAx] matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul A A m m m) m) := by
  have nz := symmetric_positive_nonzero G m hGsym hGpos
  have heq := matTrace_selfAdjoint_sq_eq_hsNormSq G A m nz hSA
  exact rationalLE_of_rationalEq_right (rationalEq_of_eq heq.eqSymm)
    (hsNormSq_nonneg G G A m m hGsym hGpos hGsym hGpos)

#print axioms matSub_self
#print axioms scaleMat_sub
#print axioms matSub_sub_cancel
#print axioms matSub_common_right
#print axioms matEq_of_matSub_zero
#print axioms matAdd_exchange
#print axioms matSub_add_cancel
#print axioms matSub_eq_of_add
#print axioms matAdd_cancel_right
#print axioms matAdd_sub_cancel
#print axioms matMul_sub_left
#print axioms matMul_sub_right
#print axioms matTrace_eq_sum
#print axioms matTrace_zero
#print axioms matTrace_id
#print axioms matTrace_add
#print axioms matTrace_neg
#print axioms matTrace_sub
#print axioms matTrace_scale
#print axioms matTrace_transpose
#print axioms matTrace_mul_cyclic
#print axioms gram_diagonal_nonneg
#print axioms matTrace_gram_nonneg
#print axioms matTrace_metric_gram_nonneg
#print axioms metricGram_symmetric
#print axioms metricProjector_mul_V
#print axioms metricProjector_fixed_by
#print axioms matMul_metricProjector_zero
#print axioms metricProjector_idempotent
#print axioms idempotent_complement
#print axioms metricComplement_idempotent
#print axioms metricProjector_complement_zero
#print axioms metricComplement_mul_V
#print axioms metricProjector_self_adjoint
#print axioms metricComplement_self_adjoint
#print axioms metricProjector_trace
#print axioms metricComplement_trace
#print axioms metricProjector_pythagoras
#print axioms metricProjector_energy_le
#print axioms metricAdjoint_invol
#print axioms metricAdjoint_mul
#print axioms metricAdjoint_eq_of_self_adjoint
#print axioms metricAdjoint_projector
#print axioms matTrace_self_adjoint_sq_nonneg

end RationalMatrixTraceAndProjectors

end LeanProofs.IPRA.Analysis
