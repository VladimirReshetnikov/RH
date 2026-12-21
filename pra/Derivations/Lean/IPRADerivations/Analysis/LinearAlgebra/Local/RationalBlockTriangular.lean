import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Core.Chain
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose

/-!
# Block Matrix Algebra, Unconditional Block Triangular Determinants, and Shift-Permutation Unimodularity

General-purpose block matrix operations and determinant theorems outside `GRH/`:

- Section 1: Zero matrix (`zeroMat`), negation (`matNeg`), addition (`matAdd`), block congruence
  laws (`matEq_hcatMat`, `matEq_vcatMat`, `matEq_blockDiagMat`), transpose identities
  (`transpose_vcatMat`, `transpose_hcatMat`, `transpose_blockDiagMat`), and block multiplication
  identities (`matMul_vcat_left`, `matMul_blockDiag_vcat`, `matMul_hcat_vcat`).
- Section 2: Block triangular matrices (`blockLowerTri`, `blockUpperTri`), transpose correspondence
  (`transpose_blockUpperTri`, `transpose_blockLowerTri`), diagonal-block multiplication
  (`matMul_blockDiag_blockLowerTri`, `matMul_blockLowerTri_blockDiag`), matrix transpose
  determinant invariance (`determinant_transpose`), and unconditional determinant factorizations
  (`determinant_blockShear`, `determinant_blockLowerTri_id_left`, `determinant_blockLowerTri_id_right`,
  `determinant_blockLowerTri_diag`, `determinant_blockLowerTri`, `determinant_blockUpperTri`).
- Section 3: Shift-permutation transpose/inverse/unimodularity (`transpose_shiftPermMat`,
  `shiftPerm_inv_left`, `shiftPermMat_unimodular`) and upper-right-zero block determinant
  valuation laws (`zeroUpperRight`, `determinant_blockUpperRight_zero`,
  `determinant_blockUpperRight_zero_val`, `determinant_blockUpperRight_zero_val_eq`,
  `determinant_blockUpperRight_zero_floor`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalBlockTriangular

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalTriangularDeterminant
  (lowerTriangular lowerTriangularRow unitDiagonal unit_lower_triangular_determinant)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (subst_qzero subst_qmul)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (subst_scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianTranslatedNonconstant (recode_congr)
open RationalAlgebra (add_congr multiply_congr add_commutative add_associative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic
  (add negative multiply subst_add subst_negative subst_multiply add_guard negative_guard)
open RationalBlockMatrices
  (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left hcatMat_right integralRect_hcatMat
   vcatMat subst_vcatMat vcatMat_top vcatMat_bot integralRect_vcatMat blockDiagMat subst_blockDiagMat
   blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br determinant_blockDiag_id_left
   determinant_blockDiag_id_right subst_shiftPermIdx shiftPermIdx_lt_bound shiftPermIdx_invol shiftPermMat
   subst_shiftPermMat shiftPermMat_at shiftPermInvMat subst_shiftPermInvMat shiftPermInvMat_at
   matMul_shiftPerm_left shiftPerm_inv)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalDeterminantPrimeIntegral (integral_add integral_negative subst_integral)
open RationalDivision
  (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode rationalEq_add_congr
   rationalEq_multiply_congr rationalEq_negative_congr add_zero_left add_zero_right subtract_self
   rationalEq_multiply_one_left rationalEq_multiply_one_right)
open RationalGaussianEmbedding
  (scalarZero scalarOne subst_scalarZero subst_scalarOne embed subst_embed embed_congr)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalMatrixTranspose (matEq_of_transpose transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalSmith (isDiagMat diagValSum nonzero_multiply_iff determinant_diag_val)
open RationalMatrixAlgebra
  (matMul_inverse_pair_left integralRect_identityMat identityMat_at condVal_congr
   determinant_of_factorization matEq_matMul matMul_replace_left matMul_replace_right subst_condVal
   cell_congr matEq matEqRow matEq_at matEq_refl matEq_symm matEq_trans subst_matEq rationalEq_of_lookups
   wellFormed_scalarZero integral_zero matMul matMul_congr_right matMul_id_left matMul_id_right matMul_cell
   matMul_cell_zero subst_matMul wellFormed_congr wellFormedRect wellFormedRow integralRect integralRectRow
   integralRect_at integral_congr subst_integralRect identityMat subst_identityMat identityMat_diag
   identityMat_off unimodular determinant_congr_matEq)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply)
open RationalPrimeValuationOrder (zle_refl zle_congr zle_add nonzero_of_rationalEq)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup combinationAt column_body_at)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant determinant_equality_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Zero Matrix, Negation, Addition, and Block Operations -/

/-- The `M × N` all-zero rational matrix. -/
def zeroMat (M N : PTm n) : PTm n :=
  GaussianRationalFiberVandermonde.table (scalarZero : PTm 3) M N zero

ipra_subst zeroMat [GaussianRationalFiberVandermonde.subst_table, subst_scalarZero,
  ConciseIPRA.PTm.subst_zero]

theorem zeroMat_at (M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (zeroMat M N) i j ≐ scalarZero := by
  refine (GaussianRationalFiberVandermonde.table_lookup (scalarZero : PTm 3) M N zero i j hi hj).eqTrans ?_
  rw [subst_scalarZero]
  exact .eqRefl scalarZero

theorem wellFormedRect_zeroMat (M N : PTm n) : Γ ⊢[PRAAx] wellFormedRect (zeroMat M N) M N := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi, hj] using [subst_cell, RationalNormalForm.subst_wellFormed, subst_zeroMat]
  exact wellFormed_congr (zeroMat_at _ _ _ _ hi hj) wellFormed_scalarZero

theorem integralRect_zeroMat (p M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (zeroMat M N) M N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp] using
    [subst_cell, subst_integral, subst_zeroMat, AnalyticNumberTheory.Fermat.subst_prime]
  exact integral_congr (.eqRefl _) (zeroMat_at _ _ _ _ hi hj).eqSymm
    (integral_zero _ hp)

private def matNegBody : PTm 3 := negative (cell (var 2) (var 0) (var 1))

/-- Entrywise negation of an `M × N` rational matrix. -/
def matNeg (A M N : PTm n) : PTm n :=
  GaussianRationalFiberVandermonde.table matNegBody M N A

ipra_subst matNeg [GaussianRationalFiberVandermonde.subst_table]

theorem matNeg_at (A M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matNeg A M N) i j ≐ negative (cell A i j) := by
  refine (GaussianRationalFiberVandermonde.table_lookup matNegBody M N A i j hi hj).eqTrans ?_
  simp only [matNegBody, subst_negative, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  exact .eqRefl _

theorem matNeg_congr_matEq {A B M N : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq (matNeg A M N) (matNeg B M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [h] using [subst_cell, subst_rationalEq, subst_matEq, subst_matNeg]
  refine rationalEq_of_lookups (matNeg_at _ _ _ _ _ hi hj) (matNeg_at _ _ _ _ _ hi hj) ?_
  exact rationalEq_negative_congr (matEq_at h hi hj)

theorem wellFormedRect_matNeg (A M N : PTm n) : Γ ⊢[PRAAx] wellFormedRect (matNeg A M N) M N := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi, hj] using [subst_cell, RationalNormalForm.subst_wellFormed, subst_matNeg]
  exact wellFormed_congr (matNeg_at _ _ _ _ _ hi hj) (negative_guard _)

theorem integralRect_matNeg (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) : Γ ⊢[PRAAx] integralRect p (matNeg A M N) M N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hA] using
    [subst_cell, subst_integral, subst_integralRect, subst_matNeg, AnalyticNumberTheory.Fermat.subst_prime]
  exact integral_congr (.eqRefl _) (matNeg_at _ _ _ _ _ hi hj).eqSymm
    (integral_negative _ _ hp (integralRect_at hA hi hj))

private def matAddBody : PTm 3 :=
  add (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 0) (var 1))

/-- Entrywise sum of two `M × N` rational matrices. -/
def matAdd (A B M N : PTm n) : PTm n :=
  GaussianRationalFiberVandermonde.table matAddBody M N (pairT A B)

ipra_subst matAdd [GaussianRationalFiberVandermonde.subst_table, subst_pairT]

theorem matAdd_at (A B M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matAdd A B M N) i j ≐ add (cell A i j) (cell B i j) := by
  refine (GaussianRationalFiberVandermonde.table_lookup matAddBody M N (pairT A B) i j hi hj).eqTrans ?_
  simp only [matAddBody, subst_add, subst_cell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact add_congr (cell_congr (fst_pair A B) (.eqRefl i) (.eqRefl j))
    (cell_congr (snd_pair A B) (.eqRefl i) (.eqRefl j))

theorem matAdd_congr_matEq {A A' B B' M N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M N) (hB : Γ ⊢[PRAAx] matEq B B' M N) :
    Γ ⊢[PRAAx] matEq (matAdd A B M N) (matAdd A' B' M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_cell, subst_rationalEq, subst_matEq, subst_matAdd]
  refine rationalEq_of_lookups (matAdd_at _ _ _ _ _ _ hi hj) (matAdd_at _ _ _ _ _ _ hi hj) ?_
  exact rationalEq_add_congr (matEq_at hA hi hj) (matEq_at hB hi hj)

theorem wellFormedRect_matAdd (A B M N : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (matAdd A B M N) M N := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi, hj] using [subst_cell, RationalNormalForm.subst_wellFormed, subst_matAdd]
  exact wellFormed_congr (matAdd_at _ _ _ _ _ _ hi hj) (add_guard _ _)

theorem integralRect_matAdd (p A B M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p (matAdd A B M N) M N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hA, hB] using
    [subst_cell, subst_integral, subst_integralRect, subst_matAdd, AnalyticNumberTheory.Fermat.subst_prime]
  exact integral_congr (.eqRefl _) (matAdd_at _ _ _ _ _ _ hi hj).eqSymm
    (integral_add _ _ _ hp (integralRect_at hA hi hj) (integralRect_at hB hi hj))

theorem matAdd_zero_left (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (zeroMat M N) A M N) A M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matAdd, subst_zeroMat]
  refine rationalEq_trans (rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_)) (rationalEq_recode _)
  exact (add_congr (zeroMat_at _ _ _ _ hi hj) (.eqRefl _)).eqTrans (add_zero_left _)

theorem matAdd_zero_right (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd A (zeroMat M N) M N) A M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matAdd, subst_zeroMat]
  refine rationalEq_trans (rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_)) (rationalEq_recode _)
  exact (add_congr (.eqRefl _) (zeroMat_at _ _ _ _ hi hj)).eqTrans (add_zero_right _)

theorem matAdd_neg_cancel (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd A (matNeg A M N) M N) (zeroMat M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using
    [subst_cell, subst_rationalEq, subst_matAdd, subst_matNeg, subst_zeroMat]
  refine rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (add_congr (.eqRefl _) (matNeg_at _ _ _ _ _ hi hj)).eqTrans ?_
  exact (subtract_self _).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm

theorem matAdd_comm (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd A B M N) (matAdd B A M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matAdd]
  refine rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_)
  exact (add_commutative _ _).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm

theorem matAdd_assoc (A B C M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B M N) C M N) (matAdd A (matAdd B C M N) M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matAdd]
  refine rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (add_congr (matAdd_at _ _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans ?_
  refine (add_associative _ _ _).eqTrans ?_
  exact (add_congr (.eqRefl _) (matAdd_at _ _ _ _ _ _ hi hj).eqSymm).eqTrans
    (matAdd_at _ _ _ _ _ _ hi hj).eqSymm

theorem matEq_hcatMat {A A' B B' M P Q : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M P) (hB : Γ ⊢[PRAAx] matEq B B' M Q) :
    Γ ⊢[PRAAx] matEq (hcatMat A B M P Q) (hcatMat A' B' M P Q) M (P + Q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_cell, subst_rationalEq, subst_matEq, subst_hcatMat]
  ipra_scope [_, j] _ _ shifting [P]
  ipra_cases (lt_or_le j P') as [leftCol, rightCol] with [hi, hj, hA, hB]
  · refine rationalEq_of_lookups (hcatMat_left _ _ _ _ _ _ _ hi leftCol)
      (hcatMat_left _ _ _ _ _ _ _ hi leftCol) ?_
    exact matEq_at hA hi leftCol
  · refine rationalEq_of_lookups (hcatMat_right _ _ _ _ _ _ _ hi rightCol hj)
      (hcatMat_right _ _ _ _ _ _ _ hi rightCol hj) ?_
    exact matEq_at hB hi (Order.monus_lt_of_le_of_lt_add rightCol hj)

theorem matEq_vcatMat {A A' B B' P Q N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' P N) (hB : Γ ⊢[PRAAx] matEq B B' Q N) :
    Γ ⊢[PRAAx] matEq (vcatMat A B P Q N) (vcatMat A' B' P Q N) (P + Q) N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hA, hB] using [subst_cell, subst_rationalEq, subst_matEq, subst_vcatMat]
  ipra_scope [i, _] _ _ shifting [P]
  ipra_cases (lt_or_le i P') as [topRow, bottomRow] with [hi, hj, hA, hB]
  · refine rationalEq_of_lookups (vcatMat_top _ _ _ _ _ _ _ topRow hj)
      (vcatMat_top _ _ _ _ _ _ _ topRow hj) ?_
    exact matEq_at hA topRow hj
  · refine rationalEq_of_lookups (vcatMat_bot _ _ _ _ _ _ _ bottomRow hi hj)
      (vcatMat_bot _ _ _ _ _ _ _ bottomRow hi hj) ?_
    exact matEq_at hB (Order.monus_lt_of_le_of_lt_add bottomRow hi) hj

theorem matEq_blockDiagMat {A A' B B' p q : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' p p) (hB : Γ ⊢[PRAAx] matEq B B' q q) :
    Γ ⊢[PRAAx] matEq (blockDiagMat A B p q) (blockDiagMat A' B' p q) (p + q) (p + q) :=
  RationalBlockMatrices.blockDiagMat_congr_matEq hA hB

theorem matMul_zero_left (M K N B : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (zeroMat M K) B M K N) (zeroMat M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_matMul, subst_zeroMat, subst_cell, subst_rationalEq]
  refine rationalEq_of_eq ((matMul_cell_zero hi hj ?_).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)
  ipra_enter [hk] with [hi] using [subst_zeroMat]
  exact RationalDivision.multiply_eq_zero_left (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hk))

theorem matMul_zero_right (M K N A : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (zeroMat K N) M K N) (zeroMat M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_matMul, subst_zeroMat, subst_cell, subst_rationalEq]
  refine rationalEq_of_eq ((matMul_cell_zero hi hj ?_).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)
  ipra_enter [hk] with [hj] using [subst_zeroMat]
  exact RationalDivision.multiply_eq_zero_right (rationalEq_of_eq (zeroMat_at _ _ _ _ hk hj))

theorem matMul_zero_pair_right (A M : PTm n) {B C N K L : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul B C N K L) (zeroMat N L) N L) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B M N K) C M K L) (zeroMat M L) M L :=
  matEq_trans (matMul_replace_right A M h) (matMul_zero_right M N L A)

theorem matMul_zero_pair_left (C L : PTm n) {A B M N K : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul A B M N K) (zeroMat M K) M K) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul B C N K L) M N L) (zeroMat M L) M L :=
  matEq_trans (matMul_replace_left C L h) (matMul_zero_left M K L C)

theorem transpose_zeroMat (M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (zeroMat M N) M N) (zeroMat N M) N M := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_transpose, subst_zeroMat]
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  exact (zeroMat_at _ _ _ _ hj hi).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm

export RationalMatrixTranspose (transpose_identityMat)

/-- Restricting the columns before transposing selects the same rows afterwards. -/
theorem transpose_subMat (A M N c0 C : PTm n)
    (hC : Γ ⊢[PRAAx] le (c0 + C) N) :
    Γ ⊢[PRAAx] matEq (subMat (transpose A M N) c0 zero C M)
      (transpose (subMat A zero c0 M C) M C) C M := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hC]
  ipra_scope [_, j] _ _ shifting [c0]
  have row := le_trans (Order.add_lt_add_left c0' hi) hC
  have col := le_congr (congrSucc (zero_add j).eqSymm) (.eqRefl _) hj
  refine rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  exact (transpose_lookup _ _ _ _ _ row col).eqTrans
    ((transpose_lookup _ _ _ _ _ hi hj).eqTrans (subMat_at _ _ _ _ _ _ _ hj hi)).eqSymm

theorem transpose_vcatMat (A B P Q N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (vcatMat A B P Q N) (P + Q) N)
      (hcatMat (transpose A P N) (transpose B Q N) N P Q) N (P + Q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using
    [subst_cell, subst_rationalEq, subst_transpose, subst_vcatMat, subst_hcatMat]
  ipra_scope [_, j] _ _ shifting [P]
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  ipra_cases (lt_or_le j P') as [leftCol, rightCol] with [hi, hj]
  · refine (vcatMat_top _ _ _ _ _ _ _ leftCol hi).eqTrans ?_
    exact ((hcatMat_left _ _ _ _ _ _ _ hi leftCol).eqTrans
      (transpose_lookup _ _ _ _ _ hi leftCol)).eqSymm
  · refine (vcatMat_bot _ _ _ _ _ _ _ rightCol hj hi).eqTrans ?_
    exact ((hcatMat_right _ _ _ _ _ _ _ hi rightCol hj).eqTrans
      (transpose_lookup _ _ _ _ _ hi (Order.monus_lt_of_le_of_lt_add rightCol hj))).eqSymm

theorem transpose_hcatMat (A B M P Q : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (hcatMat A B M P Q) M (P + Q))
      (vcatMat (transpose A M P) (transpose B M Q) P Q M) (P + Q) M := by
  apply matEq_of_transpose
  exact matEq_trans (transpose_transpose _ M (P+Q)) (matEq_symm
    (matEq_trans (transpose_vcatMat _ _ P Q M)
      (matEq_hcatMat (transpose_transpose A M P) (transpose_transpose B M Q))))

theorem transpose_blockDiagMat (A B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (blockDiagMat A B p q) (p + q) (p + q))
      (blockDiagMat (transpose A p p) (transpose B q q) p q) (p + q) (p + q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_transpose, subst_blockDiagMat]
  ipra_scope [i, j] _ _ shifting [p]
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  ipra_cases (lt_or_le i p') as [topRow, bottomRow] with [hi, hj]
  · ipra_cases (lt_or_le j p') as [leftCol, rightCol] with [topRow, hj]
    · refine (blockDiagMat_tl _ _ _ _ _ _ leftCol topRow).eqTrans ?_
      exact ((blockDiagMat_tl _ _ _ _ _ _ topRow leftCol).eqTrans
        (transpose_lookup _ _ _ _ _ topRow leftCol)).eqSymm
    · exact (blockDiagMat_bl _ _ _ _ _ _ rightCol hj topRow).eqTrans
        (blockDiagMat_tr _ _ _ _ _ _ topRow rightCol hj).eqSymm
  · ipra_cases (lt_or_le j p') as [leftCol, rightCol] with [bottomRow, hi, hj]
    · exact (blockDiagMat_tr _ _ _ _ _ _ leftCol bottomRow hi).eqTrans
        (blockDiagMat_bl _ _ _ _ _ _ bottomRow hi leftCol).eqSymm
    · refine (blockDiagMat_br _ _ _ _ _ _ rightCol hj bottomRow hi).eqTrans ?_
      exact ((blockDiagMat_br _ _ _ _ _ _ bottomRow hi rightCol hj).eqTrans
        (transpose_lookup _ _ _ _ _ (Order.monus_lt_of_le_of_lt_add bottomRow hi)
          (Order.monus_lt_of_le_of_lt_add rightCol hj))).eqSymm

theorem matMul_vcat_left (A B C P Q K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat A B P Q K) C (P + Q) K N)
      (vcatMat (matMul A C P K N) (matMul B C Q K N) P Q N) (P + Q) N := by
  apply matEq_of_transpose
  exact ipra_chain matEq_trans [transpose_matMul _ C (P+Q) K N,
    matMul_congr_right (transpose C K N) N K (P+Q) (transpose_vcatMat A B P Q K),
    matMul_hcat_right _ _ _ N K P Q,
    matEq_hcatMat (matEq_symm (transpose_matMul A C P K N)) (matEq_symm (transpose_matMul B C Q K N)),
    matEq_symm (transpose_vcatMat _ _ P Q N)]

theorem matMul_blockDiag_vcat (U V T1 T2 p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockDiagMat U V p q) (vcatMat T1 T2 p q N) (p + q) (p + q) N)
      (vcatMat (matMul U T1 p p N) (matMul V T2 q q N) p q N) (p + q) N := by
  apply matEq_of_transpose
  exact ipra_chain matEq_trans [transpose_matMul _ _ (p+q) (p+q) N,
    matEq_matMul (transpose_vcatMat T1 T2 p q N) (transpose_blockDiagMat U V p q),
    matMul_hcat_blockDiag _ _ _ _ N p q,
    matEq_hcatMat (matEq_symm (transpose_matMul U T1 p p N)) (matEq_symm (transpose_matMul V T2 q q N)),
    matEq_symm (transpose_vcatMat _ _ p q N)]

theorem matMul_hcat_vcat (A1 A2 B1 B2 M p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A1 A2 M p q) (vcatMat B1 B2 p q N) M (p + q) N)
      (matAdd (matMul A1 B1 M p N) (matMul A2 B2 M q N) M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using
    [subst_matMul, subst_hcatMat, subst_vcatMat, subst_matAdd, subst_cell, subst_rationalEq]
  refine rationalEq_of_eq (Prf.eqTrans ?_ (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)
  refine (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (add_congr (matMul_cell _ _ _ _ _ _ _ hi hj) (matMul_cell _ _ _ _ _ _ _ hi hj)).eqSymm)
  unfold combinationAt
  refine (RationalSumSegments.split _ _ _ _).eqTrans (add_congr ?_ ?_)
  · refine RationalFiniteSum.sum_ext _ _ _ _ _ ?_
    unfold RationalFiniteSum.termwiseEq
    ipra_enter [hk] with [hi, hj] using [RationalFiniteSum.subst_term, subst_rationalEq,
      GaussianRationalRowSpan.subst_columnData, subst_entry, subst_hcatMat, subst_vcatMat]
    refine rationalEq_of_eq ((column_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_body_at _ _ _ _).eqSymm))
    exact multiply_congr (hcatMat_left _ _ _ _ _ _ _ hi hk) (vcatMat_top _ _ _ _ _ _ _ hk hj)
  · refine RationalFiniteSum.sum_ext _ _ _ _ _ ?_
    unfold RationalFiniteSum.termwiseEq
    ipra_enter [hk] with [hi, hj] using [RationalFiniteSum.subst_term, subst_rationalEq,
      GaussianRationalRowSpan.subst_columnData, subst_entry, subst_hcatMat, subst_vcatMat, subst_pairT]
    refine rationalEq_of_eq ((GaussianRationalFiniteProduct.offset_at _ _ _ _).eqTrans
      ((column_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_body_at _ _ _ _).eqSymm)))
    refine multiply_congr ?_ ?_
    · refine (hcatMat_right _ _ _ _ _ _ _ hi (le_add_right _ _) (Order.add_lt_add_left _ hk)).eqTrans ?_
      exact cell_congr (.eqRefl _) (.eqRefl _) (add_monus' _ _)
    · refine (vcatMat_bot _ _ _ _ _ _ _ (le_add_right _ _) (Order.add_lt_add_left _ hk) hj).eqTrans ?_
      exact cell_congr (.eqRefl _) (add_monus' _ _) (.eqRefl _)

/-! ## Section 2: Block Triangular Matrices and Unconditional Block Triangular Determinants -/

/-- Block lower triangular `(p + q) × (p + q)` matrix `[[A, 0], [C, B]]`. -/
def blockLowerTri (A C B p q : PTm n) : PTm n :=
  vcatMat (hcatMat A (zeroMat p q) p p q) (hcatMat C B q p q) p q (p + q)

/-- Block upper triangular `(p + q) × (p + q)` matrix `[[A, C], [0, B]]`. -/
def blockUpperTri (A C B p q : PTm n) : PTm n :=
  vcatMat (hcatMat A C p p q) (hcatMat (zeroMat q p) B q p q) p q (p + q)

ipra_subst blockLowerTri [subst_vcatMat, subst_hcatMat, subst_zeroMat, PTm.subst_add]
ipra_subst blockUpperTri [subst_vcatMat, subst_hcatMat, subst_zeroMat, PTm.subst_add]

theorem blockLowerTri_tl (A C B p q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (blockLowerTri A C B p q) i j ≐ cell A i j :=
  (vcatMat_top _ _ p q (p + q) i j hi (Order.lt_add_right q hj)).eqTrans
    (hcatMat_left A (zeroMat p q) p p q i j hi hj)

theorem blockLowerTri_tr (A C B p q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i p)
    (hpj : Γ ⊢[PRAAx] le p j) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockLowerTri A C B p q) i j ≐ scalarZero :=
  (vcatMat_top _ _ p q (p + q) i j hi hj).eqTrans
    ((hcatMat_right A (zeroMat p q) p p q i j hi hpj hj).eqTrans
      (zeroMat_at p q i (PTm.monus j p) hi (Order.monus_lt_of_le_of_lt_add hpj hj)))

theorem blockLowerTri_bl (A C B p q i j : PTm n) (hpi : Γ ⊢[PRAAx] le p i)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (blockLowerTri A C B p q) i j ≐ cell C (PTm.monus i p) j :=
  (vcatMat_bot _ _ p q (p + q) i j hpi hi (Order.lt_add_right q hj)).eqTrans
    (hcatMat_left C B q p q (PTm.monus i p) j (Order.monus_lt_of_le_of_lt_add hpi hi) hj)

theorem blockLowerTri_br (A C B p q i j : PTm n) (hpi : Γ ⊢[PRAAx] le p i)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hpj : Γ ⊢[PRAAx] le p j) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockLowerTri A C B p q) i j ≐ cell B (PTm.monus i p) (PTm.monus j p) :=
  (vcatMat_bot _ _ p q (p + q) i j hpi hi hj).eqTrans
    (hcatMat_right C B q p q (PTm.monus i p) j (Order.monus_lt_of_le_of_lt_add hpi hi) hpj hj)

theorem blockUpperTri_tl (A C B p q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (blockUpperTri A C B p q) i j ≐ cell A i j :=
  (vcatMat_top _ _ p q (p + q) i j hi (Order.lt_add_right q hj)).eqTrans
    (hcatMat_left A C p p q i j hi hj)

theorem blockUpperTri_tr (A C B p q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i p)
    (hpj : Γ ⊢[PRAAx] le p j) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockUpperTri A C B p q) i j ≐ cell C i (PTm.monus j p) :=
  (vcatMat_top _ _ p q (p + q) i j hi hj).eqTrans
    (hcatMat_right A C p p q i j hi hpj hj)

theorem blockUpperTri_bl (A C B p q i j : PTm n) (hpi : Γ ⊢[PRAAx] le p i)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (blockUpperTri A C B p q) i j ≐ scalarZero :=
  (vcatMat_bot _ _ p q (p + q) i j hpi hi (Order.lt_add_right q hj)).eqTrans
    ((hcatMat_left (zeroMat q p) B q p q (PTm.monus i p) j (Order.monus_lt_of_le_of_lt_add hpi hi) hj).eqTrans
      (zeroMat_at q p (PTm.monus i p) j (Order.monus_lt_of_le_of_lt_add hpi hi) hj))

theorem blockUpperTri_br (A C B p q i j : PTm n) (hpi : Γ ⊢[PRAAx] le p i)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hpj : Γ ⊢[PRAAx] le p j) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] cell (blockUpperTri A C B p q) i j ≐ cell B (PTm.monus i p) (PTm.monus j p) :=
  (vcatMat_bot _ _ p q (p + q) i j hpi hi hj).eqTrans
    (hcatMat_right (zeroMat q p) B q p q (PTm.monus i p) j (Order.monus_lt_of_le_of_lt_add hpi hi) hpj hj)

theorem matEq_blockLowerTri {A A' C C' B B' p q : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' p p) (hC : Γ ⊢[PRAAx] matEq C C' q p)
    (hB : Γ ⊢[PRAAx] matEq B B' q q) :
    Γ ⊢[PRAAx] matEq (blockLowerTri A C B p q) (blockLowerTri A' C' B' p q) (p + q) (p + q) :=
  matEq_vcatMat (matEq_hcatMat hA (matEq_refl (zeroMat p q) p q)) (matEq_hcatMat hC hB)

theorem matEq_blockUpperTri {A A' C C' B B' p q : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' p p) (hC : Γ ⊢[PRAAx] matEq C C' p q)
    (hB : Γ ⊢[PRAAx] matEq B B' q q) :
    Γ ⊢[PRAAx] matEq (blockUpperTri A C B p q) (blockUpperTri A' C' B' p q) (p + q) (p + q) :=
  matEq_vcatMat (matEq_hcatMat hA hC) (matEq_hcatMat (matEq_refl (zeroMat q p) q p) hB)

theorem integralRect_blockLowerTri (r A C B p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hA : Γ ⊢[PRAAx] integralRect r A p p) (hC : Γ ⊢[PRAAx] integralRect r C q p)
    (hB : Γ ⊢[PRAAx] integralRect r B q q) :
    Γ ⊢[PRAAx] integralRect r (blockLowerTri A C B p q) (p + q) (p + q) :=
  integralRect_vcatMat r _ _ p q (p + q)
    (integralRect_hcatMat r A (zeroMat p q) p p q hA (integralRect_zeroMat r p q hr))
    (integralRect_hcatMat r C B q p q hC hB)

theorem integralRect_blockUpperTri (r A C B p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hA : Γ ⊢[PRAAx] integralRect r A p p) (hC : Γ ⊢[PRAAx] integralRect r C p q)
    (hB : Γ ⊢[PRAAx] integralRect r B q q) :
    Γ ⊢[PRAAx] integralRect r (blockUpperTri A C B p q) (p + q) (p + q) :=
  integralRect_vcatMat r _ _ p q (p + q)
    (integralRect_hcatMat r A C p p q hA hC)
    (integralRect_hcatMat r (zeroMat q p) B q p q (integralRect_zeroMat r q p hr) hB)

theorem transpose_blockUpperTri (A C B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (blockUpperTri A C B p q) (p + q) (p + q))
      (blockLowerTri (transpose A p p) (transpose C p q) (transpose B q q) p q) (p + q) (p + q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using
    [subst_cell, subst_rationalEq, subst_transpose, subst_blockUpperTri, subst_blockLowerTri]
  ipra_scope [i, j] _ _ shifting [p]
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  ipra_cases (lt_or_le i p') as [top, bottom] with [hi, hj]
  · ipra_cases (lt_or_le j p') as [left, right] with [top, hj]
    · exact ipra_chain [blockUpperTri_tl _ _ _ _ _ _ _ left top,
        (transpose_lookup _ _ _ _ _ top left).eqSymm, (blockLowerTri_tl _ _ _ _ _ _ _ top left).eqSymm]
    · exact (blockUpperTri_bl _ _ _ _ _ _ _ right hj top).eqTrans
        (blockLowerTri_tr _ _ _ _ _ _ _ top right hj).eqSymm
  · have hiq := Order.monus_lt_of_le_of_lt_add bottom hi
    ipra_cases (lt_or_le j p') as [left, right] with [bottom, hi, hj, hiq]
    · exact ipra_chain [blockUpperTri_tr _ _ _ _ _ _ _ left bottom hi,
        (transpose_lookup _ _ _ _ _ hiq left).eqSymm, (blockLowerTri_bl _ _ _ _ _ _ _ bottom hi left).eqSymm]
    · have hjq := Order.monus_lt_of_le_of_lt_add right hj
      exact ipra_chain [blockUpperTri_br _ _ _ _ _ _ _ right hj bottom hi,
        (transpose_lookup _ _ _ _ _ hiq hjq).eqSymm, (blockLowerTri_br _ _ _ _ _ _ _ bottom hi right hj).eqSymm]

theorem transpose_blockLowerTri (A C B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (blockLowerTri A C B p q) (p + q) (p + q))
      (blockUpperTri (transpose A p p) (transpose C q p) (transpose B q q) p q) (p + q) (p + q) := by
  apply matEq_of_transpose
  exact matEq_trans (transpose_transpose _ (p+q) (p+q)) (matEq_symm
    (matEq_trans (transpose_blockUpperTri _ _ _ p q)
      (matEq_blockLowerTri (transpose_transpose A p p) (transpose_transpose C q p) (transpose_transpose B q q))))

theorem matMul_blockDiag_blockLowerTri (U V A C B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockDiagMat U V p q) (blockLowerTri A C B p q) (p + q) (p + q) (p + q))
      (blockLowerTri (matMul U A p p p) (matMul V C q q p) (matMul V B q q q) p q) (p + q) (p + q) := by
  have h1 := matMul_blockDiag_vcat (Γ := Γ) U V
    (hcatMat A (zeroMat p q) p p q) (hcatMat C B q p q) p q (p + q)
  have hTop := matEq_trans (matMul_hcat_right (Γ := Γ) U A (zeroMat p q) p p p q)
    (matEq_hcatMat (matEq_refl (matMul U A p p p) p p) (matMul_zero_right p p q U))
  have hBot := matMul_hcat_right (Γ := Γ) V C B q q p q
  exact matEq_trans h1 (matEq_vcatMat hTop hBot)

theorem matMul_blockLowerTri_blockDiag (A C B U V p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockLowerTri A C B p q) (blockDiagMat U V p q) (p + q) (p + q) (p + q))
      (blockLowerTri (matMul A U p p p) (matMul C U q p p) (matMul B V q q q) p q) (p + q) (p + q) := by
  have h1 := matMul_vcat_left (Γ := Γ)
    (hcatMat A (zeroMat p q) p p q) (hcatMat C B q p q) (blockDiagMat U V p q) p q (p + q) (p + q)
  have hTop := matEq_trans (matMul_hcat_blockDiag (Γ := Γ) A (zeroMat p q) U V p p q)
    (matEq_hcatMat (matEq_refl (matMul A U p p p) p p) (matMul_zero_left p q q V))
  have hBot := matMul_hcat_blockDiag (Γ := Γ) C B U V q p q
  exact matEq_trans h1 (matEq_vcatMat hTop hBot)

theorem determinant_transpose (A m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (transpose A m m) m) (determinant A m) := by
  refine (determinant_equality_iff (transpose A m m) A m m).iffMpr ?_
  have hCells : Γ ⊢[PRAAx] scalarCellsEqual (matrix (transpose A m m) m m) (transpose (matrix A m m) m m) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi, hj] using [subst_matrix, subst_transpose]
    let A₂ := Syn.shift (Syn.shift A)
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hL : Δ ⊢[PRAAx] cell (matrix (transpose A₂ m₂ m₂) m₂ m₂) (var 1) (var 0) ≐ embed (cell A₂ (var 0) (var 1)) :=
      (matrix_lookup (transpose A₂ m₂ m₂) m₂ m₂ (var 1) (var 0) hi hj).eqTrans
        (embed_congr (transpose_lookup A₂ m₂ m₂ (var 1) (var 0) hi hj))
    have hR : Δ ⊢[PRAAx] cell (transpose (matrix A₂ m₂ m₂) m₂ m₂) (var 1) (var 0) ≐ embed (cell A₂ (var 0) (var 1)) :=
      (transpose_lookup (matrix A₂ m₂ m₂) m₂ m₂ (var 1) (var 0) hi hj).eqTrans
        (matrix_lookup A₂ m₂ m₂ (var 0) (var 1) hj hi)
    simpa only [Δ, A₂, m₂, Syn.shift, subst_matrix, subst_transpose] using
      equal_values_of_recode_equal _ _ (recode_congr (hL.eqTrans hR.eqSymm))
  exact (scalar_det_congr (matrix (transpose A m m) m m) (transpose (matrix A m m) m m) m hCells).eqTrans
    (scalar_det_transpose (matrix A m m) m)

theorem determinant_conj_inv (P Q M m : PTm n)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul (matMul P M m m m) Q m m m) m) (determinant M m) :=
  RationalMatrixAlgebra.determinant_conj_inv P Q M m hPQ

-- Retain the substitution lemma for the old suffix construction.
private def suffixSub (C p q r : PTm n) : PTm n :=
  subMat C zero (PTm.monus p r) q r

ipra_subst suffixSub [subst_subMat, ConciseIPRA.PTm.subst_zero, PTm.subst_monus]

/-- The block shear `[[I,0],[C,I]]` is unit lower triangular even for rectangular `C`. -/
theorem determinant_blockShear (C p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (blockLowerTri (identityMat p) C (identityMat q) p q) (p + q)) scalarOne := by
  refine unit_lower_triangular_determinant _ _ ?_ ?_
  · unfold lowerTriangular lowerTriangularRow
    ipra_enter [hi, hj, hij] using
      [subst_cell, subst_rationalEq, subst_blockLowerTri, subst_identityMat, subst_scalarZero]
    ipra_scope [i, j] _ _ shifting [p]
    refine rationalEq_of_eq ?_
    ipra_cases (lt_or_le i p') as [top, bottom] with [hi, hj, hij]
    · ipra_cases (lt_or_le j p') as [left, right] with [top, hj, hij]
      · refine (blockLowerTri_tl _ _ _ _ _ _ _ top left).eqTrans ?_
        exact identityMat_off _ _ _ top left (Common.ne_of_lt hij)
      · exact blockLowerTri_tr _ _ _ _ _ _ _ top right hj
    · have right := le_trans bottom (le_of_lt hij)
      have off := Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le bottom) (eq_add_of_le right) hij)
      refine (blockLowerTri_br _ _ _ _ _ _ _ bottom hi right hj).eqTrans ?_
      exact identityMat_off _ _ _ (Order.monus_lt_of_le_of_lt_add bottom hi)
        (Order.monus_lt_of_le_of_lt_add right hj) (Common.ne_of_lt off)
  · unfold unitDiagonal
    ipra_enter [hi] using [subst_cell, subst_rationalEq, subst_blockLowerTri, subst_identityMat, subst_scalarOne]
    ipra_scope i _ _ shifting [p]
    refine rationalEq_of_eq ?_
    ipra_cases (lt_or_le i p') as [top, bottom] with [hi]
    · refine (blockLowerTri_tl _ _ _ _ _ _ _ top top).eqTrans ?_
      exact identityMat_diag _ _ _ top top (.eqRefl _)
    · have hq := Order.monus_lt_of_le_of_lt_add bottom hi
      refine (blockLowerTri_br _ _ _ _ _ _ _ bottom hi bottom hi).eqTrans ?_
      exact identityMat_diag _ _ _ hq hq (.eqRefl _)

theorem determinant_blockLowerTri_id_left (C B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockLowerTri (identityMat p) C B p q) (p + q)) (determinant B q) := by
  refine rationalEq_trans (determinant_of_factorization ?_
    (determinant_blockShear C p q) (determinant_blockDiag_id_left B p q)) (rationalEq_multiply_one_left _)
  exact matEq_trans (matMul_blockLowerTri_blockDiag (identityMat p) C (identityMat q) (identityMat p) B p q)
    (matEq_blockLowerTri (matMul_id_right _ _ _) (matMul_id_right _ _ _) (matMul_id_left _ _ _))

theorem determinant_blockLowerTri_id_right (A C p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockLowerTri A C (identityMat q) p q) (p + q)) (determinant A p) := by
  refine rationalEq_trans (determinant_of_factorization ?_
    (determinant_blockDiag_id_right A p q) (determinant_blockShear C p q)) (rationalEq_multiply_one_right _)
  exact matEq_trans (matMul_blockDiag_blockLowerTri A (identityMat q) (identityMat p) C (identityMat q) p q)
    (matEq_blockLowerTri (matMul_id_right _ _ _) (matMul_id_left _ _ _) (matMul_id_left _ _ _))

/-- Factor `[[A,0],[C,B]]` as `diag(A,I) * [[I,0],[C,I]] * diag(I,B)`.
This works even when both diagonal blocks are singular. -/
theorem determinant_blockLowerTri (A C B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockLowerTri A C B p q) (p + q))
      (multiply (determinant A p) (determinant B q)) := by
  refine determinant_of_factorization ?_ (determinant_blockLowerTri_id_right A C p q)
    (determinant_blockDiag_id_left B p q)
  exact matEq_trans (matMul_blockLowerTri_blockDiag A C (identityMat q) (identityMat p) B p q)
    (matEq_blockLowerTri (matMul_id_right _ _ _) (matMul_id_right _ _ _) (matMul_id_left _ _ _))

/-- Unconditional determinant factorization of a block upper triangular matrix. -/
theorem determinant_blockUpperTri (A C B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockUpperTri A C B p q) (p + q))
      (multiply (determinant A p) (determinant B q)) := by
  have h1 := rationalEq_symm (determinant_transpose (Γ := Γ) (blockUpperTri A C B p q) (p + q))
  have h2 := determinant_congr_matEq _ _ (p + q) (transpose_blockUpperTri (Γ := Γ) A C B p q)
  have h3 := determinant_blockLowerTri (Γ := Γ) (transpose A p p) (transpose C p q) (transpose B q q) p q
  have h4 := rationalEq_multiply_congr (determinant_transpose (Γ := Γ) A p) (determinant_transpose (Γ := Γ) B q)
  exact ipra_chain rationalEq_trans [h1, h2, h3, h4]

theorem determinant_blockLowerTri_val (r A C B p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A p)) (hB : Γ ⊢[PRAAx] nonzero (determinant B q)) :
    Γ ⊢[PRAAx] nonzero (determinant (blockLowerTri A C B p q) (p + q)) ⋏
      ZT.eq (value r (determinant (blockLowerTri A C B p q) (p + q)))
        (value r (determinant A p) + value r (determinant B q)) := by
  have vm := value_multiply r (determinant A p) (determinant B q) hr hA hB
  have hc := congr_value r (determinant (blockLowerTri A C B p q) (p + q))
    (multiply (determinant A p) (determinant B q)) hr vm.andE₁ (determinant_blockLowerTri A C B p q)
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq vm.andE₂
  rw [eC, eM]

theorem determinant_blockUpperTri_val (r A C B p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A p)) (hB : Γ ⊢[PRAAx] nonzero (determinant B q)) :
    Γ ⊢[PRAAx] nonzero (determinant (blockUpperTri A C B p q) (p + q)) ⋏
      ZT.eq (value r (determinant (blockUpperTri A C B p q) (p + q)))
        (value r (determinant A p) + value r (determinant B q)) := by
  have vm := value_multiply r (determinant A p) (determinant B q) hr hA hB
  have hc := congr_value r (determinant (blockUpperTri A C B p q) (p + q))
    (multiply (determinant A p) (determinant B q)) hr vm.andE₁ (determinant_blockUpperTri A C B p q)
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq vm.andE₂
  rw [eC, eM]

theorem determinant_blockLowerTri_diag (r A C B p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hdiagA : Γ ⊢[PRAAx] isDiagMat A p) (hdiagB : Γ ⊢[PRAAx] isDiagMat B q)
    (hnzA : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift p) ⟶ nonzero (cell (Syn.shift A) (var 0) (var 0))))
    (hnzB : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶ nonzero (cell (Syn.shift B) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] nonzero (determinant (blockLowerTri A C B p q) (p + q)) ⋏
      ZT.eq (value r (determinant (blockLowerTri A C B p q) (p + q)))
        (diagValSum r A p + diagValSum r B q) := by
  have hAv := determinant_diag_val r A p hr hdiagA hnzA
  have hBv := determinant_diag_val r B q hr hdiagB hnzB
  have hBvL := determinant_blockLowerTri_val r A C B p q hr hAv.andE₁ hBv.andE₁
  refine .andI hBvL.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hBvL.andE₂
  have eA := ZT.toZ_eq hAv.andE₂
  have eB := ZT.toZ_eq hBv.andE₂
  rw [e1]
  simp only [ZT.toZ_add, eA, eB]

/-! ## Section 3: Shift-Permutation Unimodularity and Upper-Right-Zero Block Determinants -/

theorem transpose_shiftPermMat (p q : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (shiftPermMat p q) (p + q) (p + q)) (shiftPermInvMat p q) (p + q) (p + q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using
    [subst_cell, subst_rationalEq, subst_transpose, subst_shiftPermMat, subst_shiftPermInvMat]
  refine rationalEq_of_eq ?_
  refine ipra_chain [transpose_lookup _ _ _ _ _ hi hj, shiftPermMat_at _ _ _ _ hj hi, ?_,
    (shiftPermInvMat_at _ _ _ _ hi hj).eqSymm]
  exact condVal_congr (AnalyticNumberTheory.EulerProduct.eqb_comm' _ _) (.eqRefl _) (.eqRefl _)

theorem transpose_shiftPermInvMat (p q : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (shiftPermInvMat p q) (p + q) (p + q)) (shiftPermMat p q) (p + q) (p + q) :=
  matEq_trans (transpose_congr_matEq (matEq_symm (transpose_shiftPermMat p q)))
    (transpose_transpose (shiftPermMat p q) (p + q) (p + q))

/-- A simultaneous cyclic shift of two arrays preserves enough information to recover
their equality. Read row `i` at the index given by the reverse shift. -/
theorem shiftPerm_cancel_left (p q : PTm n) {A B N : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul (shiftPermMat p q) A (p+q) (p+q) N)
      (matMul (shiftPermMat p q) B (p+q) (p+q) N) (p+q) N) :
    Γ ⊢[PRAAx] matEq A B (p+q) N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [h] using
    [subst_cell, subst_rationalEq, subst_matEq, subst_matMul, subst_shiftPermMat]
  ipra_scope [i, j] _ _ shifting [p, q]
  have hi' := lt_congr (.eqRefl _) (add_comm p' q') hi
  have hk := lt_congr (.eqRefl _) (add_comm q' p') (shiftPermIdx_lt_bound q' p' i hi')
  have back := shiftPermIdx_invol q' p' i hi'
  refine RationalArgmin.rationalEq_congr (cell_congr (.eqRefl _) back (.eqRefl _))
    (cell_congr (.eqRefl _) back (.eqRefl _)) ?_
  exact ipra_chain rationalEq_trans [rationalEq_symm (matMul_shiftPerm_left _ _ _ _ _ _ hk hj),
    matEq_at h hk hj, matMul_shiftPerm_left _ _ _ _ _ _ hk hj]

theorem shiftPerm_inv_left (p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (shiftPermInvMat p q) (shiftPermMat p q) (p + q) (p + q) (p + q))
      (identityMat (p + q)) (p + q) (p + q) := by
  apply shiftPerm_cancel_left p q
  exact matEq_trans (matMul_inverse_pair_left _ _ (shiftPerm_inv p q)) (matEq_symm (matMul_id_right _ _ _))

theorem integralRect_shiftPermMat (r p q : PTm n) (hr : Γ ⊢[PRAAx] prime r) :
    Γ ⊢[PRAAx] integralRect r (shiftPermMat p q) (p + q) (p + q) := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hr] using
    [subst_cell, subst_integral, subst_shiftPermMat, AnalyticNumberTheory.Fermat.subst_prime]
  have hk := shiftPermIdx_lt_bound _ _ _ hi
  exact integral_congr (.eqRefl _)
    ((identityMat_at _ _ _ hk hj).eqTrans (shiftPermMat_at _ _ _ _ hi hj).eqSymm)
    (integralRect_at (integralRect_identityMat _ _ hr) hk hj)

theorem integralRect_shiftPermInvMat (r p q : PTm n) (hr : Γ ⊢[PRAAx] prime r) :
    Γ ⊢[PRAAx] integralRect r (shiftPermInvMat p q) (p + q) (p + q) := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hr] using
    [subst_cell, subst_integral, subst_shiftPermInvMat, AnalyticNumberTheory.Fermat.subst_prime]
  have hk := shiftPermIdx_lt_bound _ _ _ hj
  exact integral_congr (.eqRefl _)
    ((identityMat_at _ _ _ hi hk).eqTrans (shiftPermInvMat_at _ _ _ _ hi hj).eqSymm)
    (integralRect_at (integralRect_identityMat _ _ hr) hi hk)

theorem shiftPermMat_unimodular (r p q : PTm n) (hr : Γ ⊢[PRAAx] prime r) :
    Γ ⊢[PRAAx] unimodular r (shiftPermMat p q) (shiftPermInvMat p q) (p + q) :=
  .andI (integralRect_shiftPermMat r p q hr)
    (.andI (integralRect_shiftPermInvMat r p q hr)
      (.andI (shiftPerm_inv p q) (shiftPerm_inv_left p q)))

private def zeroUpperRightRow (M p q i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    rationalEq (cell (Syn.shift M) (Syn.shift i) (Syn.shift p + var 0)) scalarZero)

ipra_subst zeroUpperRightRow [subst_lt, subst_rationalEq, subst_cell, subst_scalarZero,
  PTm.subst_add, Syn.subst_shift, Syn.shift_subst]

/-- Predicate stating that the upper-right `p × q` block `[0..p) × [p..p+q)` of `M` is zero. -/
def zeroUpperRight (M p q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift p) ⟶
    zeroUpperRightRow (Syn.shift M) (Syn.shift p) (Syn.shift q) (var 0))

ipra_subst zeroUpperRight [subst_zeroUpperRightRow, subst_lt, Syn.subst_shift, Syn.shift_subst]

theorem zeroUpperRight_at {M p q i j : PTm n} (h : Γ ⊢[PRAAx] zeroUpperRight M p q)
    (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] rationalEq (cell M i (p + j)) scalarZero := by
  have row : Γ ⊢[PRAAx] zeroUpperRightRow M p q i := by
    ipra_elim h at i with [hi] using [zeroUpperRight]
  ipra_elim row at j with [hj] using [zeroUpperRightRow]

theorem matEq_blockLowerTri_of_zeroUpperRight (M p q : PTm n)
    (hzero : Γ ⊢[PRAAx] zeroUpperRight M p q) :
    Γ ⊢[PRAAx] matEq M
      (blockLowerTri (subMat M zero zero p p) (subMat M p zero q p) (subMat M p p q q) p q)
      (p + q) (p + q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hzero] using
    [subst_cell, subst_rationalEq, subst_zeroUpperRight, subst_blockLowerTri, subst_subMat]
  ipra_scope [i, j] _ _ shifting [p]
  ipra_cases (lt_or_le i p') as [top, bottom] with [hi, hj, hzero]
  · ipra_cases (lt_or_le j p') as [left, right] with [top, hj, hzero]
    · refine rationalEq_of_eq (Prf.eqSymm ?_)
      exact ipra_chain [blockLowerTri_tl _ _ _ _ _ _ _ top left, subMat_at _ _ _ _ _ _ _ top left,
        cell_congr (.eqRefl _) (zero_add i) (zero_add j)]
    · have hjq := Order.monus_lt_of_le_of_lt_add right hj
      exact rationalEq_of_lookups (cell_congr (.eqRefl _) (.eqRefl _) (eq_add_of_le right))
        (blockLowerTri_tr _ _ _ _ _ _ _ top right hj) (zeroUpperRight_at hzero top hjq)
  · have hiq := Order.monus_lt_of_le_of_lt_add bottom hi
    refine rationalEq_of_eq (Prf.eqSymm ?_)
    ipra_cases (lt_or_le j p') as [left, right] with [bottom, hi, hj, hiq]
    · exact ipra_chain [blockLowerTri_bl _ _ _ _ _ _ _ bottom hi left, subMat_at _ _ _ _ _ _ _ hiq left,
        cell_congr (.eqRefl _) (eq_add_of_le bottom).eqSymm (zero_add j)]
    · have hjq := Order.monus_lt_of_le_of_lt_add right hj
      exact ipra_chain [blockLowerTri_br _ _ _ _ _ _ _ bottom hi right hj, subMat_at _ _ _ _ _ _ _ hiq hjq,
        cell_congr (.eqRefl _) (eq_add_of_le bottom).eqSymm (eq_add_of_le right).eqSymm]

theorem determinant_blockUpperRight_zero (M p q : PTm n)
    (hzero : Γ ⊢[PRAAx] zeroUpperRight M p q) :
    Γ ⊢[PRAAx] rationalEq (determinant M (p + q))
      (multiply (determinant (subMat M zero zero p p) p) (determinant (subMat M p p q q) q)) :=
  rationalEq_trans (determinant_congr_matEq _ _ (p + q) (matEq_blockLowerTri_of_zeroUpperRight M p q hzero))
    (determinant_blockLowerTri (subMat M zero zero p p) (subMat M p zero q p) (subMat M p p q q) p q)

theorem determinant_blockUpperRight_zero_val (r M p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hzero : Γ ⊢[PRAAx] zeroUpperRight M p q)
    (hTL : Γ ⊢[PRAAx] nonzero (determinant (subMat M zero zero p p) p))
    (hBR : Γ ⊢[PRAAx] nonzero (determinant (subMat M p p q q) q)) :
    Γ ⊢[PRAAx] nonzero (determinant M (p + q)) ⋏
      ZT.eq (value r (determinant M (p + q)))
        (value r (determinant (subMat M zero zero p p) p) +
         value r (determinant (subMat M p p q q) q)) := by
  let TL := subMat M zero zero p p
  let BR := subMat M p p q q
  have vm := value_multiply r (determinant TL p) (determinant BR q) hr hTL hBR
  have hc := congr_value r (determinant M (p + q)) (multiply (determinant TL p) (determinant BR q))
    hr vm.andE₁ (determinant_blockUpperRight_zero M p q hzero)
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq vm.andE₂
  rw [eC, eM]

theorem determinant_blockUpperRight_zero_val_eq (r M p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hzero : Γ ⊢[PRAAx] zeroUpperRight M p q)
    (hM : Γ ⊢[PRAAx] nonzero (determinant M (p + q))) :
    Γ ⊢[PRAAx]
      (nonzero (determinant (subMat M zero zero p p) p) ⋏
       nonzero (determinant (subMat M p p q q) q)) ⋏
      ZT.eq (value r (determinant M (p + q)))
        (value r (determinant (subMat M zero zero p p) p) +
         value r (determinant (subMat M p p q q) q)) := by
  let TL := subMat M zero zero p p
  let BR := subMat M p p q q
  have hEq := determinant_blockUpperRight_zero M p q hzero
  have hMulNz := nonzero_of_rationalEq hM (rationalEq_symm hEq)
  have hBlocks := (nonzero_multiply_iff (determinant TL p) (determinant BR q)).iffMp hMulNz
  have hVal := determinant_blockUpperRight_zero_val r M p q hr hzero hBlocks.andE₁ hBlocks.andE₂
  exact .andI hBlocks hVal.andE₂

theorem determinant_blockUpperRight_zero_floor (r M p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hzero : Γ ⊢[PRAAx] zeroUpperRight M p q)
    (hM : Γ ⊢[PRAAx] nonzero (determinant M (p + q)))
    (hBRint : Γ ⊢[PRAAx] integralRect r (subMat M p p q q) q q) :
    Γ ⊢[PRAAx]
      (nonzero (determinant (subMat M zero zero p p) p) ⋏
       nonzero (determinant (subMat M p p q q) q)) ⋏
      zle (value r (determinant (subMat M zero zero p p) p)) (value r (determinant M (p + q))) := by
  let TL := subMat M zero zero p p
  let BR := subMat M p p q q
  have hVE := determinant_blockUpperRight_zero_val_eq r M p q hr hzero hM
  have hBRnonneg := integral_nonnegative r BR q hr (RationalMatrixAlgebra.integralMatrix_of_integralRect hBRint)
  have hLe : Γ ⊢[PRAAx] zle (value r (determinant TL p)) (value r (determinant M (p + q))) :=
    zle_congr
      (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring))
      (ZT.derive (ZT.toZ_eq hVE.andE₂).symm)
      (zle_add (zle_refl (value r (determinant TL p))) hBRnonneg)
  exact .andI hVE.andE₁ hLe

/-! ## Axiom Verification -/

#print axioms zeroMat_at
#print axioms wellFormedRect_zeroMat
#print axioms integralRect_zeroMat
#print axioms matNeg_at
#print axioms matNeg_congr_matEq
#print axioms wellFormedRect_matNeg
#print axioms integralRect_matNeg
#print axioms matAdd_at
#print axioms matAdd_congr_matEq
#print axioms wellFormedRect_matAdd
#print axioms integralRect_matAdd
#print axioms matAdd_zero_left
#print axioms matAdd_zero_right
#print axioms matAdd_neg_cancel
#print axioms matAdd_comm
#print axioms matAdd_assoc
#print axioms matEq_hcatMat
#print axioms matEq_vcatMat
#print axioms matEq_blockDiagMat
#print axioms matMul_zero_left
#print axioms matMul_zero_right
#print axioms transpose_zeroMat
#print axioms transpose_subMat
#print axioms transpose_vcatMat
#print axioms transpose_hcatMat
#print axioms transpose_blockDiagMat
#print axioms matMul_vcat_left
#print axioms matMul_blockDiag_vcat
#print axioms matMul_hcat_vcat
#print axioms blockLowerTri_tl
#print axioms blockLowerTri_tr
#print axioms blockLowerTri_bl
#print axioms blockLowerTri_br
#print axioms blockUpperTri_tl
#print axioms blockUpperTri_tr
#print axioms blockUpperTri_bl
#print axioms blockUpperTri_br
#print axioms matEq_blockLowerTri
#print axioms matEq_blockUpperTri
#print axioms integralRect_blockLowerTri
#print axioms integralRect_blockUpperTri
#print axioms transpose_blockUpperTri
#print axioms transpose_blockLowerTri
#print axioms matMul_blockDiag_blockLowerTri
#print axioms matMul_blockLowerTri_blockDiag
#print axioms determinant_transpose
#print axioms determinant_conj_inv
#print axioms determinant_blockShear
#print axioms determinant_blockLowerTri_id_left
#print axioms determinant_blockLowerTri_id_right
#print axioms determinant_blockLowerTri
#print axioms determinant_blockUpperTri
#print axioms determinant_blockLowerTri_val
#print axioms determinant_blockUpperTri_val
#print axioms determinant_blockLowerTri_diag
#print axioms transpose_shiftPermMat
#print axioms transpose_shiftPermInvMat
#print axioms shiftPerm_cancel_left
#print axioms shiftPerm_inv_left
#print axioms integralRect_shiftPermMat
#print axioms integralRect_shiftPermInvMat
#print axioms shiftPermMat_unimodular
#print axioms zeroUpperRight_at
#print axioms matEq_blockLowerTri_of_zeroUpperRight
#print axioms determinant_blockUpperRight_zero
#print axioms determinant_blockUpperRight_zero_val
#print axioms determinant_blockUpperRight_zero_val_eq
#print axioms determinant_blockUpperRight_zero_floor

end LeanProofs.IPRA.Analysis.RationalBlockTriangular

