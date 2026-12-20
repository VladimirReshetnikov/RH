import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Core.Chain
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianFirstBlockDeterminant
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
  (`determinant_blockLowerTri_id_left`, `determinant_blockLowerTri_id_right`,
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
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant
  (zeroAfterFirstColumn subst_zeroAfterFirstColumn tailTable subst_tailTable tail_lookup
   scalar_det_first_block)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero qadd subst_qadd qmul subst_qmul)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianTranslatedNonconstant (recode_congr)
open RationalAlgebra
  (add_congr multiply_congr add_commutative add_associative multiply_commutative multiply_associative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic
  (add negative multiply subst_add subst_negative subst_multiply add_guard negative_guard)
open RationalBlockMatrices
  (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left hcatMat_right integralRect_hcatMat
   vcatMat subst_vcatMat vcatMat_top vcatMat_bot integralRect_vcatMat blockDiagMat subst_blockDiagMat
   blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br determinant_blockDiag_id_left
   shiftPermIdx subst_shiftPermIdx shiftPermIdx_congr shiftPermIdx_lt shiftPermIdx_ge shiftPermIdx_lt_bound
   shiftPermIdx_invol shiftPermMat subst_shiftPermMat shiftPermMat_at shiftPermInvMat subst_shiftPermInvMat
   shiftPermInvMat_at matMul_shiftPerm_left matMul_shiftPermInv_right shiftPerm_inv)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalDeterminantPrimeIntegral (integral integral_add integral_negative subst_integral)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_recode rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr
  add_zero_left add_zero_right subtract_self multiply_one_left multiply_one_right)
open RationalGaussianEmbedding
  (scalarZero scalarOne subst_scalarZero subst_scalarOne embed subst_embed embed_eq_iff embed_congr
   rational_equal_of_embed embed_zero embed_one embed_add embed_multiply)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalSmith (isDiagMat diagValSum nonzero_multiply_iff determinant_diag_val)
open RationalMatrixAlgebra
  (matMul_replace_left matMul_replace_right condVal condVal_one condVal_zero subst_condVal isEq isEq_of_eq
   isEq_of_ne cell_congr matEq matEqRow matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
   rationalEq_of_lookups wellFormed_scalarZero integral_zero integral_one matMul matMul_congr
   matMul_congr_left matMul_congr_right matMul_id_left matMul_id_right matMul_cell_embedding subst_matMul
   addShiftBody addShiftBody_at qsum_split wellFormed_congr wellFormedRect wellFormedRow integralRect
   integralRectRow integralRect_intro integralRect_at integral_congr subst_integralRect identityMat
   subst_identityMat identityMat_diag identityMat_off unimodular determinant_congr determinant_congr_matEq
   determinant_matMul determinant_identityMat)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply)
open RationalPrimeValuationOrder (zle_refl zle_congr zle_add nonzero_of_rationalEq)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding
  (determinant subst_determinant determinant_embedding determinant_equality_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local arithmetic helpers -/

private theorem ipra_monus_succ_add_succ {p k : PTm n} (j : PTm n) (hk : Γ ⊢[PRAAx] le (succ k) p) :
    Γ ⊢[PRAAx] PTm.monus p (succ k) + succ j ≐ PTm.monus p k + j := by
  have h1 := natEq (eq_add_of_le (Γ := Γ) hk)
  have h2 := natEq (eq_add_of_le (Γ := Γ) (le_trans (le_succ_self k) hk))
  apply deriveNat
  simp only [Q.mk_add, Q.mk_succ, map_add, map_one] at h1 h2 ⊢
  linear_combination h2 - h1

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
  refine matEq_intro (matMul (zeroMat M K) B M K N) (zeroMat M N) M N ?_
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let K₂ := Syn.shift (Syn.shift K)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hcell := matMul_cell_embedding (Γ := Δ) (zeroMat M₂ K₂) B₂ M₂ K₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hzTerms : Δ ⊢[PRAAx] GaussianRationalMatrixFiniteSums.zeroTerms
      GaussianRationalMatrixFiniteSums.scalarBody K₂
      (GaussianRationalMatrixFiniteSums.scalarData
        (matrix (zeroMat M₂ K₂) M₂ K₂) (matrix B₂ K₂ N₂) (var 1) (var 0)) := by
    ipra_enter [hk]
    let M₃ := Syn.shift M₂
    let K₃ := Syn.shift K₂
    let N₃ := Syn.shift N₂
    let B₃ := Syn.shift B₂
    let k : PTm (n + 3) := var 0
    let i' : PTm (n + 3) := var 2
    let j' : PTm (n + 3) := var 1
    let Δ' := lt k K₃ :: Δ.map Fm.shift
    have hi' : Δ' ⊢[PRAAx] lt i' M₃ := by
      simpa only [Δ', Δ, List.map_cons, i', M₃, M₂, Fm.shift, subst_lt, Syn.shift,
        Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 1) M₂).shift.wk
    have hZ : Δ' ⊢[PRAAx] cell (matrix (zeroMat M₃ K₃) M₃ K₃) i' k ≐ qzero :=
      (matrix_lookup _ M₃ K₃ i' k hi' Prf.hyp0).eqTrans
        ((embed_congr (zeroMat_at M₃ K₃ i' k hi' Prf.hyp0)).eqTrans embed_zero)
    have hbody := GaussianRationalMatrixFiniteSums.scalar_body_at (Γ := Δ')
      (matrix (zeroMat M₃ K₃) M₃ K₃) (matrix B₃ K₃ N₃) i' j' k
    simpa only [Δ', M₃, K₃, N₃, B₃, k, i', j', Syn.shift,
      GaussianRationalMatrixFiniteSums.subst_scalarData, subst_matrix, subst_zeroMat] using
      hbody.eqTrans ((qmul_congr hZ (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left _))
  have hSumZero := GaussianRationalMatrixFiniteSums.sum_zero_of_terms (Γ := Δ) _ K₂ _ hzTerms
  have hRHS := (embed_congr (zeroMat_at (Γ := Δ) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)).eqTrans (embed_zero (Γ := Δ))
  have req := (embed_eq_iff (Γ := Δ) _ _).iffMp (hcell.eqTrans (hSumZero.eqTrans hRHS.eqSymm))
  simpa only [Δ, B₂, M₂, K₂, N₂, Syn.shift, subst_matMul, subst_zeroMat] using req

theorem matMul_zero_right (M K N A : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (zeroMat K N) M K N) (zeroMat M N) M N := by
  refine matEq_intro (matMul A (zeroMat K N) M K N) (zeroMat M N) M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let K₂ := Syn.shift (Syn.shift K)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hcell := matMul_cell_embedding (Γ := Δ) A₂ (zeroMat K₂ N₂) M₂ K₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hzTerms : Δ ⊢[PRAAx] GaussianRationalMatrixFiniteSums.zeroTerms
      GaussianRationalMatrixFiniteSums.scalarBody K₂
      (GaussianRationalMatrixFiniteSums.scalarData
        (matrix A₂ M₂ K₂) (matrix (zeroMat K₂ N₂) K₂ N₂) (var 1) (var 0)) := by
    ipra_enter [hk]
    let M₃ := Syn.shift M₂
    let K₃ := Syn.shift K₂
    let N₃ := Syn.shift N₂
    let A₃ := Syn.shift A₂
    let k : PTm (n + 3) := var 0
    let i' : PTm (n + 3) := var 2
    let j' : PTm (n + 3) := var 1
    let Δ' := lt k K₃ :: Δ.map Fm.shift
    have hj' : Δ' ⊢[PRAAx] lt j' N₃ := by
      simpa only [Δ', Δ, List.map_cons, j', N₃, N₂, Fm.shift, subst_lt, Syn.shift,
        Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) N₂).shift.wk
    have hZ : Δ' ⊢[PRAAx] cell (matrix (zeroMat K₃ N₃) K₃ N₃) k j' ≐ qzero :=
      (matrix_lookup _ K₃ N₃ k j' Prf.hyp0 hj').eqTrans
        ((embed_congr (zeroMat_at K₃ N₃ k j' Prf.hyp0 hj')).eqTrans embed_zero)
    have hbody := GaussianRationalMatrixFiniteSums.scalar_body_at (Γ := Δ')
      (matrix A₃ M₃ K₃) (matrix (zeroMat K₃ N₃) K₃ N₃) i' j' k
    simpa only [Δ', M₃, K₃, N₃, A₃, k, i', j', Syn.shift,
      GaussianRationalMatrixFiniteSums.subst_scalarData, subst_matrix, subst_zeroMat] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hZ).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right _))
  have hSumZero := GaussianRationalMatrixFiniteSums.sum_zero_of_terms (Γ := Δ) _ K₂ _ hzTerms
  have hRHS := (embed_congr (zeroMat_at (Γ := Δ) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)).eqTrans (embed_zero (Γ := Δ))
  have req := (embed_eq_iff (Γ := Δ) _ _).iffMp (hcell.eqTrans (hSumZero.eqTrans hRHS.eqSymm))
  simpa only [Δ, A₂, M₂, K₂, N₂, Syn.shift, subst_matMul, subst_zeroMat] using req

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

theorem transpose_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (identityMat m) m m) (identityMat m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_transpose, subst_identityMat]
  ipra_scope [i, j] _ _
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  ipra_cases (eq_or_ne i j) as [he, hne] with [hi, hj]
  · exact (identityMat_diag _ _ _ hj hi he.eqSymm).eqTrans (identityMat_diag _ _ _ hi hj he).eqSymm
  · exact (identityMat_off _ _ _ hj hi (Order.ne_symm hne)).eqTrans
      (identityMat_off _ _ _ hi hj hne).eqSymm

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
  -- Apply the vertical concatenation law to the transposed blocks.
  refine matEq_trans (transpose_congr_matEq (matEq_hcatMat
    (matEq_symm (transpose_transpose A M P)) (matEq_symm (transpose_transpose B M Q)))) ?_
  refine matEq_trans (transpose_congr_matEq (matEq_symm
    (transpose_vcatMat (transpose A M P) (transpose B M Q) P Q M))) ?_
  exact transpose_transpose _ _ _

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
  have h1 := transpose_matMul (Γ := Γ) (vcatMat A B P Q K) C (P + Q) K N
  have h2 := matMul_congr_right (Γ := Γ) (transpose C K N) N K (P + Q) (transpose_vcatMat A B P Q K)
  have h3 := matMul_hcat_right (Γ := Γ) (transpose C K N) (transpose A P K) (transpose B Q K) N K P Q
  have h4 := matEq_hcatMat (Γ := Γ) (matEq_symm (transpose_matMul (Γ := Γ) A C P K N))
    (matEq_symm (transpose_matMul (Γ := Γ) B C Q K N))
  have h5 := matEq_symm (Γ := Γ) (transpose_vcatMat (matMul A C P K N) (matMul B C Q K N) P Q N)
  have htEq := matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matEq_trans h4 h5)))
  exact matEq_trans (matEq_symm (transpose_transpose (matMul (vcatMat A B P Q K) C (P + Q) K N) (P + Q) N))
    (matEq_trans (transpose_congr_matEq htEq)
      (transpose_transpose (vcatMat (matMul A C P K N) (matMul B C Q K N) P Q N) (P + Q) N))

theorem matMul_blockDiag_vcat (U V T1 T2 p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockDiagMat U V p q) (vcatMat T1 T2 p q N) (p + q) (p + q) N)
      (vcatMat (matMul U T1 p p N) (matMul V T2 q q N) p q N) (p + q) N := by
  have h1 := transpose_matMul (Γ := Γ) (blockDiagMat U V p q) (vcatMat T1 T2 p q N) (p + q) (p + q) N
  have h2 := matMul_congr_left (Γ := Γ) (transpose (blockDiagMat U V p q) (p + q) (p + q)) N (p + q) (p + q)
    (transpose_vcatMat T1 T2 p q N)
  have h3 := matMul_congr_right (Γ := Γ) (hcatMat (transpose T1 p N) (transpose T2 q N) N p q) N (p + q) (p + q)
    (transpose_blockDiagMat U V p q)
  have h4 := matMul_hcat_blockDiag (Γ := Γ) (transpose T1 p N) (transpose T2 q N)
    (transpose U p p) (transpose V q q) N p q
  have h5 := matEq_hcatMat (Γ := Γ) (matEq_symm (transpose_matMul (Γ := Γ) U T1 p p N))
    (matEq_symm (transpose_matMul (Γ := Γ) V T2 q q N))
  have h6 := matEq_symm (Γ := Γ) (transpose_vcatMat (matMul U T1 p p N) (matMul V T2 q q N) p q N)
  have htEq := matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matEq_trans h4 (matEq_trans h5 h6))))
  exact matEq_trans (matEq_symm (transpose_transpose (matMul (blockDiagMat U V p q) (vcatMat T1 T2 p q N) (p + q) (p + q) N) (p + q) N))
    (matEq_trans (transpose_congr_matEq htEq)
      (transpose_transpose (vcatMat (matMul U T1 p p N) (matMul V T2 q q N) p q N) (p + q) N))

theorem matMul_hcat_vcat (A1 A2 B1 B2 M p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A1 A2 M p q) (vcatMat B1 B2 p q N) M (p + q) N)
      (matAdd (matMul A1 B1 M p N) (matMul A2 B2 M q N) M N) M N := by
  refine matEq_intro (matMul (hcatMat A1 A2 M p q) (vcatMat B1 B2 p q N) M (p + q) N)
    (matAdd (matMul A1 B1 M p N) (matMul A2 B2 M q N) M N) M N ?_
  let A1₂ := Syn.shift (Syn.shift A1)
  let A2₂ := Syn.shift (Syn.shift A2)
  let B1₂ := Syn.shift (Syn.shift B1)
  let B2₂ := Syn.shift (Syn.shift B2)
  let M₂ := Syn.shift (Syn.shift M)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let N₂ := Syn.shift (Syn.shift N)
  let X₂ := hcatMat A1₂ A2₂ M₂ p₂ q₂
  let Y₂ := vcatMat B1₂ B2₂ p₂ q₂ N₂
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hCell := matMul_cell_embedding (Γ := Δ) X₂ Y₂ M₂ (p₂ + q₂) N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hSplit := qsum_split (Γ := Δ) GaussianRationalMatrixFiniteSums.scalarBody p₂ q₂
    (GaussianRationalMatrixFiniteSums.scalarData
      (matrix X₂ M₂ (p₂ + q₂)) (matrix Y₂ (p₂ + q₂) N₂) (var 1) (var 0))
  have hHead : Δ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum GaussianRationalMatrixFiniteSums.scalarBody p₂
        (GaussianRationalMatrixFiniteSums.scalarData
          (matrix X₂ M₂ (p₂ + q₂)) (matrix Y₂ (p₂ + q₂) N₂) (var 1) (var 0)) ≐
      GaussianRationalMatrixFiniteSums.scalarDot (matrix A1₂ M₂ p₂) (matrix B1₂ p₂ N₂) p₂ (var 1) (var 0) := by
    unfold GaussianRationalMatrixFiniteSums.scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ p₂ _ _ ?_
    ipra_enter [hk]
    let A1₃ := Syn.shift A1₂; let A2₃ := Syn.shift A2₂
    let B1₃ := Syn.shift B1₂; let B2₃ := Syn.shift B2₂
    let M₃ := Syn.shift M₂; let p₃ := Syn.shift p₂; let q₃ := Syn.shift q₂; let N₃ := Syn.shift N₂
    let k : PTm (n + 3) := var 0
    let i' : PTm (n + 3) := var 2
    let j' : PTm (n + 3) := var 1
    let Δ' := lt k p₃ :: Δ.map Fm.shift
    have hi' : Δ' ⊢[PRAAx] lt i' M₃ := by
      simpa only [Δ', Δ, List.map_cons, i', M₃, M₂, Fm.shift, subst_lt, Syn.shift,
        Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 1) M₂).shift.wk
    have hj' : Δ' ⊢[PRAAx] lt j' N₃ := by
      simpa only [Δ', Δ, List.map_cons, j', N₃, N₂, Fm.shift, subst_lt, Syn.shift,
        Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) N₂).shift.wk
    have hkTot : Δ' ⊢[PRAAx] lt k (p₃ + q₃) := Order.lt_add_right q₃ Prf.hyp0
    have hX : Δ' ⊢[PRAAx]
        cell (matrix (hcatMat A1₃ A2₃ M₃ p₃ q₃) M₃ (p₃ + q₃)) i' k ≐ cell (matrix A1₃ M₃ p₃) i' k :=
      (matrix_lookup _ M₃ (p₃ + q₃) i' k hi' hkTot).eqTrans
        ((embed_congr (hcatMat_left A1₃ A2₃ M₃ p₃ q₃ i' k hi' Prf.hyp0)).eqTrans
          (matrix_lookup _ M₃ p₃ i' k hi' Prf.hyp0).eqSymm)
    have hY : Δ' ⊢[PRAAx]
        cell (matrix (vcatMat B1₃ B2₃ p₃ q₃ N₃) (p₃ + q₃) N₃) k j' ≐ cell (matrix B1₃ p₃ N₃) k j' :=
      (matrix_lookup _ (p₃ + q₃) N₃ k j' hkTot hj').eqTrans
        ((embed_congr (vcatMat_top B1₃ B2₃ p₃ q₃ N₃ k j' Prf.hyp0 hj')).eqTrans
          (matrix_lookup _ p₃ N₃ k j' Prf.hyp0 hj').eqSymm)
    have hL := GaussianRationalMatrixFiniteSums.scalar_body_at (Γ := Δ')
      (matrix (hcatMat A1₃ A2₃ M₃ p₃ q₃) M₃ (p₃ + q₃)) (matrix (vcatMat B1₃ B2₃ p₃ q₃ N₃) (p₃ + q₃) N₃) i' j' k
    have hR := GaussianRationalMatrixFiniteSums.scalar_body_at (Γ := Δ')
      (matrix A1₃ M₃ p₃) (matrix B1₃ p₃ N₃) i' j' k
    simpa only [Δ', X₂, Y₂, A1₃, A2₃, B1₃, B2₃, M₃, p₃, q₃, N₃, k, i', j', Syn.shift,
      GaussianRationalMatrixFiniteSums.subst_scalarData, subst_matrix, subst_hcatMat,
      subst_vcatMat, PTm.subst_add] using hL.eqTrans ((qmul_congr hX hY).eqTrans hR.eqSymm)
  have hTail : Δ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum (addShiftBody GaussianRationalMatrixFiniteSums.scalarBody) q₂
        (pairT p₂ (GaussianRationalMatrixFiniteSums.scalarData
          (matrix X₂ M₂ (p₂ + q₂)) (matrix Y₂ (p₂ + q₂) N₂) (var 1) (var 0))) ≐
      GaussianRationalMatrixFiniteSums.scalarDot (matrix A2₂ M₂ q₂) (matrix B2₂ q₂ N₂) q₂ (var 1) (var 0) := by
    unfold GaussianRationalMatrixFiniteSums.scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ q₂ _ _ ?_
    ipra_enter [hk]
    let A1₃ := Syn.shift A1₂; let A2₃ := Syn.shift A2₂
    let B1₃ := Syn.shift B1₂; let B2₃ := Syn.shift B2₂
    let M₃ := Syn.shift M₂; let p₃ := Syn.shift p₂; let q₃ := Syn.shift q₂; let N₃ := Syn.shift N₂
    let k : PTm (n + 3) := var 0
    let i' : PTm (n + 3) := var 2
    let j' : PTm (n + 3) := var 1
    let Δ' := lt k q₃ :: Δ.map Fm.shift
    have hi' : Δ' ⊢[PRAAx] lt i' M₃ := by
      simpa only [Δ', Δ, List.map_cons, i', M₃, M₂, Fm.shift, subst_lt, Syn.shift,
        Syn.subst_var, Fin.succ_one_eq_two] using (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 1) M₂).shift.wk
    have hj' : Δ' ⊢[PRAAx] lt j' N₃ := by
      simpa only [Δ', Δ, List.map_cons, j', N₃, N₂, Fm.shift, subst_lt, Syn.shift,
        Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) N₂).shift.wk
    have hpkTot : Δ' ⊢[PRAAx] lt (p₃ + k) (p₃ + q₃) := Order.add_lt_add_left _ Prf.hyp0
    have hm : Δ' ⊢[PRAAx] PTm.monus (p₃ + k) p₃ ≐ k := add_monus' k p₃
    have hX : Δ' ⊢[PRAAx]
        cell (matrix (hcatMat A1₃ A2₃ M₃ p₃ q₃) M₃ (p₃ + q₃)) i' (p₃ + k) ≐ cell (matrix A2₃ M₃ q₃) i' k :=
      (matrix_lookup _ M₃ (p₃ + q₃) i' (p₃ + k) hi' hpkTot).eqTrans
        ((embed_congr ((hcatMat_right A1₃ A2₃ M₃ p₃ q₃ i' (p₃ + k) hi' (le_add_right p₃ k) hpkTot).eqTrans
          (cell_congr (.eqRefl A2₃) (.eqRefl i') hm))).eqTrans
          (matrix_lookup _ M₃ q₃ i' k hi' Prf.hyp0).eqSymm)
    have hY : Δ' ⊢[PRAAx]
        cell (matrix (vcatMat B1₃ B2₃ p₃ q₃ N₃) (p₃ + q₃) N₃) (p₃ + k) j' ≐ cell (matrix B2₃ q₃ N₃) k j' :=
      (matrix_lookup _ (p₃ + q₃) N₃ (p₃ + k) j' hpkTot hj').eqTrans
        ((embed_congr ((vcatMat_bot B1₃ B2₃ p₃ q₃ N₃ (p₃ + k) j' (le_add_right p₃ k) hpkTot hj').eqTrans
          (cell_congr (.eqRefl B2₃) hm (.eqRefl j')))).eqTrans
          (matrix_lookup _ q₃ N₃ k j' Prf.hyp0 hj').eqSymm)
    have hAd := addShiftBody_at (Γ := Δ') GaussianRationalMatrixFiniteSums.scalarBody p₃ k
      (GaussianRationalMatrixFiniteSums.scalarData
        (matrix (hcatMat A1₃ A2₃ M₃ p₃ q₃) M₃ (p₃ + q₃)) (matrix (vcatMat B1₃ B2₃ p₃ q₃ N₃) (p₃ + q₃) N₃) i' j')
    have hL := GaussianRationalMatrixFiniteSums.scalar_body_at (Γ := Δ')
      (matrix (hcatMat A1₃ A2₃ M₃ p₃ q₃) M₃ (p₃ + q₃)) (matrix (vcatMat B1₃ B2₃ p₃ q₃ N₃) (p₃ + q₃) N₃) i' j' (p₃ + k)
    have hR := GaussianRationalMatrixFiniteSums.scalar_body_at (Γ := Δ')
      (matrix A2₃ M₃ q₃) (matrix B2₃ q₃ N₃) i' j' k
    simpa only [Δ', X₂, Y₂, A1₃, A2₃, B1₃, B2₃, M₃, p₃, q₃, N₃, k, i', j', Syn.shift, subst_pairT,
      GaussianRationalMatrixFiniteSums.subst_scalarData, subst_matrix, subst_hcatMat,
      subst_vcatMat, PTm.subst_add] using
      hAd.eqTrans (hL.eqTrans ((qmul_congr hX hY).eqTrans hR.eqSymm))
  have hE1 := matMul_cell_embedding (Γ := Δ) A1₂ B1₂ M₂ p₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hE2 := matMul_cell_embedding (Γ := Δ) A2₂ B2₂ M₂ q₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hLHS : Δ ⊢[PRAAx]
      embed (cell (matMul X₂ Y₂ M₂ (p₂ + q₂) N₂) (var 1) (var 0)) ≐
      qadd (embed (cell (matMul A1₂ B1₂ M₂ p₂ N₂) (var 1) (var 0)))
        (embed (cell (matMul A2₂ B2₂ M₂ q₂ N₂) (var 1) (var 0))) :=
    hCell.eqTrans (hSplit.eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr (hHead.eqTrans hE1.eqSymm) (hTail.eqTrans hE2.eqSymm)))
  have hRHS := (embed_congr (matAdd_at (Γ := Δ) (matMul A1₂ B1₂ M₂ p₂ N₂) (matMul A2₂ B2₂ M₂ q₂ N₂)
    M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)).eqTrans (embed_add _ _)
  have req := (embed_eq_iff (Γ := Δ) _ _).iffMp (hLHS.eqTrans hRHS.eqSymm)
  simpa only [Δ, X₂, Y₂, A1₂, A2₂, B1₂, B2₂, M₂, p₂, q₂, N₂, Syn.shift, subst_matMul,
    subst_hcatMat, subst_vcatMat, subst_matAdd, PTm.subst_add] using req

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
  refine matEq_intro (transpose (blockUpperTri A C B p q) (p + q) (p + q))
    (blockLowerTri (transpose A p p) (transpose C p q) (transpose B q q) p q) (p + q) (p + q) ?_
  let A₂ := Syn.shift (Syn.shift A)
  let C₂ := Syn.shift (Syn.shift C)
  let B₂ := Syn.shift (Syn.shift B)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have ht : Δ ⊢[PRAAx] cell (transpose (blockUpperTri A₂ C₂ B₂ p₂ q₂) (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0) ≐
      cell (blockUpperTri A₂ C₂ B₂ p₂ q₂) (var 0) (var 1) :=
    transpose_lookup (blockUpperTri A₂ C₂ B₂ p₂ q₂) (p₂ + q₂) (p₂ + q₂) (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have eq : Δ ⊢[PRAAx] cell (transpose (blockUpperTri A₂ C₂ B₂ p₂ q₂) (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0) ≐
      cell (blockLowerTri (transpose A₂ p₂ p₂) (transpose C₂ p₂ q₂) (transpose B₂ q₂ q₂) p₂ q₂) (var 1) (var 0) := by
    refine .orE (lt_or_le (var 1) p₂) ?_ ?_
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · exact ht.wk.wk.eqTrans ((blockUpperTri_tl A₂ C₂ B₂ p₂ q₂ (var 0) (var 1) Prf.hyp0 Prf.hyp0.wk).eqTrans
          ((transpose_lookup A₂ p₂ p₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0).eqSymm.eqTrans
            (blockLowerTri_tl (transpose A₂ p₂ p₂) (transpose C₂ p₂ q₂) (transpose B₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0).eqSymm))
      · exact ht.wk.wk.eqTrans ((blockUpperTri_bl A₂ C₂ B₂ p₂ q₂ (var 0) (var 1) Prf.hyp0 Prf.hyp0.wk.wk Prf.hyp0.wk).eqTrans
          (blockLowerTri_tr (transpose A₂ p₂ p₂) (transpose C₂ p₂ q₂) (transpose B₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk).eqSymm)
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δbl := lt (var 0) p₂ :: le p₂ (var 1) :: Δ
        have hiq : Δbl ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          Order.monus_lt_of_le_of_lt_add Prf.hyp0.wk Prf.hyp1.wk.wk
        exact ht.wk.wk.eqTrans ((blockUpperTri_tr A₂ C₂ B₂ p₂ q₂ (var 0) (var 1) Prf.hyp0 Prf.hyp0.wk Prf.hyp1.wk.wk).eqTrans
          ((transpose_lookup C₂ p₂ q₂ (PTm.monus (var 1) p₂) (var 0) hiq Prf.hyp0).eqSymm.eqTrans
            (blockLowerTri_bl (transpose A₂ p₂ p₂) (transpose C₂ p₂ q₂) (transpose B₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0).eqSymm))
      · let Δbr := le p₂ (var 0) :: le p₂ (var 1) :: Δ
        have hiq : Δbr ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          Order.monus_lt_of_le_of_lt_add Prf.hyp0.wk Prf.hyp1.wk.wk
        have hjq : Δbr ⊢[PRAAx] lt (PTm.monus (var 0) p₂) q₂ :=
          Order.monus_lt_of_le_of_lt_add Prf.hyp0 Prf.hyp0.wk.wk
        exact ht.wk.wk.eqTrans ((blockUpperTri_br A₂ C₂ B₂ p₂ q₂ (var 0) (var 1) Prf.hyp0 Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp1.wk.wk).eqTrans
          ((transpose_lookup B₂ q₂ q₂ (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) hiq hjq).eqSymm.eqTrans
            (blockLowerTri_br (transpose A₂ p₂ p₂) (transpose C₂ p₂ q₂) (transpose B₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk).eqSymm))
  simpa only [Δ, A₂, C₂, B₂, p₂, q₂, Syn.shift, subst_transpose, subst_blockUpperTri,
    subst_blockLowerTri, PTm.subst_add] using rationalEq_of_eq eq

theorem transpose_blockLowerTri (A C B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (blockLowerTri A C B p q) (p + q) (p + q))
      (blockUpperTri (transpose A p p) (transpose C q p) (transpose B q q) p q) (p + q) (p + q) := by
  have hU := transpose_congr_matEq (transpose_blockUpperTri (Γ := Γ) (transpose A p p) (transpose C q p) (transpose B q q) p q)
  have h1 := transpose_congr_matEq (matEq_blockLowerTri (transpose_transpose (Γ := Γ) A p p)
    (transpose_transpose C q p) (transpose_transpose B q q))
  have h2 := transpose_transpose (Γ := Γ) (blockUpperTri (transpose A p p) (transpose C q p) (transpose B q q) p q) (p + q) (p + q)
  exact ipra_chain matEq_trans [matEq_symm h1, matEq_symm hU, h2]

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
    Γ ⊢[PRAAx] rationalEq (determinant (matMul (matMul P M m m m) Q m m m) m) (determinant M m) := by
  have d1 := rationalEq_trans (determinant_matMul (Γ := Γ) (matMul P M m m m) Q m)
    (rationalEq_multiply_congr (determinant_matMul (Γ := Γ) P M m) (rationalEq_refl (determinant Q m)))
  have eqMul : Γ ⊢[PRAAx] multiply (multiply (determinant P m) (determinant M m)) (determinant Q m) ≐
      multiply (determinant M m) (multiply (determinant P m) (determinant Q m)) :=
    (multiply_congr (multiply_commutative (determinant P m) (determinant M m)) (.eqRefl _)).eqTrans
      (multiply_associative (determinant M m) (determinant P m) (determinant Q m))
  have dPQ := rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) P Q m))
    (rationalEq_trans (determinant_congr_matEq _ _ m hPQ) (determinant_identityMat m))
  exact ipra_chain rationalEq_trans [d1, rationalEq_of_eq eqMul,
    rationalEq_multiply_congr (rationalEq_refl (determinant M m)) dPQ,
    rationalEq_of_eq (multiply_one_right (determinant M m)), rationalEq_recode (determinant M m)]

private def suffixSub (C p q r : PTm n) : PTm n :=
  subMat C zero (PTm.monus p r) q r

ipra_subst suffixSub [subst_subMat, ConciseIPRA.PTm.subst_zero, PTm.subst_monus]

theorem determinant_blockLowerTri_id_left (C B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockLowerTri (identityMat p) C B p q) (p + q)) (determinant B q) := by
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let B₁ := Syn.shift B
  let C₁ := Syn.shift C
  let Lsym (r : PTm (n + 1)) : PTm (n + 1) :=
    blockLowerTri (identityMat r) (suffixSub C₁ p₁ q₁ r) B₁ r q₁
  have all : Γ ⊢[PRAAx] .all (le (var 0) p₁ ⟶
      rationalEq (determinant (Lsym (var 0)) (var 0 + q₁)) (determinant B₁ q₁)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [Lsym, p₁, q₁, B₁, C₁, Fm.subst_imp, subst_le, subst_rationalEq,
      subst_determinant, subst_blockLowerTri, subst_identityMat, subst_suffixSub, PTm.subst_add]
    · refine .impI ?_
      let Δ₀ := le zero p :: Γ
      let C₀ := suffixSub C p q zero
      let L₀ := blockLowerTri (identityMat zero) C₀ B zero q
      have hmEq : Δ₀ ⊢[PRAAx] matEq L₀ B q q := by
        refine matEq_intro L₀ B q q ?_
        let q₂ := Syn.shift (Syn.shift q)
        let B₂ := Syn.shift (Syn.shift B)
        let C₂ := Syn.shift (Syn.shift C₀)
        let L₂ := blockLowerTri (identityMat zero) C₂ B₂ zero q₂
        let Δ' := lt (var 0) q₂ :: lt (var 1) q₂ :: Δ₀.map (Fm.shift ∘ Fm.shift)
        have hi0 : Δ' ⊢[PRAAx] le zero (var 1) := zero_le (var 1)
        have hj0 : Δ' ⊢[PRAAx] le zero (var 0) := zero_le (var 0)
        have hiAdd : Δ' ⊢[PRAAx] lt (var 1) (zero + q₂) :=
          lt_congr (.eqRefl _) (zero_add q₂).eqSymm Prf.hyp1
        have hjAdd : Δ' ⊢[PRAAx] lt (var 0) (zero + q₂) :=
          lt_congr (.eqRefl _) (zero_add q₂).eqSymm Prf.hyp0
        have step : Δ' ⊢[PRAAx] cell L₂ (var 1) (var 0) ≐ cell B₂ (var 1) (var 0) :=
          (blockLowerTri_br (identityMat zero) C₂ B₂ zero q₂ (var 1) (var 0)
            hi0 hiAdd hj0 hjAdd).eqTrans
            (cell_congr (.eqRefl B₂) (monus_zero (var 1)) (monus_zero (var 0)))
        simpa only [Δ', L₂, L₀, C₂, C₀, B₂, q₂, Syn.shift, subst_blockLowerTri,
          subst_identityMat, subst_suffixSub, ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq step
      have hDetCongr : Δ₀ ⊢[PRAAx] rationalEq (determinant L₀ (zero + q)) (determinant L₀ q) :=
        rationalEq_of_eq (determinant_congr (Γ := Δ₀) (.eqRefl L₀) (zero_add q))
      exact rationalEq_trans hDetCongr (determinant_congr_matEq L₀ B q hmEq)
    · refine .impI ?_
      let Δ := le (succ (var 0)) p₁ ::
        (le (var 0) p₁ ⟶ rationalEq (determinant (Lsym (var 0)) (var 0 + q₁)) (determinant B₁ q₁)) ::
        Γ.map Fm.shift
      let k : PTm (n + 1) := var 0
      let L := blockLowerTri (identityMat (succ k)) (suffixSub C₁ p₁ q₁ (succ k)) B₁ (succ k) q₁
      let L' := blockLowerTri (identityMat k) (suffixSub C₁ p₁ q₁ k) B₁ k q₁
      let m := k + q₁
      let M := matrix L (succ m) (succ m)
      have hk : Δ ⊢[PRAAx] le (succ k) p₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] rationalEq (determinant L' (k + q₁)) (determinant B₁ q₁) :=
        Prf.hyp1.impE (le_trans (le_succ_self k) hk)
      have hmS : Δ ⊢[PRAAx] succ k + q₁ ≐ succ m := succ_add k q₁
      have hzeros : Δ ⊢[PRAAx] zeroAfterFirstColumn M m zero := by
        unfold zeroAfterFirstColumn
        refine .allI (.impI ?_)
        let Δ' := lt (var 0) (Syn.shift m) :: Δ.map Fm.shift
        let j : PTm (n + 2) := var 0
        let k' : PTm (n + 2) := var 1
        let p₂ := Syn.shift p₁
        let q₂ := Syn.shift q₁
        let B₂ := Syn.shift B₁
        let C₂ := Syn.shift C₁
        let L₂ := blockLowerTri (identityMat (succ k')) (suffixSub C₂ p₂ q₂ (succ k')) B₂ (succ k') q₂
        let m₂ := Syn.shift m
        have hmS' : Δ' ⊢[PRAAx] succ k' + q₂ ≐ succ m₂ := by
          simpa only [m₂, m, k', k, q₂, Syn.shift, PTm.subst_add, Syn.subst_var,
            Fin.succ_zero_eq_one] using succ_add (Γ := Δ') k' q₂
        have hjS : Δ' ⊢[PRAAx] lt (succ j) (succ m₂) := LeanProofs.IPRA.Order.succ_le_succ Prf.hyp0
        have hjTot : Δ' ⊢[PRAAx] lt (succ j) (succ k' + q₂) := lt_congr (.eqRefl _) hmS'.eqSymm hjS
        have hMlk : Δ' ⊢[PRAAx] cell (matrix L₂ (succ m₂) (succ m₂)) zero (succ j) ≐
            embed (cell L₂ zero (succ j)) :=
          matrix_lookup L₂ (succ m₂) (succ m₂) zero (succ j) (zero_lt_succ m₂) hjS
        have hL0 : Δ' ⊢[PRAAx] cell L₂ zero (succ j) ≐ scalarZero := by
          refine .orE (lt_or_le (succ j) (succ k')) ?_ ?_
          · have hne : (lt (succ j) (succ k') :: Δ') ⊢[PRAAx] neg ((zero : PTm (n + 2)) ≐ succ j) :=
              .impI (succ_ne_zero Prf.hyp0.eqSymm)
            exact (blockLowerTri_tl (identityMat (succ k')) (suffixSub C₂ p₂ q₂ (succ k')) B₂ (succ k') q₂
              zero (succ j) (zero_lt_succ k') Prf.hyp0).eqTrans
              (identityMat_off (succ k') zero (succ j) (zero_lt_succ k') Prf.hyp0 hne)
          · exact blockLowerTri_tr (identityMat (succ k')) (suffixSub C₂ p₂ q₂ (succ k')) B₂ (succ k') q₂
              zero (succ j) (zero_lt_succ k') Prf.hyp0 hjTot.wk
        have hRes : Δ' ⊢[PRAAx] cell (matrix L₂ (succ m₂) (succ m₂)) zero (succ j) ≐ qzero :=
          hMlk.eqTrans ((embed_congr hL0).eqTrans embed_zero)
        simpa only [Δ', M, L₂, L, k', p₂, q₂, B₂, C₂, m₂, j, k, m, Syn.shift,
          subst_matrix, subst_blockLowerTri, subst_identityMat, subst_suffixSub,
          PTm.subst_succ, PTm.subst_add, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
          Fin.succ_zero_eq_one] using hRes
      have h00 : Δ ⊢[PRAAx] cell M zero zero ≐ qone := by
        have hm0 : Δ ⊢[PRAAx] cell M zero zero ≐ embed (cell L zero zero) :=
          matrix_lookup L (succ m) (succ m) zero zero (zero_lt_succ m) (zero_lt_succ m)
        have hL00 : Δ ⊢[PRAAx] cell L zero zero ≐ scalarOne :=
          (blockLowerTri_tl (identityMat (succ k)) (suffixSub C₁ p₁ q₁ (succ k)) B₁ (succ k) q₁
            zero zero (zero_lt_succ k) (zero_lt_succ k)).eqTrans
            (identityMat_diag _ _ _ (zero_lt_succ k) (zero_lt_succ k) (.eqRefl _))
        exact hm0.eqTrans ((embed_congr hL00).eqTrans embed_one)
      have hTailEq : Δ ⊢[PRAAx] scalarCellsEqual (tailTable M m) (matrix L' m m) m := by
        unfold scalarCellsEqual scalarRowEqual
        ipra_enter [hi, hj] using [subst_tailTable, subst_matrix]
        let k'' := Syn.shift (Syn.shift k)
        let p₃ := Syn.shift (Syn.shift p₁)
        let q₃ := Syn.shift (Syn.shift q₁)
        let B₃ := Syn.shift (Syn.shift B₁)
        let C₃ := Syn.shift (Syn.shift C₁)
        let L₃ := Syn.shift (Syn.shift L)
        let L'₃ := Syn.shift (Syn.shift L')
        let m₃ := Syn.shift (Syn.shift m)
        let M₃ := Syn.shift (Syn.shift M)
        let Δ' := lt (var 0) m₃ :: lt (var 1) m₃ :: Δ.map (Fm.shift ∘ Fm.shift)
        have hk₃ : Δ' ⊢[PRAAx] le (succ k'') p₃ := by
          simpa only [Δ', k'', k, p₃, Fm.shift, Function.comp_apply, List.map_map, Syn.shift,
            subst_le, PTm.subst_succ, Syn.subst_var, Fin.succ_one_eq_two, Fin.succ_zero_eq_one] using
            hk.shift.shift.wk.wk
        have hmS₃ : Δ' ⊢[PRAAx] succ k'' + q₃ ≐ succ m₃ := by
          simpa only [m₃, m, k'', k, q₃, Syn.shift, PTm.subst_add, Syn.subst_var,
            Fin.succ_one_eq_two, Fin.succ_zero_eq_one] using succ_add (Γ := Δ') k'' q₃
        have hm₃ : m₃ = k'' + q₃ := by
          simp only [m₃, m, k'', k, q₃, Syn.shift, PTm.subst_add, Syn.subst_var,
            Fin.succ_one_eq_two, Fin.succ_zero_eq_one]
        have hM₃ : M₃ = matrix L₃ (succ m₃) (succ m₃) := by
          simp only [M₃, M, L₃, m₃, Syn.shift, subst_matrix, PTm.subst_succ]
        have hL₃ : L₃ = blockLowerTri (identityMat (succ k'')) (suffixSub C₃ p₃ q₃ (succ k'')) B₃ (succ k'') q₃ := by
          simp only [L₃, L, k'', C₃, p₃, q₃, B₃, Syn.shift, subst_blockLowerTri,
            subst_identityMat, subst_suffixSub, PTm.subst_succ]
        have hL'₃ : L'₃ = blockLowerTri (identityMat k'') (suffixSub C₃ p₃ q₃ k'') B₃ k'' q₃ := by
          simp only [L'₃, L', k'', C₃, p₃, q₃, B₃, Syn.shift, subst_blockLowerTri,
            subst_identityMat, subst_suffixSub]
        have hVar1 : Δ' ⊢[PRAAx] lt (var 1) (k'' + q₃) := hm₃ ▸ Prf.hyp1
        have hVar0 : Δ' ⊢[PRAAx] lt (var 0) (k'' + q₃) := hm₃ ▸ Prf.hyp0
        have hiS : Δ' ⊢[PRAAx] lt (succ (var 1)) (succ m₃) := LeanProofs.IPRA.Order.succ_le_succ Prf.hyp1
        have hjS : Δ' ⊢[PRAAx] lt (succ (var 0)) (succ m₃) := LeanProofs.IPRA.Order.succ_le_succ Prf.hyp0
        have hiTot : Δ' ⊢[PRAAx] lt (succ (var 1)) (succ k'' + q₃) := lt_congr (.eqRefl _) hmS₃.eqSymm hiS
        have hjTot : Δ' ⊢[PRAAx] lt (succ (var 0)) (succ k'' + q₃) := lt_congr (.eqRefl _) hmS₃.eqSymm hjS
        have hTailLookup : Δ' ⊢[PRAAx] cell (tailTable M₃ m₃) (var 1) (var 0) ≐
            embed (cell L₃ (succ (var 1)) (succ (var 0))) := by
          refine (tail_lookup M₃ m₃ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans ?_
          rw [hM₃]
          exact matrix_lookup L₃ (succ m₃) (succ m₃) (succ (var 1)) (succ (var 0)) hiS hjS
        have hRightLookup : Δ' ⊢[PRAAx] cell (matrix L'₃ m₃ m₃) (var 1) (var 0) ≐
            embed (cell L'₃ (var 1) (var 0)) :=
          matrix_lookup L'₃ m₃ m₃ (var 1) (var 0) Prf.hyp1 Prf.hyp0
        have hCellEq : Δ' ⊢[PRAAx] cell L₃ (succ (var 1)) (succ (var 0)) ≐ cell L'₃ (var 1) (var 0) := by
          refine .orE (lt_or_le (var 1) k'') ?_ ?_
          · refine .orE (lt_or_le (var 0) k'') ?_ ?_
            · let Δtl := lt (var 0) k'' :: lt (var 1) k'' :: Δ'
              have hiLt : Δtl ⊢[PRAAx] lt (succ (var 1)) (succ k'') :=
                LeanProofs.IPRA.Order.succ_le_succ Prf.hyp1
              have hjLt : Δtl ⊢[PRAAx] lt (succ (var 0)) (succ k'') :=
                LeanProofs.IPRA.Order.succ_le_succ Prf.hyp0
              have hL : Δtl ⊢[PRAAx] cell L₃ (succ (var 1)) (succ (var 0)) ≐
                  cell (identityMat (succ k'')) (succ (var 1)) (succ (var 0)) := by
                rw [hL₃]
                exact blockLowerTri_tl (identityMat (succ k'')) (suffixSub C₃ p₃ q₃ (succ k'')) B₃ (succ k'') q₃
                  (succ (var 1)) (succ (var 0)) hiLt hjLt
              have hR : Δtl ⊢[PRAAx] cell L'₃ (var 1) (var 0) ≐
                  cell (identityMat k'') (var 1) (var 0) := by
                rw [hL'₃]
                exact blockLowerTri_tl (identityMat k'') (suffixSub C₃ p₃ q₃ k'') B₃ k'' q₃
                  (var 1) (var 0) Prf.hyp1 Prf.hyp0
              refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
              · let Δeq := ((var 1 : PTm (n + 3)) ≐ var 0) :: Δtl
                have hDiagL : Δeq ⊢[PRAAx] cell (identityMat (succ k'')) (succ (var 1)) (succ (var 1)) ≐ scalarOne :=
                  identityMat_diag _ _ _ hiLt.wk hiLt.wk (.eqRefl _)
                have hEqL : Δeq ⊢[PRAAx] cell (identityMat (succ k'')) (succ (var 1)) (succ (var 0)) ≐
                    cell (identityMat (succ k'')) (succ (var 1)) (succ (var 1)) :=
                  cell_congr (.eqRefl (identityMat (succ k''))) (.eqRefl (succ (var 1))) (congrSucc Prf.hyp0).eqSymm
                have hDiagR : Δeq ⊢[PRAAx] cell (identityMat k'') (var 1) (var 1) ≐ scalarOne :=
                  identityMat_diag _ _ _ Prf.hyp1.wk Prf.hyp1.wk (.eqRefl _)
                have hEqR : Δeq ⊢[PRAAx] cell (identityMat k'') (var 1) (var 0) ≐
                    cell (identityMat k'') (var 1) (var 1) :=
                  cell_congr (.eqRefl (identityMat k'')) (.eqRefl (var 1)) Prf.hyp0.eqSymm
                exact hL.wk.eqTrans (hEqL.eqTrans (hDiagL.eqTrans
                  (hDiagR.eqSymm.eqTrans (hEqR.eqSymm.eqTrans hR.wk.eqSymm))))
              · exact hL.wk.eqTrans ((identityMat_off (succ k'') (succ (var 1)) (succ (var 0)) hiLt.wk hjLt.wk
                  (.impI (.impE Prf.hyp0.wk (succ_inj Prf.hyp0)))).eqTrans
                  ((identityMat_off k'' (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm.eqTrans hR.wk.eqSymm))
            · let Δtr := le k'' (var 0) :: lt (var 1) k'' :: Δ'
              have hiLt : Δtr ⊢[PRAAx] lt (succ (var 1)) (succ k'') :=
                LeanProofs.IPRA.Order.succ_le_succ Prf.hyp1
              have hjGe : Δtr ⊢[PRAAx] le (succ k'') (succ (var 0)) :=
                LeanProofs.IPRA.Order.succ_le_succ Prf.hyp0
              rw [hL₃, hL'₃]
              exact (blockLowerTri_tr (Γ := Δtr) (identityMat (succ k'')) (suffixSub C₃ p₃ q₃ (succ k'')) B₃ (succ k'') q₃
                (succ (var 1)) (succ (var 0)) hiLt hjGe hjTot.wk.wk).eqTrans
                (blockLowerTri_tr (Γ := Δtr) (identityMat k'') (suffixSub C₃ p₃ q₃ k'') B₃ k'' q₃
                  (var 1) (var 0) Prf.hyp1 Prf.hyp0 hVar0.wk.wk).eqSymm
          · refine .orE (lt_or_le (var 0) k'') ?_ ?_
            · let Δbl := lt (var 0) k'' :: le k'' (var 1) :: Δ'
              have hiGe : Δbl ⊢[PRAAx] le (succ k'') (succ (var 1)) :=
                LeanProofs.IPRA.Order.succ_le_succ Prf.hyp1
              have hjLt : Δbl ⊢[PRAAx] lt (succ (var 0)) (succ k'') :=
                LeanProofs.IPRA.Order.succ_le_succ Prf.hyp0
              have hiQ : Δbl ⊢[PRAAx] lt (PTm.monus (var 1) k'') q₃ :=
                Order.monus_lt_of_le_of_lt_add Prf.hyp1 hVar1.wk.wk
              have hiQsucc : Δbl ⊢[PRAAx] lt (PTm.monus (succ (var 1)) (succ k'')) q₃ :=
                lt_congr (succ_monus_succ (Γ := Δbl) _ _).eqSymm (.eqRefl q₃) hiQ
              have hL : Δbl ⊢[PRAAx] cell L₃ (succ (var 1)) (succ (var 0)) ≐
                  cell (suffixSub C₃ p₃ q₃ (succ k'')) (PTm.monus (succ (var 1)) (succ k'')) (succ (var 0)) := by
                rw [hL₃]
                exact blockLowerTri_bl (identityMat (succ k'')) (suffixSub C₃ p₃ q₃ (succ k'')) B₃ (succ k'') q₃
                  (succ (var 1)) (succ (var 0)) hiGe hiTot.wk.wk hjLt
              have hR : Δbl ⊢[PRAAx] cell L'₃ (var 1) (var 0) ≐
                  cell (suffixSub C₃ p₃ q₃ k'') (PTm.monus (var 1) k'') (var 0) := by
                rw [hL'₃]
                exact blockLowerTri_bl (identityMat k'') (suffixSub C₃ p₃ q₃ k'') B₃ k'' q₃
                  (var 1) (var 0) Prf.hyp1 hVar1.wk.wk Prf.hyp0
              have hSubL : Δbl ⊢[PRAAx] cell (suffixSub C₃ p₃ q₃ (succ k''))
                    (PTm.monus (succ (var 1)) (succ k'')) (succ (var 0)) ≐
                  cell C₃ (zero + PTm.monus (succ (var 1)) (succ k'')) (PTm.monus p₃ (succ k'') + succ (var 0)) :=
                subMat_at C₃ zero (PTm.monus p₃ (succ k'')) q₃ (succ k'')
                  (PTm.monus (succ (var 1)) (succ k'')) (succ (var 0)) hiQsucc hjLt
              have hSubR : Δbl ⊢[PRAAx] cell (suffixSub C₃ p₃ q₃ k'') (PTm.monus (var 1) k'') (var 0) ≐
                  cell C₃ (zero + PTm.monus (var 1) k'') (PTm.monus p₃ k'' + var 0) :=
                subMat_at C₃ zero (PTm.monus p₃ k'') q₃ k'' (PTm.monus (var 1) k'') (var 0) hiQ Prf.hyp0
              have hShift : Δbl ⊢[PRAAx] PTm.monus p₃ (succ k'') + succ (var 0) ≐ PTm.monus p₃ k'' + var 0 :=
                ipra_monus_succ_add_succ (var 0) hk₃.wk.wk
              have hMid : Δbl ⊢[PRAAx]
                  cell C₃ (zero + PTm.monus (succ (var 1)) (succ k'')) (PTm.monus p₃ (succ k'') + succ (var 0)) ≐
                  cell C₃ (zero + PTm.monus (var 1) k'') (PTm.monus p₃ k'' + var 0) :=
                cell_congr (.eqRefl C₃)
                  (congrAdd (.eqRefl zero) (succ_monus_succ (var 1) k'')) hShift
              exact hL.eqTrans (hSubL.eqTrans (hMid.eqTrans (hSubR.eqSymm.eqTrans hR.eqSymm)))
            · let Δbr := le k'' (var 0) :: le k'' (var 1) :: Δ'
              have hiGe : Δbr ⊢[PRAAx] le (succ k'') (succ (var 1)) :=
                LeanProofs.IPRA.Order.succ_le_succ Prf.hyp1
              have hjGe : Δbr ⊢[PRAAx] le (succ k'') (succ (var 0)) :=
                LeanProofs.IPRA.Order.succ_le_succ Prf.hyp0
              have hL : Δbr ⊢[PRAAx] cell L₃ (succ (var 1)) (succ (var 0)) ≐
                  cell B₃ (PTm.monus (succ (var 1)) (succ k'')) (PTm.monus (succ (var 0)) (succ k'')) := by
                rw [hL₃]
                exact blockLowerTri_br (identityMat (succ k'')) (suffixSub C₃ p₃ q₃ (succ k'')) B₃ (succ k'') q₃
                  (succ (var 1)) (succ (var 0)) hiGe hiTot.wk.wk hjGe hjTot.wk.wk
              have hR : Δbr ⊢[PRAAx] cell L'₃ (var 1) (var 0) ≐
                  cell B₃ (PTm.monus (var 1) k'') (PTm.monus (var 0) k'') := by
                rw [hL'₃]
                exact blockLowerTri_br (identityMat k'') (suffixSub C₃ p₃ q₃ k'') B₃ k'' q₃
                  (var 1) (var 0) Prf.hyp1 hVar1.wk.wk Prf.hyp0 hVar0.wk.wk
              exact hL.eqTrans ((cell_congr (.eqRefl B₃) (succ_monus_succ _ _) (succ_monus_succ _ _)).eqTrans hR.eqSymm)
        have hval : Δ' ⊢[PRAAx] GaussianRationalValueEquality.valueEqual
            (cell (tailTable M₃ m₃) (var 1) (var 0)) (cell (matrix L'₃ m₃ m₃) (var 1) (var 0)) :=
          equal_values_of_recode_equal _ _
            (recode_congr (hTailLookup.eqTrans ((embed_congr hCellEq).eqTrans hRightLookup.eqSymm)))
        simpa only [Δ', M₃, L₃, L'₃, L, L', M, k'', p₃, q₃, B₃, C₃, m₃, k, m,
          Syn.shift, subst_tailTable, subst_matrix, subst_blockLowerTri, subst_identityMat,
          subst_suffixSub, PTm.subst_succ, PTm.subst_add, ConciseIPRA.PTm.subst_zero,
          Syn.subst_var, Fin.succ_one_eq_two, Fin.succ_zero_eq_one] using hval
      have hStepEmb : Δ ⊢[PRAAx] embed (determinant L (succ k + q₁)) ≐
          embed (multiply scalarOne (determinant L' m)) := by
        have e0 := (embed_congr (determinant_congr (Γ := Δ) (.eqRefl L) hmS)).eqTrans
          (determinant_embedding L (succ m))
        have e1 := (scalar_det_first_block M m hzeros).eqTrans
          (qmul_congr h00 (scalar_det_congr (tailTable M m) (matrix L' m m) m hTailEq))
        have e2 : Δ ⊢[PRAAx] qmul qone (scalarDet (matrix L' m m) m) ≐
            embed (multiply scalarOne (determinant L' m)) :=
          (qmul_congr embed_one.eqSymm (determinant_embedding L' m).eqSymm).eqTrans
            (embed_multiply scalarOne (determinant L' m)).eqSymm
        exact e0.eqTrans (e1.eqTrans e2)
      have hStep : Δ ⊢[PRAAx] rationalEq (determinant L (succ k + q₁)) (determinant L' m) :=
        ipra_chain rationalEq_trans [rational_equal_of_embed _ _ hStepEmb,
          rationalEq_of_eq (multiply_one_left (determinant L' m)),
          rationalEq_recode (determinant L' m)]
      exact rationalEq_trans hStep ih
  have hInst : Γ ⊢[PRAAx] rationalEq
      (determinant (blockLowerTri (identityMat p) (suffixSub C p q p) B p q) (p + q))
      (determinant B q) := by
    have h0 : Γ ⊢[PRAAx] le p p ⟶ rationalEq
        (determinant (blockLowerTri (identityMat p) (suffixSub C p q p) B p q) (p + q))
        (determinant B q) := by
      simpa only [Lsym, p₁, q₁, B₁, C₁, Fm.subst_imp, subst_le, subst_rationalEq, subst_determinant,
        subst_blockLowerTri, subst_identityMat, subst_suffixSub, PTm.subst_add, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using all.allE p
    exact h0.impE (le_refl p)
  have hSubEq : Γ ⊢[PRAAx] matEq (suffixSub C p q p) C q p := by
    refine matEq_intro (suffixSub C p q p) C q p ?_
    let C₂ := Syn.shift (Syn.shift C)
    let p₂ := Syn.shift (Syn.shift p)
    let q₂ := Syn.shift (Syn.shift q)
    let Δ := lt (var 0) p₂ :: lt (var 1) q₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hSub : Δ ⊢[PRAAx] cell (subMat C₂ zero (PTm.monus p₂ p₂) q₂ p₂) (var 1) (var 0) ≐
        cell C₂ (zero + var 1) (PTm.monus p₂ p₂ + var 0) :=
      subMat_at C₂ zero (PTm.monus p₂ p₂) q₂ p₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hZ : Δ ⊢[PRAAx] PTm.monus p₂ p₂ + var 0 ≐ var 0 :=
      (congrAdd (monus_self p₂) (.eqRefl (var 0))).eqTrans (zero_add (var 0))
    have step : Δ ⊢[PRAAx] cell (subMat C₂ zero (PTm.monus p₂ p₂) q₂ p₂) (var 1) (var 0) ≐
        cell C₂ (var 1) (var 0) :=
      hSub.eqTrans (cell_congr (.eqRefl C₂) (zero_add (var 1)) hZ)
    simpa only [Δ, C₂, p₂, q₂, Syn.shift, subst_suffixSub, suffixSub, subst_subMat,
      ConciseIPRA.PTm.subst_zero, PTm.subst_monus] using rationalEq_of_eq step
  have hBlockEq := determinant_congr_matEq _ _ (p + q)
    (matEq_blockLowerTri (matEq_refl (identityMat p) p p) hSubEq (matEq_refl B q q))
  exact rationalEq_trans (rationalEq_symm hBlockEq) hInst

theorem determinant_blockLowerTri_id_right (A C p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockLowerTri A C (identityMat q) p q) (p + q)) (determinant A p) := by
  let P := shiftPermMat p q
  let Q := shiftPermInvMat p q
  let M := blockLowerTri A C (identityMat q) p q
  let N := matMul (matMul P M (p + q) (p + q) (p + q)) Q (p + q) (p + q) (p + q)
  have hConj : Γ ⊢[PRAAx] rationalEq (determinant M (p + q)) (determinant N (p + q)) :=
    rationalEq_symm (determinant_conj_inv P Q M (p + q) (shiftPerm_inv p q))
  have hDim : Γ ⊢[PRAAx] rationalEq (determinant N (p + q)) (determinant N (q + p)) :=
    rationalEq_of_eq (determinant_congr (.eqRefl N) (add_comm p q))
  have hEqU : Γ ⊢[PRAAx] matEq N (blockUpperTri (identityMat q) C A q p) (q + p) (q + p) := by
    refine matEq_intro N (blockUpperTri (identityMat q) C A q p) (q + p) (q + p) ?_
    let A₂ := Syn.shift (Syn.shift A)
    let C₂ := Syn.shift (Syn.shift C)
    let p₂ := Syn.shift (Syn.shift p)
    let q₂ := Syn.shift (Syn.shift q)
    let P₂ := shiftPermMat p₂ q₂
    let Q₂ := shiftPermInvMat p₂ q₂
    let M₂ := blockLowerTri A₂ C₂ (identityMat q₂) p₂ q₂
    let N₂ := matMul (matMul P₂ M₂ (p₂ + q₂) (p₂ + q₂) (p₂ + q₂)) Q₂ (p₂ + q₂) (p₂ + q₂) (p₂ + q₂)
    let Δ := lt (var 0) (q₂ + p₂) :: lt (var 1) (q₂ + p₂) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hiPQ : Δ ⊢[PRAAx] lt (var 1) (p₂ + q₂) := lt_congr (.eqRefl _) (add_comm q₂ p₂) Prf.hyp1
    have hjPQ : Δ ⊢[PRAAx] lt (var 0) (p₂ + q₂) := lt_congr (.eqRefl _) (add_comm q₂ p₂) Prf.hyp0
    have hR : Δ ⊢[PRAAx] rationalEq (cell N₂ (var 1) (var 0))
        (cell (matMul P₂ M₂ (p₂ + q₂) (p₂ + q₂) (p₂ + q₂)) (var 1) (shiftPermIdx p₂ q₂ (var 0))) :=
      matMul_shiftPermInv_right (matMul P₂ M₂ (p₂ + q₂) (p₂ + q₂) (p₂ + q₂)) (p₂ + q₂) p₂ q₂
        (var 1) (var 0) hiPQ hjPQ
    have hcj : Δ ⊢[PRAAx] lt (shiftPermIdx p₂ q₂ (var 0)) (p₂ + q₂) := shiftPermIdx_lt_bound p₂ q₂ (var 0) hjPQ
    have hL : Δ ⊢[PRAAx] rationalEq
        (cell (matMul P₂ M₂ (p₂ + q₂) (p₂ + q₂) (p₂ + q₂)) (var 1) (shiftPermIdx p₂ q₂ (var 0)))
        (cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0))) :=
      matMul_shiftPerm_left M₂ p₂ q₂ (p₂ + q₂) (var 1) (shiftPermIdx p₂ q₂ (var 0)) hiPQ hcj
    have hMid : Δ ⊢[PRAAx] rationalEq (cell N₂ (var 1) (var 0))
        (cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0))) :=
      rationalEq_trans hR hL
    have hTarget : Δ ⊢[PRAAx] cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0)) ≐
        cell (blockUpperTri (identityMat q₂) C₂ A₂ q₂ p₂) (var 1) (var 0) := by
      refine .orE (lt_or_le (var 1) q₂) ?_ ?_
      · let Δ1 := lt (var 1) q₂ :: Δ
        have hs1 : Δ1 ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 1) ≐ p₂ + var 1 :=
          shiftPermIdx_lt p₂ q₂ (var 1) Prf.hyp0
        have hiBound : Δ1 ⊢[PRAAx] lt (p₂ + var 1) (p₂ + q₂) :=
          Order.add_lt_add_left _ Prf.hyp0
        refine .orE (lt_or_le (var 0) q₂) ?_ ?_
        · let Δ11 := lt (var 0) q₂ :: Δ1
          have hs0 : Δ11 ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 0) ≐ p₂ + var 0 :=
            shiftPermIdx_lt p₂ q₂ (var 0) Prf.hyp0
          have hjBound : Δ11 ⊢[PRAAx] lt (p₂ + var 0) (p₂ + q₂) :=
            Order.add_lt_add_left _ Prf.hyp0
          have hCell : Δ11 ⊢[PRAAx] cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0)) ≐
              cell M₂ (p₂ + var 1) (p₂ + var 0) :=
            cell_congr (.eqRefl M₂) hs1.wk hs0
          have hMbr : Δ11 ⊢[PRAAx] cell M₂ (p₂ + var 1) (p₂ + var 0) ≐
              cell (identityMat q₂) (PTm.monus (p₂ + var 1) p₂) (PTm.monus (p₂ + var 0) p₂) :=
            blockLowerTri_br A₂ C₂ (identityMat q₂) p₂ q₂ (p₂ + var 1) (p₂ + var 0)
              (le_add_right p₂ _) hiBound.wk (le_add_right p₂ _) hjBound
          have hId : Δ11 ⊢[PRAAx] cell (identityMat q₂) (PTm.monus (p₂ + var 1) p₂) (PTm.monus (p₂ + var 0) p₂) ≐
              cell (identityMat q₂) (var 1) (var 0) :=
            cell_congr (.eqRefl (identityMat q₂)) (add_monus' _ p₂) (add_monus' _ p₂)
          have hU : Δ11 ⊢[PRAAx] cell (blockUpperTri (identityMat q₂) C₂ A₂ q₂ p₂) (var 1) (var 0) ≐
              cell (identityMat q₂) (var 1) (var 0) :=
            blockUpperTri_tl (identityMat q₂) C₂ A₂ q₂ p₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
          exact hCell.eqTrans (hMbr.eqTrans (hId.eqTrans hU.eqSymm))
        · let Δ12 := le q₂ (var 0) :: Δ1
          have hs0 : Δ12 ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 0) ≐ PTm.monus (var 0) q₂ :=
            shiftPermIdx_ge p₂ q₂ (var 0) Prf.hyp0
          have hjMp : Δ12 ⊢[PRAAx] lt (PTm.monus (var 0) q₂) p₂ := Order.monus_lt_of_le_of_lt_add Prf.hyp0 Prf.hyp0.wk.wk
          have hCell : Δ12 ⊢[PRAAx] cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0)) ≐
              cell M₂ (p₂ + var 1) (PTm.monus (var 0) q₂) :=
            cell_congr (.eqRefl M₂) hs1.wk hs0
          have hMbl : Δ12 ⊢[PRAAx] cell M₂ (p₂ + var 1) (PTm.monus (var 0) q₂) ≐
              cell C₂ (PTm.monus (p₂ + var 1) p₂) (PTm.monus (var 0) q₂) :=
            blockLowerTri_bl A₂ C₂ (identityMat q₂) p₂ q₂ (p₂ + var 1) (PTm.monus (var 0) q₂)
              (le_add_right p₂ _) hiBound.wk hjMp
          have hC : Δ12 ⊢[PRAAx] cell C₂ (PTm.monus (p₂ + var 1) p₂) (PTm.monus (var 0) q₂) ≐
              cell C₂ (var 1) (PTm.monus (var 0) q₂) :=
            cell_congr (.eqRefl C₂) (add_monus' _ p₂) (.eqRefl _)
          have hU : Δ12 ⊢[PRAAx] cell (blockUpperTri (identityMat q₂) C₂ A₂ q₂ p₂) (var 1) (var 0) ≐
              cell C₂ (var 1) (PTm.monus (var 0) q₂) :=
            blockUpperTri_tr (identityMat q₂) C₂ A₂ q₂ p₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0 Prf.hyp0.wk.wk
          exact hCell.eqTrans (hMbl.eqTrans (hC.eqTrans hU.eqSymm))
      · let Δ2 := le q₂ (var 1) :: Δ
        have hs1 : Δ2 ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 1) ≐ PTm.monus (var 1) q₂ :=
          shiftPermIdx_ge p₂ q₂ (var 1) Prf.hyp0
        have hiMp : Δ2 ⊢[PRAAx] lt (PTm.monus (var 1) q₂) p₂ := Order.monus_lt_of_le_of_lt_add Prf.hyp0 Prf.hyp1.wk
        refine .orE (lt_or_le (var 0) q₂) ?_ ?_
        · let Δ21 := lt (var 0) q₂ :: Δ2
          have hs0 : Δ21 ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 0) ≐ p₂ + var 0 :=
            shiftPermIdx_lt p₂ q₂ (var 0) Prf.hyp0
          have hjBound : Δ21 ⊢[PRAAx] lt (p₂ + var 0) (p₂ + q₂) := Order.add_lt_add_left _ Prf.hyp0
          have hCell : Δ21 ⊢[PRAAx] cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0)) ≐
              cell M₂ (PTm.monus (var 1) q₂) (p₂ + var 0) :=
            cell_congr (.eqRefl M₂) hs1.wk hs0
          have hMtr : Δ21 ⊢[PRAAx] cell M₂ (PTm.monus (var 1) q₂) (p₂ + var 0) ≐ scalarZero :=
            blockLowerTri_tr A₂ C₂ (identityMat q₂) p₂ q₂ (PTm.monus (var 1) q₂) (p₂ + var 0)
              hiMp.wk (le_add_right p₂ _) hjBound
          have hU : Δ21 ⊢[PRAAx] cell (blockUpperTri (identityMat q₂) C₂ A₂ q₂ p₂) (var 1) (var 0) ≐ scalarZero :=
            blockUpperTri_bl (identityMat q₂) C₂ A₂ q₂ p₂ (var 1) (var 0) Prf.hyp1 Prf.hyp1.wk.wk Prf.hyp0
          exact hCell.eqTrans (hMtr.eqTrans hU.eqSymm)
        · let Δ22 := le q₂ (var 0) :: Δ2
          have hs0 : Δ22 ⊢[PRAAx] shiftPermIdx p₂ q₂ (var 0) ≐ PTm.monus (var 0) q₂ :=
            shiftPermIdx_ge p₂ q₂ (var 0) Prf.hyp0
          have hjMp : Δ22 ⊢[PRAAx] lt (PTm.monus (var 0) q₂) p₂ := Order.monus_lt_of_le_of_lt_add Prf.hyp0 Prf.hyp0.wk.wk
          have hCell : Δ22 ⊢[PRAAx] cell M₂ (shiftPermIdx p₂ q₂ (var 1)) (shiftPermIdx p₂ q₂ (var 0)) ≐
              cell M₂ (PTm.monus (var 1) q₂) (PTm.monus (var 0) q₂) :=
            cell_congr (.eqRefl M₂) hs1.wk hs0
          have hMtl : Δ22 ⊢[PRAAx] cell M₂ (PTm.monus (var 1) q₂) (PTm.monus (var 0) q₂) ≐
              cell A₂ (PTm.monus (var 1) q₂) (PTm.monus (var 0) q₂) :=
            blockLowerTri_tl A₂ C₂ (identityMat q₂) p₂ q₂ (PTm.monus (var 1) q₂) (PTm.monus (var 0) q₂)
              hiMp.wk hjMp
          have hU : Δ22 ⊢[PRAAx] cell (blockUpperTri (identityMat q₂) C₂ A₂ q₂ p₂) (var 1) (var 0) ≐
              cell A₂ (PTm.monus (var 1) q₂) (PTm.monus (var 0) q₂) :=
            blockUpperTri_br (identityMat q₂) C₂ A₂ q₂ p₂ (var 1) (var 0)
              Prf.hyp1 Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
          exact hCell.eqTrans (hMtl.eqTrans hU.eqSymm)
    have hRes := rationalEq_trans hMid (rationalEq_of_eq hTarget)
    simpa only [Δ, N, N₂, P, P₂, Q, Q₂, M, M₂, A₂, C₂, p₂, q₂, Syn.shift, subst_matMul,
      subst_shiftPermMat, subst_shiftPermInvMat, subst_blockLowerTri, subst_blockUpperTri,
      subst_identityMat, PTm.subst_add] using hRes
  have hUdet := determinant_congr_matEq _ _ (q + p) hEqU
  have hUt := rationalEq_symm (determinant_transpose (Γ := Γ) (blockUpperTri (identityMat q) C A q p) (q + p))
  have hTmat := determinant_congr_matEq _ _ (q + p)
    (matEq_trans (transpose_blockUpperTri (Γ := Γ) (identityMat q) C A q p)
      (matEq_blockLowerTri (transpose_identityMat q) (matEq_refl (transpose C q p) p q)
        (matEq_refl (transpose A p p) p p)))
  have hIdL := determinant_blockLowerTri_id_left (Γ := Γ) (transpose C q p) (transpose A p p) q p
  have hAt := determinant_transpose (Γ := Γ) A p
  exact ipra_chain rationalEq_trans [hConj, hDim, hUdet, hUt, hTmat, hIdL, hAt]

/-- Unconditional determinant factorization of a block lower triangular matrix. -/
theorem determinant_blockLowerTri (A C B p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockLowerTri A C B p q) (p + q))
      (multiply (determinant A p) (determinant B q)) := by
  have hMul := matMul_blockLowerTri_blockDiag (Γ := Γ) A C (identityMat q) (identityMat p) B p q
  have hId : Γ ⊢[PRAAx] matEq
      (blockLowerTri (matMul A (identityMat p) p p p) (matMul C (identityMat p) q p p)
        (matMul (identityMat q) B q q q) p q)
      (blockLowerTri A C B p q) (p + q) (p + q) :=
    matEq_blockLowerTri (matMul_id_right A p p) (matMul_id_right C q p) (matMul_id_left B q q)
  have hFact := rationalEq_trans (determinant_congr_matEq _ _ (p + q) (matEq_symm (matEq_trans hMul hId)))
    (determinant_matMul (Γ := Γ) (blockLowerTri A C (identityMat q) p q) (blockDiagMat (identityMat p) B p q) (p + q))
  exact rationalEq_trans hFact (rationalEq_multiply_congr
    (determinant_blockLowerTri_id_right A C p q)
    (determinant_blockDiag_id_left B p q))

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
  refine matEq_intro (transpose (shiftPermMat p q) (p + q) (p + q)) (shiftPermInvMat p q) (p + q) (p + q) ?_
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have ht : Δ ⊢[PRAAx] cell (transpose (shiftPermMat p₂ q₂) (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0) ≐
      cell (shiftPermMat p₂ q₂) (var 0) (var 1) :=
    transpose_lookup (shiftPermMat p₂ q₂) (p₂ + q₂) (p₂ + q₂) (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hP : Δ ⊢[PRAAx] cell (shiftPermMat p₂ q₂) (var 0) (var 1) ≐
      condVal (isEq (shiftPermIdx p₂ q₂ (var 0)) (var 1)) scalarOne scalarZero :=
    shiftPermMat_at p₂ q₂ (var 0) (var 1) Prf.hyp0 Prf.hyp1
  have hQ : Δ ⊢[PRAAx] cell (shiftPermInvMat p₂ q₂) (var 1) (var 0) ≐
      condVal (isEq (var 1) (shiftPermIdx p₂ q₂ (var 0))) scalarOne scalarZero :=
    shiftPermInvMat_at p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have eq : Δ ⊢[PRAAx] cell (transpose (shiftPermMat p₂ q₂) (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0) ≐
      cell (shiftPermInvMat p₂ q₂) (var 1) (var 0) := by
    refine .orE (eq_or_ne (shiftPermIdx p₂ q₂ (var 0)) (var 1)) ?_ ?_
    · exact ht.wk.eqTrans ((hP.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqTrans
        ((hQ.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0.eqSymm))).eqSymm))
    · have hne : (neg (shiftPermIdx p₂ q₂ (var 0) ≐ var 1) :: Δ) ⊢[PRAAx]
          neg ((var 1 : PTm (n + 2)) ≐ shiftPermIdx p₂ q₂ (var 0)) :=
        .impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm)
      exact ht.wk.eqTrans ((hP.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))).eqTrans
        ((hQ.wk.eqTrans (condVal_zero (isEq_of_ne hne))).eqSymm))
  simpa only [Δ, p₂, q₂, Syn.shift, subst_transpose, subst_shiftPermMat, subst_shiftPermInvMat,
    PTm.subst_add] using rationalEq_of_eq eq

theorem transpose_shiftPermInvMat (p q : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (shiftPermInvMat p q) (p + q) (p + q)) (shiftPermMat p q) (p + q) (p + q) :=
  matEq_trans (transpose_congr_matEq (matEq_symm (transpose_shiftPermMat p q)))
    (transpose_transpose (shiftPermMat p q) (p + q) (p + q))

theorem shiftPerm_inv_left (p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (shiftPermInvMat p q) (shiftPermMat p q) (p + q) (p + q) (p + q))
      (identityMat (p + q)) (p + q) (p + q) := by
  have hQeq : Γ ⊢[PRAAx] matEq (shiftPermInvMat p q) (shiftPermMat q p) (q + p) (q + p) := by
    refine matEq_intro (shiftPermInvMat p q) (shiftPermMat q p) (q + p) (q + p) ?_
    let p₂ := Syn.shift (Syn.shift p)
    let q₂ := Syn.shift (Syn.shift q)
    let Δ := lt (var 0) (q₂ + p₂) :: lt (var 1) (q₂ + p₂) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hiPQ : Δ ⊢[PRAAx] lt (var 1) (p₂ + q₂) := lt_congr (.eqRefl _) (add_comm q₂ p₂) Prf.hyp1
    have hjPQ : Δ ⊢[PRAAx] lt (var 0) (p₂ + q₂) := lt_congr (.eqRefl _) (add_comm q₂ p₂) Prf.hyp0
    have hQ : Δ ⊢[PRAAx] cell (shiftPermInvMat p₂ q₂) (var 1) (var 0) ≐
        condVal (isEq (var 1) (shiftPermIdx p₂ q₂ (var 0))) scalarOne scalarZero :=
      shiftPermInvMat_at p₂ q₂ (var 1) (var 0) hiPQ hjPQ
    have hP : Δ ⊢[PRAAx] cell (shiftPermMat q₂ p₂) (var 1) (var 0) ≐
        condVal (isEq (shiftPermIdx q₂ p₂ (var 1)) (var 0)) scalarOne scalarZero :=
      shiftPermMat_at q₂ p₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hInv1 : Δ ⊢[PRAAx] shiftPermIdx q₂ p₂ (shiftPermIdx p₂ q₂ (var 0)) ≐ var 0 :=
      shiftPermIdx_invol p₂ q₂ (var 0) hjPQ
    have hInv2 : Δ ⊢[PRAAx] shiftPermIdx p₂ q₂ (shiftPermIdx q₂ p₂ (var 1)) ≐ var 1 :=
      shiftPermIdx_invol q₂ p₂ (var 1) Prf.hyp1
    have eq : Δ ⊢[PRAAx] cell (shiftPermInvMat p₂ q₂) (var 1) (var 0) ≐
        cell (shiftPermMat q₂ p₂) (var 1) (var 0) := by
      refine .orE (eq_or_ne (var 1) (shiftPermIdx p₂ q₂ (var 0))) ?_ ?_
      · have hEq : ((var 1 ≐ shiftPermIdx p₂ q₂ (var 0)) :: Δ) ⊢[PRAAx]
            shiftPermIdx q₂ p₂ (var 1) ≐ var 0 :=
          (shiftPermIdx_congr (.eqRefl q₂) (.eqRefl p₂) Prf.hyp0).eqTrans hInv1.wk
        exact (hQ.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqTrans
          ((hP.wk.eqTrans (condVal_one (isEq_of_eq hEq))).eqSymm)
      · have hNe : (neg (var 1 ≐ shiftPermIdx p₂ q₂ (var 0)) :: Δ) ⊢[PRAAx]
            neg (shiftPermIdx q₂ p₂ (var 1) ≐ var 0) := by
          refine .impI (.impE Prf.hyp0.wk ?_)
          exact hInv2.wk.wk.eqSymm.eqTrans (shiftPermIdx_congr (.eqRefl p₂) (.eqRefl q₂) Prf.hyp0)
        exact (hQ.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))).eqTrans
          ((hP.wk.eqTrans (condVal_zero (isEq_of_ne hNe))).eqSymm)
    simpa only [Δ, p₂, q₂, Syn.shift, subst_shiftPermInvMat, subst_shiftPermMat, PTm.subst_add] using
      rationalEq_of_eq eq
  have hPeq : Γ ⊢[PRAAx] matEq (shiftPermMat p q) (shiftPermInvMat q p) (q + p) (q + p) := by
    refine matEq_intro (shiftPermMat p q) (shiftPermInvMat q p) (q + p) (q + p) ?_
    let p₂ := Syn.shift (Syn.shift p)
    let q₂ := Syn.shift (Syn.shift q)
    let Δ := lt (var 0) (q₂ + p₂) :: lt (var 1) (q₂ + p₂) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hiPQ : Δ ⊢[PRAAx] lt (var 1) (p₂ + q₂) := lt_congr (.eqRefl _) (add_comm q₂ p₂) Prf.hyp1
    have hjPQ : Δ ⊢[PRAAx] lt (var 0) (p₂ + q₂) := lt_congr (.eqRefl _) (add_comm q₂ p₂) Prf.hyp0
    have hP : Δ ⊢[PRAAx] cell (shiftPermMat p₂ q₂) (var 1) (var 0) ≐
        condVal (isEq (shiftPermIdx p₂ q₂ (var 1)) (var 0)) scalarOne scalarZero :=
      shiftPermMat_at p₂ q₂ (var 1) (var 0) hiPQ hjPQ
    have hQ : Δ ⊢[PRAAx] cell (shiftPermInvMat q₂ p₂) (var 1) (var 0) ≐
        condVal (isEq (var 1) (shiftPermIdx q₂ p₂ (var 0))) scalarOne scalarZero :=
      shiftPermInvMat_at q₂ p₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hInv1 : Δ ⊢[PRAAx] shiftPermIdx q₂ p₂ (shiftPermIdx p₂ q₂ (var 1)) ≐ var 1 :=
      shiftPermIdx_invol p₂ q₂ (var 1) hiPQ
    have hInv2 : Δ ⊢[PRAAx] shiftPermIdx p₂ q₂ (shiftPermIdx q₂ p₂ (var 0)) ≐ var 0 :=
      shiftPermIdx_invol q₂ p₂ (var 0) Prf.hyp0
    have eq : Δ ⊢[PRAAx] cell (shiftPermMat p₂ q₂) (var 1) (var 0) ≐
        cell (shiftPermInvMat q₂ p₂) (var 1) (var 0) := by
      refine .orE (eq_or_ne (shiftPermIdx p₂ q₂ (var 1)) (var 0)) ?_ ?_
      · have hEq : ((shiftPermIdx p₂ q₂ (var 1) ≐ var 0) :: Δ) ⊢[PRAAx]
            var 1 ≐ shiftPermIdx q₂ p₂ (var 0) :=
          hInv1.wk.eqSymm.eqTrans (shiftPermIdx_congr (.eqRefl q₂) (.eqRefl p₂) Prf.hyp0)
        exact (hP.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqTrans
          ((hQ.wk.eqTrans (condVal_one (isEq_of_eq hEq))).eqSymm)
      · have hNe : (neg (shiftPermIdx p₂ q₂ (var 1) ≐ var 0) :: Δ) ⊢[PRAAx]
            neg ((var 1 : PTm (n + 2)) ≐ shiftPermIdx q₂ p₂ (var 0)) := by
          refine .impI (.impE Prf.hyp0.wk ?_)
          exact (shiftPermIdx_congr (.eqRefl p₂) (.eqRefl q₂) Prf.hyp0).eqTrans hInv2.wk.wk
        exact (hP.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))).eqTrans
          ((hQ.wk.eqTrans (condVal_zero (isEq_of_ne hNe))).eqSymm)
    simpa only [Δ, p₂, q₂, Syn.shift, subst_shiftPermMat, subst_shiftPermInvMat, PTm.subst_add] using
      rationalEq_of_eq eq
  have hProd : Γ ⊢[PRAAx] matEq
      (matMul (shiftPermInvMat p q) (shiftPermMat p q) (q + p) (q + p) (q + p))
      (identityMat (q + p)) (q + p) (q + p) :=
    ipra_chain matEq_trans [matMul_congr_left (shiftPermMat p q) (q + p) (q + p) (q + p) hQeq,
      matMul_congr_right (shiftPermMat q p) (q + p) (q + p) (q + p) hPeq, shiftPerm_inv q p]
  refine matEq_intro (matMul (shiftPermInvMat p q) (shiftPermMat p q) (p + q) (p + q) (p + q))
    (identityMat (p + q)) (p + q) (p + q) ?_
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hProd₂ : Δ ⊢[PRAAx] matEq
      (matMul (shiftPermInvMat p₂ q₂) (shiftPermMat p₂ q₂) (q₂ + p₂) (q₂ + p₂) (q₂ + p₂))
      (identityMat (q₂ + p₂)) (q₂ + p₂) (q₂ + p₂) := by
    simpa only [Δ, p₂, q₂, Fm.shift, Function.comp_apply, List.map_map, subst_matEq, subst_matMul,
      subst_shiftPermInvMat, subst_shiftPermMat, subst_identityMat, PTm.subst_add, Syn.shift] using
      hProd.shift.shift.wk.wk
  have hDim₂ : Δ ⊢[PRAAx] matMul (shiftPermInvMat p₂ q₂) (shiftPermMat p₂ q₂) (p₂ + q₂) (p₂ + q₂) (p₂ + q₂) ≐
      matMul (shiftPermInvMat p₂ q₂) (shiftPermMat p₂ q₂) (q₂ + p₂) (q₂ + p₂) (q₂ + p₂) :=
    matMul_congr (.eqRefl _) (.eqRefl _) (add_comm p₂ q₂) (add_comm p₂ q₂) (add_comm p₂ q₂)
  have hiQP : Δ ⊢[PRAAx] lt (var 1) (q₂ + p₂) := lt_congr (.eqRefl _) (add_comm p₂ q₂) Prf.hyp1
  have hjQP : Δ ⊢[PRAAx] lt (var 0) (q₂ + p₂) := lt_congr (.eqRefl _) (add_comm p₂ q₂) Prf.hyp0
  have hM : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (shiftPermInvMat p₂ q₂) (shiftPermMat p₂ q₂) (q₂ + p₂) (q₂ + p₂) (q₂ + p₂)) (var 1) (var 0))
      (cell (identityMat (q₂ + p₂)) (var 1) (var 0)) :=
    matEq_at hProd₂ hiQP hjQP
  have hIdEq : Δ ⊢[PRAAx] identityMat (q₂ + p₂) ≐ identityMat (p₂ + q₂) := by
    ipra_congr (identityMat (var 0) : PTm 1) with [add_comm q₂ p₂]
  have req : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (shiftPermInvMat p₂ q₂) (shiftPermMat p₂ q₂) (p₂ + q₂) (p₂ + q₂) (p₂ + q₂)) (var 1) (var 0))
      (cell (identityMat (p₂ + q₂)) (var 1) (var 0)) :=
    ipra_chain rationalEq_trans [rationalEq_of_eq (cell_congr hDim₂ (.eqRefl _) (.eqRefl _)), hM,
      rationalEq_of_eq (cell_congr hIdEq (.eqRefl _) (.eqRefl _))]
  simpa only [Δ, p₂, q₂, Syn.shift, subst_matMul, subst_shiftPermInvMat, subst_shiftPermMat,
    subst_identityMat, PTm.subst_add] using req

theorem integralRect_shiftPermMat (r p q : PTm n) (hr : Γ ⊢[PRAAx] prime r) :
    Γ ⊢[PRAAx] integralRect r (shiftPermMat p q) (p + q) (p + q) := by
  refine integralRect_intro r (shiftPermMat p q) (p + q) (p + q) ?_
  let r₂ := Syn.shift (Syn.shift r)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] prime r₂ := by
    simpa only [Δ, r₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hr.shift.shift.wk.wk
  have hP : Δ ⊢[PRAAx] cell (shiftPermMat p₂ q₂) (var 1) (var 0) ≐
      condVal (isEq (shiftPermIdx p₂ q₂ (var 1)) (var 0)) scalarOne scalarZero :=
    shiftPermMat_at p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hi : Δ ⊢[PRAAx] integral r₂ (cell (shiftPermMat p₂ q₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (shiftPermIdx p₂ q₂ (var 1)) (var 0)) ?_ ?_
    · exact integral_congr (.eqRefl r₂) (hP.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqSymm
        (integral_one r₂ hr₂.wk)
    · exact integral_congr (.eqRefl r₂) (hP.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))).eqSymm
        (integral_zero r₂ hr₂.wk)
  simpa only [Δ, r₂, p₂, q₂, Syn.shift, subst_shiftPermMat, PTm.subst_add] using hi

theorem integralRect_shiftPermInvMat (r p q : PTm n) (hr : Γ ⊢[PRAAx] prime r) :
    Γ ⊢[PRAAx] integralRect r (shiftPermInvMat p q) (p + q) (p + q) := by
  refine integralRect_intro r (shiftPermInvMat p q) (p + q) (p + q) ?_
  let r₂ := Syn.shift (Syn.shift r)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] prime r₂ := by
    simpa only [Δ, r₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hr.shift.shift.wk.wk
  have hQ : Δ ⊢[PRAAx] cell (shiftPermInvMat p₂ q₂) (var 1) (var 0) ≐
      condVal (isEq (var 1) (shiftPermIdx p₂ q₂ (var 0))) scalarOne scalarZero :=
    shiftPermInvMat_at p₂ q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hi : Δ ⊢[PRAAx] integral r₂ (cell (shiftPermInvMat p₂ q₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (shiftPermIdx p₂ q₂ (var 0))) ?_ ?_
    · exact integral_congr (.eqRefl r₂) (hQ.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))).eqSymm
        (integral_one r₂ hr₂.wk)
    · exact integral_congr (.eqRefl r₂) (hQ.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))).eqSymm
        (integral_zero r₂ hr₂.wk)
  simpa only [Δ, r₂, p₂, q₂, Syn.shift, subst_shiftPermInvMat, PTm.subst_add] using hi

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
  refine matEq_intro M
    (blockLowerTri (subMat M zero zero p p) (subMat M p zero q p) (subMat M p p q q) p q)
    (p + q) (p + q) ?_
  let M₂ := Syn.shift (Syn.shift M)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let L₂ := blockLowerTri (subMat M₂ zero zero p₂ p₂) (subMat M₂ p₂ zero q₂ p₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂
  let Δ := lt (var 0) (p₂ + q₂) :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hz₂ : Δ ⊢[PRAAx] zeroUpperRight M₂ p₂ q₂ := by
    simpa only [Δ, M₂, p₂, q₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_zeroUpperRight, Syn.shift] using hzero.shift.shift.wk.wk
  have req : Δ ⊢[PRAAx] rationalEq (cell M₂ (var 1) (var 0)) (cell L₂ (var 1) (var 0)) := by
    refine .orE (lt_or_le (var 1) p₂) ?_ ?_
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δtl := lt (var 0) p₂ :: lt (var 1) p₂ :: Δ
        have hL : Δtl ⊢[PRAAx] cell L₂ (var 1) (var 0) ≐ cell M₂ (var 1) (var 0) :=
          (blockLowerTri_tl _ (subMat M₂ p₂ zero q₂ p₂) (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂
            (var 1) (var 0) Prf.hyp0.wk Prf.hyp0).eqTrans
            ((subMat_at M₂ zero zero p₂ p₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0).eqTrans
              (cell_congr (.eqRefl M₂) (zero_add (var 1)) (zero_add (var 0))))
        exact rationalEq_of_eq hL.eqSymm
      · let Δtr := le p₂ (var 0) :: lt (var 1) p₂ :: Δ
        have hjq : Δtr ⊢[PRAAx] lt (PTm.monus (var 0) p₂) q₂ :=
          Order.monus_lt_of_le_of_lt_add Prf.hyp0 Prf.hyp0.wk.wk
        have hzCell : Δtr ⊢[PRAAx] rationalEq (cell M₂ (var 1) (p₂ + PTm.monus (var 0) p₂)) scalarZero :=
          zeroUpperRight_at hz₂.wk.wk Prf.hyp0.wk hjq
        have hM : Δtr ⊢[PRAAx] rationalEq (cell M₂ (var 1) (var 0)) scalarZero :=
          rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl M₂) (.eqRefl _) (eq_add_of_le (Γ := Δtr) Prf.hyp0))) hzCell
        have hL : Δtr ⊢[PRAAx] cell L₂ (var 1) (var 0) ≐ scalarZero :=
          blockLowerTri_tr (subMat M₂ zero zero p₂ p₂) (subMat M₂ p₂ zero q₂ p₂)
            (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk
        exact rationalEq_trans hM (rationalEq_of_eq hL.eqSymm)
    · refine .orE (lt_or_le (var 0) p₂) ?_ ?_
      · let Δbl := lt (var 0) p₂ :: le p₂ (var 1) :: Δ
        have hiq : Δbl ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          Order.monus_lt_of_le_of_lt_add Prf.hyp0.wk Prf.hyp1.wk.wk
        have hL : Δbl ⊢[PRAAx] cell L₂ (var 1) (var 0) ≐ cell M₂ (var 1) (var 0) :=
          (blockLowerTri_bl (subMat M₂ zero zero p₂ p₂) (subMat M₂ p₂ zero q₂ p₂)
            (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0).eqTrans
            ((subMat_at M₂ p₂ zero q₂ p₂ (PTm.monus (var 1) p₂) (var 0) hiq Prf.hyp0).eqTrans
              (cell_congr (.eqRefl M₂) (eq_add_of_le (Γ := Δbl) Prf.hyp0.wk).eqSymm (zero_add (var 0))))
        exact rationalEq_of_eq hL.eqSymm
      · let Δbr := le p₂ (var 0) :: le p₂ (var 1) :: Δ
        have hiq : Δbr ⊢[PRAAx] lt (PTm.monus (var 1) p₂) q₂ :=
          Order.monus_lt_of_le_of_lt_add Prf.hyp0.wk Prf.hyp1.wk.wk
        have hjq : Δbr ⊢[PRAAx] lt (PTm.monus (var 0) p₂) q₂ :=
          Order.monus_lt_of_le_of_lt_add Prf.hyp0 Prf.hyp0.wk.wk
        have hL : Δbr ⊢[PRAAx] cell L₂ (var 1) (var 0) ≐ cell M₂ (var 1) (var 0) :=
          (blockLowerTri_br (subMat M₂ zero zero p₂ p₂) (subMat M₂ p₂ zero q₂ p₂)
            (subMat M₂ p₂ p₂ q₂ q₂) p₂ q₂ (var 1) (var 0) Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk).eqTrans
            ((subMat_at M₂ p₂ p₂ q₂ q₂ (PTm.monus (var 1) p₂) (PTm.monus (var 0) p₂) hiq hjq).eqTrans
              (cell_congr (.eqRefl M₂) (eq_add_of_le (Γ := Δbr) Prf.hyp0.wk).eqSymm (eq_add_of_le (Γ := Δbr) Prf.hyp0).eqSymm))
        exact rationalEq_of_eq hL.eqSymm
  simpa only [Δ, M₂, L₂, p₂, q₂, Syn.shift, subst_blockLowerTri, subst_subMat,
    ConciseIPRA.PTm.subst_zero, PTm.subst_add] using req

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
#print axioms transpose_identityMat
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
#print axioms determinant_blockLowerTri_id_left
#print axioms determinant_blockLowerTri_id_right
#print axioms determinant_blockLowerTri
#print axioms determinant_blockUpperTri
#print axioms determinant_blockLowerTri_val
#print axioms determinant_blockUpperTri_val
#print axioms determinant_blockLowerTri_diag
#print axioms transpose_shiftPermMat
#print axioms transpose_shiftPermInvMat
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

