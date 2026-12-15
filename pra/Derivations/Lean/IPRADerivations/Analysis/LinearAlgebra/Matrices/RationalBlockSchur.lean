import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSmith

/-!
# Universal 2×2 Block Schur Complements, Swap Determinants, and Uniform Block Grids

General rational linear algebra module (outside `GRH/`) providing:

1. **Determinants of `zeroMat`, elementary row elimination, sign flips, `swapMat`, and block swaps**:
   proves `determinant_zeroMat`, `determinant_rowElimMat_lt` / `determinant_rowElimMat_gt`,
   `transpose_rowElimMat`, `determinant_signFlipMat`, `swapMat_self`, `swapMat_comm`,
   `swapMat_mul_self`, `determinant_swapMat_eq` / `determinant_swapMat_ne`,
   `determinant_negIdentity`, and `blockSwapMat` laws (`blockSwapMat_invol`,
   `determinant_blockSwapMat_eq`, `determinant_blockSwapMat_ne`).
2. **Universal `2 × 2` block Schur-complement determinant theorem**:
   defines `blockSchur A p q := A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` and proves `matEq_vcat_hcat_subMat`,
   `matMul_blockLowerTri_schur`, `determinant_blockSchur`, `val_determinant_blockSchur`, and
   `determinant_zero_first_block_col`.
3. **Uniform `h × h` block-grid algebra (`blk`)**:
   defines `blk A r c h := subMat A (r * h) (c * h) h h`, proves `matEq_of_blk`, compatibility
   with `zeroMat`, `identityMat`, `matAdd`, `matNeg`, `matSub`, `scaleMat`, `transpose`,
   `matKron`, `blockSwapMat` (`blk_blockSwap_left`), single-column-width products
   (`blk_matMul_single`), `blk_blockSchur`, dimension-aligned Schur/vanishing wrappers for
   `(succ v) * h` (`determinant_blockSchur_succ`, `determinant_zero_first_block_col_succ`),
   and the block matrix-multiplication sum expansion `blk_matMul_cell`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalBlockSchur

open_ipra
open LeanProofs.IPRA (one two offB)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_sequence subst_entry sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open GaussianRationalMatrixFiniteSums
  (scalarDot subst_scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalHorner (qzero qadd qmul subst_qzero subst_qadd canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right qadd_congr)
open GaussianRationalFiniteSum
  (sum subst_sum sum_congr_bounded sum_index_congr multiplyBody multiply_body_at sum_multiply)
open GaussianRationalBlockSums (blockBody blockTotal subst_blockTotal block_body_at sum_blocks)
open RationalGaussianEmbedding
  (scalarZero scalarOne embed subst_embed subst_scalarZero subst_scalarOne
    embed_congr embed_equal embed_eq_iff embed_zero embed_one embed_multiply embed_canonical)
open RationalArithmetic
  (add multiply negative recode subst_add subst_multiply subst_negative)
open RationalAlgebra
  (add_congr multiply_congr negative_congr add_commutative add_associative
    multiply_commutative multiply_associative multiply_add multiply_negative negative_involution)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalDivision
  (divide subtract subst_subtract rationalEq_of_eq rationalEq_refl rationalEq_symm
    rationalEq_trans rationalEq_recode recode_eq_of_rationalEq
    rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr
    add_zero_left add_zero_right subtract_self
    multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right)
open RationalLocalExceptional (matNeg_eq_scaleMat matMul_neg_left matMul_neg_right)
open RationalLocalInversion
  (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right
    determinant_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalLattice (matMul_hcat_right subMat_zero_at)
open RationalLocalDefect
  (matEq_subMat matEq_vcat_subMat matEq_hcat_subMat matMul_subMat_rows matMul_subMat_cols)
open RationalMatrixAlgebra
  (isEq subst_isEq condVal subst_condVal isEq_of_eq isEq_of_ne eq_of_isEq_one
    condVal_one condVal_zero condVal_congr isEq_congr cell_congr
    subst_up_shift
    identityMat subst_identityMat identityMat_at identityMat_diag identityMat_off
    diagMat subst_diagMat diagMat_at diagMat_diag diagMat_off matMul_diag_left
    matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr subst_matEq
    matMul subst_matMul matMul_cell_embedding matMul_congr matMul_congr_left matMul_congr_right
    matMul_assoc matMul_id_left matMul_id_right qsum_single_term
    determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat)
open RationalBlockMatrices
  (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left hcatMat_right
    vcatMat subst_vcatMat vcatMat_top vcatMat_bot)
open RationalBlockTriangular
  (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg matNeg_at matNeg_congr_matEq
    matAdd subst_matAdd matAdd_at matAdd_congr_matEq
    matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc
    matEq_hcatMat matEq_vcatMat matMul_zero_left matMul_zero_right matMul_vcat_left matMul_hcat_vcat
    blockLowerTri subst_blockLowerTri blockUpperTri subst_blockUpperTri
    matEq_blockLowerTri matEq_blockUpperTri determinant_blockLowerTri determinant_blockUpperTri
    determinant_transpose)
open RationalElementaryMatrices
  (swapIdx subst_swapIdx swapIdx_congr swapIdx_r swapIdx_s swapIdx_other swapIdx_lt swapIdx_invol
    swapMat subst_swapMat swapMat_at swapMat_hit swapMat_miss matMul_swap_left
    rowElimMat subst_rowElimMat rowElimMat_at rowElimMat_diag rowElimMat_off_hit rowElimMat_off_miss
    matMul_rowElim_left_hit matMul_rowElim_left_miss)
open RationalLocalSmith
  (isDiagMat isDiagMat_intro isDiagMat_at subst_isDiagMat diagProd diagProd_congr subst_diagProd
    diagProd_zero diagProd_succ determinant_diag_eq_prod)
open RationalTriangularDeterminant
  (upperTriangular upperTriangularRow unitDiagonal subst_upperTriangular subst_unitDiagonal
    unit_upper_triangular_determinant)
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matSub_at matSub_congr_matEq)
open RationalPositiveDefiniteInverse
  (ratInv subst_ratInv ratInv_mul_left ratInv_congr_matEq)
open RationalKroneckerProduct
  (matKron subst_matKron matKron_at matKron_read matKron_congr_matEq matKron_id matMul_matKron
    determinant_matKron lt_factor_right kron_lt_mul kron_quo_lt matMul_congr_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Arithmetic, Scalar, and Submatrix Helpers -/

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  LeanProofs.IPRA.zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  LeanProofs.IPRA.add_zero a

private theorem ipra_add_comm (a b : PTm n) : Γ ⊢[PRAAx] a + b ≐ b + a :=
  LeanProofs.IPRA.add_comm a b

private theorem ipra_add_assoc (a b c : PTm n) : Γ ⊢[PRAAx] (a + b) + c ≐ a + (b + c) :=
  LeanProofs.IPRA.add_assoc a b c

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  LeanProofs.IPRA.le_add_right a b

private theorem ipra_add_le_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a + b) (a + c) :=
  LeanProofs.IPRA.add_le_add_left a h

private theorem ipra_add_lt_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt (a + b) (a + c) :=
  le_congr (add_succ a b) (.eqRefl (a + c)) (ipra_add_le_add_left h)

private theorem ipra_succ_mul_comm (r h : PTm n) :
    Γ ⊢[PRAAx] succ r * h ≐ r * h + h :=
  (mul_comm (succ r) h).eqTrans ((mul_succ h r).eqTrans (congrAdd (mul_comm h r) (.eqRefl h)))

private theorem ipra_succ_mul_add_comm (r h : PTm n) :
    Γ ⊢[PRAAx] succ r * h ≐ h + r * h :=
  (ipra_succ_mul_comm r h).eqTrans (ipra_add_comm (r * h) h)

private theorem ipra_mul_le_of_lt {r u h : PTm n} (hru : Γ ⊢[PRAAx] lt r u) :
    Γ ⊢[PRAAx] le (r * h + h) (u * h) :=
  le_congr (ipra_succ_mul_comm r h) (.eqRefl (u * h)) (mul_le_mul_right h hru)

private theorem ipra_lt_mul_add {r u i h : PTm n}
    (hr : Γ ⊢[PRAAx] lt r u) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] lt (r * h + i) (u * h) :=
  lt_congr (congrAdd (mul_comm h r) (.eqRefl i)) (.eqRefl (u * h)) (kron_lt_mul hr hi)

private theorem ipra_ne_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (lt_irrefl b _ (lt_congr Prf.hyp0 (.eqRefl b) h.wk))

private theorem ipra_ne_of_gt {a b : PTm n} (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI ((ipra_ne_of_lt h).wk.impE Prf.hyp0.eqSymm)

private theorem ipra_lt_trichotomy (r s : PTm n) :
    Γ ⊢[PRAAx] lt r s ⋎ ((r ≐ s) ⋎ lt s r) :=
  .orE (lt_or_le r s) (.orI₁ Prf.hyp0)
    (.orE (lt_or_le s r) (.orI₂ (.orI₂ Prf.hyp0))
      (.orI₂ (.orI₁ (le_antisymm Prf.hyp0 Prf.hyp1))))

private theorem up_var_zero {k l : ℕ} (σ : Fin k → PTm l) : Syn.up σ 0 = var 0 := by
  simp only [Syn.up_zero]

private theorem up2_var_one {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.up (Syn.up σ) 1 = var 1 := by
  have hk : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  have hl : Fin.succ (0 : Fin (l + 1)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [hk, Syn.up_succ, Syn.up_zero, Syn.shift, Syn.subst_var, hl]

private theorem fin_succ_zero_eq_one {k : ℕ} :
    (Fin.succ (0 : Fin (k + 1))) = (1 : Fin (k + 2)) :=
  Fin.ext (by simp [Nat.mod_eq_of_lt])

private theorem subst_up2_shift2 {l : ℕ} (σ : Fin n → PTm l) (t : PTm n) :
    Syn.subst (Syn.up (Syn.up σ)) (Syn.shift (Syn.shift t)) =
      Syn.shift (Syn.shift (Syn.subst σ t)) := by
  rw [subst_up_shift, subst_up_shift]

private theorem up_inst_var_one {k : ℕ} (t : PTm k) :
    Syn.up (Syn.inst t) 1 = Syn.shift t := by
  have h1 : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h1, Syn.up_succ, Syn.inst_zero]

private theorem ratEq_mul_one_left (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply scalarOne x) x :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_left x)) (rationalEq_recode x)

private theorem ratEq_mul_one_right (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply x scalarOne) x :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right x)) (rationalEq_recode x)

private theorem ratEq_mul_zero_left {x : PTm n} (y : PTm n)
    (hx : Γ ⊢[PRAAx] rationalEq x scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply x y) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr hx (rationalEq_refl y))
    (rationalEq_of_eq (multiply_zero_left y))

private theorem ratEq_mul_zero_right (x : PTm n) {y : PTm n}
    (hy : Γ ⊢[PRAAx] rationalEq y scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply x y) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl x) hy)
    (rationalEq_of_eq (multiply_zero_right x))

private theorem ratEq_add_zero_left (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add scalarZero x) x :=
  rationalEq_trans (rationalEq_of_eq (add_zero_left x)) (rationalEq_recode x)

private theorem ratEq_add_zero_right (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add x scalarZero) x :=
  rationalEq_trans (rationalEq_of_eq (add_zero_right x)) (rationalEq_recode x)

private theorem ratEq_neg_neg_one :
    Γ ⊢[PRAAx] rationalEq (multiply (negative (scalarOne : PTm n)) (negative scalarOne)) scalarOne :=
  rationalEq_trans (rationalEq_of_eq (multiply_negative (negative scalarOne) scalarOne))
    (rationalEq_trans (rationalEq_negative_congr (ratEq_mul_one_right (negative scalarOne)))
      (rationalEq_trans (rationalEq_of_eq (negative_involution scalarOne)) (rationalEq_recode scalarOne)))

private theorem power_congr_rat {a b : PTm n} (k : PTm n) (hab : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] rationalEq (power a k) (power b k) := by
  have all : Γ ⊢[PRAAx] .all (rationalEq (power (Syn.shift a) (var 0)) (power (Syn.shift b) (var 0))) := by
    ipra_qfind [subst_rationalEq, subst_power]
    · exact rationalEq_of_eq ((power_zero a).eqTrans (power_zero b).eqSymm)
    · let Δ := rationalEq (power (Syn.shift a) (var 0)) (power (Syn.shift b) (var 0)) :: Γ.map Fm.shift
      have ha : Δ ⊢[PRAAx] _ := power_succ (Γ := Δ) (Syn.shift a) (var 0)
      have hb : Δ ⊢[PRAAx] _ := power_succ (Γ := Δ) (Syn.shift b) (var 0)
      have hab₁ : Δ ⊢[PRAAx] rationalEq (Syn.shift a) (Syn.shift b) := by
        simpa only [Δ, Fm.shift, subst_rationalEq, Syn.shift] using hab.shift.wk
      exact rationalEq_trans (rationalEq_of_eq ha)
        (rationalEq_trans (rationalEq_multiply_congr Prf.hyp0 hab₁) (rationalEq_of_eq hb.eqSymm))
  simpa only [subst_rationalEq, subst_power, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k

private theorem ratEq_power_one (m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (power (scalarOne : PTm n) m) scalarOne := by
  have all : Γ ⊢[PRAAx] .all (rationalEq (power scalarOne (var 0)) scalarOne) := by
    ipra_qfind [subst_rationalEq, subst_power, subst_scalarOne]
    · exact rationalEq_of_eq (power_zero scalarOne)
    · have hp := power_succ (Γ := (rationalEq (power scalarOne (var 0)) scalarOne :: Γ.map Fm.shift))
        scalarOne (var 0)
      exact rationalEq_trans (rationalEq_of_eq hp)
        (rationalEq_trans (rationalEq_multiply_congr Prf.hyp0 (rationalEq_refl scalarOne))
          (ratEq_mul_one_left scalarOne))
  simpa only [subst_rationalEq, subst_power, subst_scalarOne, Syn.subst_var, Syn.inst_zero] using all.allE m

private theorem ratEq_neg_add_cancel_triple :
    Γ ⊢[PRAAx] rationalEq
      (add (scalarOne : PTm n) (add scalarOne (multiply (negative scalarOne) scalarOne)))
      scalarOne := by
  have hm : Γ ⊢[PRAAx] rationalEq (multiply (negative (scalarOne : PTm n)) scalarOne) (negative scalarOne) :=
    ratEq_mul_one_right (negative scalarOne)
  have ha : Γ ⊢[PRAAx] rationalEq (add (scalarOne : PTm n) (multiply (negative scalarOne) scalarOne)) scalarZero :=
    rationalEq_trans (rationalEq_add_congr (rationalEq_refl scalarOne) hm)
      (rationalEq_of_eq (subtract_self scalarOne))
  exact rationalEq_trans (rationalEq_add_congr (rationalEq_refl scalarOne) ha) (ratEq_add_zero_right scalarOne)

private theorem ratEq_one_add_neg_one_left :
    Γ ⊢[PRAAx] rationalEq
      (add (scalarOne : PTm n) (add scalarZero (multiply (negative scalarOne) scalarOne)))
      scalarZero := by
  have hm : Γ ⊢[PRAAx] rationalEq (multiply (negative (scalarOne : PTm n)) scalarOne) (negative scalarOne) :=
    ratEq_mul_one_right (negative scalarOne)
  have ha : Γ ⊢[PRAAx] rationalEq (add scalarZero (multiply (negative (scalarOne : PTm n)) scalarOne)) (negative scalarOne) :=
    rationalEq_trans (ratEq_add_zero_left _) hm
  exact rationalEq_trans (rationalEq_add_congr (rationalEq_refl scalarOne) ha)
    (rationalEq_of_eq (subtract_self scalarOne))

private theorem subMat_congr {A A' r0 r0' c0 c0' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r0 ≐ r0') (hc : Γ ⊢[PRAAx] c0 ≐ c0')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0' c0' M' N' := by
  ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hA, hr, hc, hM, hN] using [subst_subMat]

private theorem zeroMat_congr {M M' N N' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] zeroMat M N ≐ zeroMat M' N' := by
  ipra_congr (zeroMat (var 0) (var 1) : PTm 2) with [hM, hN] using [subst_zeroMat]

private theorem matEq_of_eq {A B : PTm n} (M N : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N :=
  matEq_congr (.eqRefl A) h (.eqRefl M) (.eqRefl N) (matEq_refl A M N)

private theorem matEq_subMat_subMat {A r0 c0 M0 N0 r1 c1 M N : PTm n}
    (hr : Γ ⊢[PRAAx] le (r1 + M) M0) (hc : Γ ⊢[PRAAx] le (c1 + N) N0) :
    Γ ⊢[PRAAx] matEq (subMat (subMat A r0 c0 M0 N0) r1 c1 M N)
      (subMat A (r0 + r1) (c0 + c1) M N) M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let r0₂ := Syn.shift (Syn.shift r0)
  let c0₂ := Syn.shift (Syn.shift c0)
  let M0₂ := Syn.shift (Syn.shift M0)
  let N0₂ := Syn.shift (Syn.shift N0)
  let r1₂ := Syn.shift (Syn.shift r1)
  let c1₂ := Syn.shift (Syn.shift c1)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] le (r1₂ + M₂) M0₂ := by
    simpa only [Δ, r1₂, M₂, M0₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] le (c1₂ + N₂) N0₂ := by
    simpa only [Δ, c1₂, N₂, N0₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hc.shift.shift.wk.wk
  have e1 := subMat_at (Γ := Δ) (subMat A₂ r0₂ c0₂ M0₂ N0₂) r1₂ c1₂ M₂ N₂ (var 1) (var 0)
    Prf.hyp1 Prf.hyp0
  have e2 := subMat_at (Γ := Δ) A₂ r0₂ c0₂ M0₂ N0₂ (r1₂ + var 1) (c1₂ + var 0)
    (lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hr₂)
    (lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp0) hc₂)
  have e3 := subMat_at (Γ := Δ) A₂ (r0₂ + r1₂) (c0₂ + c1₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have eq : Δ ⊢[PRAAx]
      cell (subMat (subMat A₂ r0₂ c0₂ M0₂ N0₂) r1₂ c1₂ M₂ N₂) (var 1) (var 0) ≐
      cell (subMat A₂ (r0₂ + r1₂) (c0₂ + c1₂) M₂ N₂) (var 1) (var 0) :=
    e1.eqTrans (e2.eqTrans ((cell_congr (.eqRefl A₂)
      (ipra_add_assoc r0₂ r1₂ (var 1)).eqSymm (ipra_add_assoc c0₂ c1₂ (var 0)).eqSymm).eqTrans e3.eqSymm))
  simpa only [Δ, A₂, r0₂, c0₂, M0₂, N0₂, r1₂, c1₂, M₂, N₂, Syn.shift, subst_subMat, PTm.subst_add] using
    rationalEq_of_eq eq

private theorem matEq_matAdd_hcatMat (A₁ B₁ A₂ B₂ M P Q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matAdd (hcatMat A₁ B₁ M P Q) (hcatMat A₂ B₂ M P Q) M (P + Q))
      (hcatMat (matAdd A₁ A₂ M P) (matAdd B₁ B₂ M Q) M P Q) M (P + Q) := by
  refine matEq_intro _ _ M (P + Q) ?_
  let A₁₂ := Syn.shift (Syn.shift A₁)
  let B₁₂ := Syn.shift (Syn.shift B₁)
  let A₂₂ := Syn.shift (Syn.shift A₂)
  let B₂₂ := Syn.shift (Syn.shift B₂)
  let M₂ := Syn.shift (Syn.shift M)
  let P₂ := Syn.shift (Syn.shift P)
  let Q₂ := Syn.shift (Syn.shift Q)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j (P₂ + Q₂) :: lt i M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j (P₂ + Q₂) := Prf.hyp0
  have ha := matAdd_at (hcatMat A₁₂ B₁₂ M₂ P₂ Q₂) (hcatMat A₂₂ B₂₂ M₂ P₂ Q₂) M₂ (P₂ + Q₂) i j hi hj
  have eq : Δ ⊢[PRAAx]
      cell (matAdd (hcatMat A₁₂ B₁₂ M₂ P₂ Q₂) (hcatMat A₂₂ B₂₂ M₂ P₂ Q₂) M₂ (P₂ + Q₂)) i j ≐
      cell (hcatMat (matAdd A₁₂ A₂₂ M₂ P₂) (matAdd B₁₂ B₂₂ M₂ Q₂) M₂ P₂ Q₂) i j := by
    refine .orE (lt_or_le j P₂) ?_ ?_
    · have hl1 := hcatMat_left A₁₂ B₁₂ M₂ P₂ Q₂ i j hi.wk Prf.hyp0
      have hl2 := hcatMat_left A₂₂ B₂₂ M₂ P₂ Q₂ i j hi.wk Prf.hyp0
      have hl3 := hcatMat_left (matAdd A₁₂ A₂₂ M₂ P₂) (matAdd B₁₂ B₂₂ M₂ Q₂) M₂ P₂ Q₂ i j hi.wk Prf.hyp0
      have ha' := matAdd_at A₁₂ A₂₂ M₂ P₂ i j hi.wk Prf.hyp0
      exact ha.wk.eqTrans ((add_congr hl1 hl2).eqTrans (ha'.eqSymm.eqTrans hl3.eqSymm))
    · have hjq : (le P₂ j :: Δ) ⊢[PRAAx] lt (monus j P₂) Q₂ :=
        le_of_add_le_add_right (le_congr
          (((add_succ P₂ (monus j P₂)).eqSymm).eqTrans (ipra_add_comm P₂ (succ (monus j P₂))))
          (ipra_add_comm P₂ Q₂)
          (lt_congr (eq_add_of_le (Γ := (le P₂ j :: Δ)) Prf.hyp0) (.eqRefl (P₂ + Q₂)) hj.wk))
      have hr1 := hcatMat_right A₁₂ B₁₂ M₂ P₂ Q₂ i j hi.wk Prf.hyp0 hj.wk
      have hr2 := hcatMat_right A₂₂ B₂₂ M₂ P₂ Q₂ i j hi.wk Prf.hyp0 hj.wk
      have hr3 := hcatMat_right (matAdd A₁₂ A₂₂ M₂ P₂) (matAdd B₁₂ B₂₂ M₂ Q₂) M₂ P₂ Q₂ i j hi.wk Prf.hyp0 hj.wk
      have ha' := matAdd_at B₁₂ B₂₂ M₂ Q₂ i (monus j P₂) hi.wk hjq
      exact ha.wk.eqTrans ((add_congr hr1 hr2).eqTrans (ha'.eqSymm.eqTrans hr3.eqSymm))
  simpa only [Δ, A₁₂, B₁₂, A₂₂, B₂₂, M₂, P₂, Q₂, i, j, Syn.shift, subst_matAdd, subst_hcatMat,
    PTm.subst_add] using rationalEq_of_eq eq

/-! ## Section 1: Determinants of `zeroMat`, Elementary Matrices, Swaps, and Block Swaps -/

/-- The `m × m` zero matrix has determinant `0` when `1 ≤ m`. -/
theorem determinant_zeroMat (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rationalEq (determinant (zeroMat m m) m) scalarZero := by
  have hdiag : Γ ⊢[PRAAx] isDiagMat (zeroMat m m) m := by
    refine isDiagMat_intro (zeroMat m m) m ?_
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    simpa only [Δ, m₂, Syn.shift, subst_zeroMat] using
      rationalEq_of_eq (zeroMat_at (Γ := Δ) m₂ m₂ (var 1) (var 0) Prf.hyp2 Prf.hyp1)
  have hdp := determinant_diag_eq_prod (zeroMat m m) m hdiag
  let k := monus m one
  have hk_add : Γ ⊢[PRAAx] succ k ≐ m :=
    ((succ_add zero k).eqTrans (congrSucc (ipra_zero_add k))).eqSymm.eqTrans (eq_add_of_le hm).eqSymm
  have hk_lt : Γ ⊢[PRAAx] lt k m := le_congr (.eqRefl (succ k)) hk_add (le_refl (succ k))
  have hProd : Γ ⊢[PRAAx] diagProd (zeroMat m m) m ≐
      multiply (diagProd (zeroMat m m) k) (cell (zeroMat m m) k k) :=
    (diagProd_congr (.eqRefl _) hk_add.eqSymm).eqTrans (diagProd_succ (zeroMat m m) k)
  have hMulZ : Γ ⊢[PRAAx] rationalEq
      (multiply (diagProd (zeroMat m m) k) (cell (zeroMat m m) k k)) scalarZero :=
    ratEq_mul_zero_right (diagProd (zeroMat m m) k) (rationalEq_of_eq (zeroMat_at m m k k hk_lt hk_lt))
  exact rationalEq_trans hdp (rationalEq_trans (rationalEq_of_eq hProd) hMulZ)

/-- When `r < s < m`, `rowElimMat m r s c` is unit upper triangular and has determinant `1`. -/
theorem determinant_rowElimMat_lt (m r s c : PTm n)
    (_hr : Γ ⊢[PRAAx] lt r m) (_hs : Γ ⊢[PRAAx] lt s m) (hrs : Γ ⊢[PRAAx] lt r s) :
    Γ ⊢[PRAAx] rationalEq (determinant (rowElimMat m r s c) m) scalarOne := by
  have hTri : Γ ⊢[PRAAx] upperTriangular (rowElimMat m r s c) m := by
    unfold upperTriangular upperTriangularRow
    refine .allI (.impI (.allI (.impI (.impI ?_))))
    let m₂ := Syn.shift (Syn.shift m)
    let r₂ := Syn.shift (Syn.shift r)
    let s₂ := Syn.shift (Syn.shift s)
    let c₂ := Syn.shift (Syn.shift c)
    let i : PTm (n + 2) := var 1
    let j : PTm (n + 2) := var 0
    let Δ := lt j i :: lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp2
    have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp1
    have hji : Δ ⊢[PRAAx] lt j i := Prf.hyp0
    have hrs₂ : Δ ⊢[PRAAx] lt r₂ s₂ := by
      simpa only [Δ, r₂, s₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
        hrs.shift.shift.wk.wk.wk
    have hne : Δ ⊢[PRAAx] neg (i ≐ j) := ipra_ne_of_gt hji
    have hmiss : Δ ⊢[PRAAx] neg (i ≐ r₂) ⋎ neg (j ≐ s₂) := by
      refine .orE (eq_or_ne i r₂) ?_ (.orI₁ Prf.hyp0)
      refine .orI₂ (.impI ?_)
      have hsr : ((j ≐ s₂) :: (i ≐ r₂) :: Δ) ⊢[PRAAx] lt s₂ r₂ :=
        lt_congr (Γ := ((j ≐ s₂) :: (i ≐ r₂) :: Δ)) Prf.hyp0 Prf.hyp1 hji.wk.wk
      exact lt_irrefl r₂ _ (lt_of_lt_of_le (Γ := ((j ≐ s₂) :: (i ≐ r₂) :: Δ)) hrs₂.wk.wk
        (le_trans (le_succ_self s₂) hsr))
    have hrow : Δ ⊢[PRAAx] rationalEq (cell (rowElimMat m₂ r₂ s₂ c₂) i j) scalarZero :=
      rationalEq_of_eq (rowElimMat_off_miss m₂ r₂ s₂ c₂ i j hi hj hne hmiss)
    simpa only [Δ, m₂, r₂, s₂, c₂, i, j, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
      subst_lt, subst_rationalEq, subst_cell, subst_rowElimMat, subst_scalarZero,
      Syn.subst_var, fin_succ_zero_eq_one, Syn.shift] using hrow
  have hUnit : Γ ⊢[PRAAx] unitDiagonal (rowElimMat m r s c) m := by
    unfold unitDiagonal
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    simpa only [Δ, Syn.shift, subst_rowElimMat] using
      rationalEq_of_eq (rowElimMat_diag (Syn.shift m) (Syn.shift r) (Syn.shift s) (Syn.shift c)
        (var 0) (var 0) hi hi (.eqRefl (var 0)))
  exact unit_upper_triangular_determinant (rowElimMat m r s c) m hTri hUnit

/-- Transpose of `rowElimMat m r s c` is `rowElimMat m s r c`. -/
theorem transpose_rowElimMat (m r s c : PTm n)
    (_hr : Γ ⊢[PRAAx] lt r m) (_hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] matEq (transpose (rowElimMat m r s c) m m) (rowElimMat m s r c) m m := by
  refine matEq_intro _ _ m m ?_
  let m₂ := Syn.shift (Syn.shift m)
  let r₂ := Syn.shift (Syn.shift r)
  let s₂ := Syn.shift (Syn.shift s)
  let c₂ := Syn.shift (Syn.shift c)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp0
  have ht := transpose_lookup (rowElimMat m₂ r₂ s₂ c₂) m₂ m₂ i j hi hj
  have eq : Δ ⊢[PRAAx] cell (rowElimMat m₂ r₂ s₂ c₂) j i ≐ cell (rowElimMat m₂ s₂ r₂ c₂) i j := by
    refine .orE (eq_or_ne j i) ?_ ?_
    · exact (rowElimMat_diag m₂ r₂ s₂ c₂ j i hj.wk hi.wk Prf.hyp0).eqTrans
        (rowElimMat_diag m₂ s₂ r₂ c₂ i j hi.wk hj.wk Prf.hyp0.eqSymm).eqSymm
    · have hneij : (neg (j ≐ i) :: Δ) ⊢[PRAAx] neg (i ≐ j) :=
        .impI (Prf.hyp1.impE Prf.hyp0.eqSymm)
      refine .orE (eq_or_ne i s₂) ?_ ?_
      · refine .orE (eq_or_ne j r₂) ?_ ?_
        · exact (rowElimMat_off_hit m₂ r₂ s₂ c₂ j i hj.wk.wk.wk hi.wk.wk.wk Prf.hyp2
              Prf.hyp0 Prf.hyp1).eqTrans
            (rowElimMat_off_hit m₂ s₂ r₂ c₂ i j hi.wk.wk.wk hj.wk.wk.wk hneij.wk.wk
              Prf.hyp1 Prf.hyp0).eqSymm
        · exact (rowElimMat_off_miss m₂ r₂ s₂ c₂ j i hj.wk.wk.wk hi.wk.wk.wk Prf.hyp2
              (.orI₁ Prf.hyp0)).eqTrans
            (rowElimMat_off_miss m₂ s₂ r₂ c₂ i j hi.wk.wk.wk hj.wk.wk.wk hneij.wk.wk
              (.orI₂ Prf.hyp0)).eqSymm
      · exact (rowElimMat_off_miss m₂ r₂ s₂ c₂ j i hj.wk.wk hi.wk.wk Prf.hyp1
            (.orI₂ Prf.hyp0)).eqTrans
          (rowElimMat_off_miss m₂ s₂ r₂ c₂ i j hi.wk.wk hj.wk.wk hneij.wk
            (.orI₁ Prf.hyp0)).eqSymm
  simpa only [Δ, m₂, r₂, s₂, c₂, i, j, Syn.shift, subst_transpose, subst_rowElimMat] using
    rationalEq_of_eq (ht.eqTrans eq)

/-- When `s < r < m`, `rowElimMat m r s c` has determinant `1`. -/
theorem determinant_rowElimMat_gt (m r s c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) (hsr : Γ ⊢[PRAAx] lt s r) :
    Γ ⊢[PRAAx] rationalEq (determinant (rowElimMat m r s c) m) scalarOne :=
  rationalEq_trans (rationalEq_symm (determinant_transpose (rowElimMat m r s c) m))
    (rationalEq_trans (determinant_congr_matEq _ _ m (transpose_rowElimMat m r s c hr hs))
      (determinant_rowElimMat_lt m s r c hs hr hsr))

private def signFlipBody : PTm 2 :=
  condVal (isEq (var 0) (var 1)) (negative scalarOne) scalarOne

/-- Sequence of length `m` equal to `-1` at `s` and `1` elsewhere. -/
def signFlipVec (s m : PTm n) : PTm n :=
  sequence signFlipBody m s

ipra_subst signFlipVec [subst_sequence]

/-- Diagonal `m × m` matrix flipping the sign of coordinate `s`. -/
def signFlipMat (s m : PTm n) : PTm n :=
  diagMat m (signFlipVec s m)

ipra_subst signFlipMat [subst_diagMat, subst_signFlipVec]

private theorem signFlipVec_at (s m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (signFlipVec s m) i ≐
      condVal (isEq i s) (negative scalarOne) scalarOne := by
  refine (sequence_decode signFlipBody hi).eqTrans ?_
  simp only [signFlipBody, inst2, subst_condVal, subst_isEq, subst_negative, subst_scalarOne,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

private theorem signFlipVec_eq (s m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (heq : Γ ⊢[PRAAx] i ≐ s) :
    Γ ⊢[PRAAx] entry (signFlipVec s m) i ≐ negative scalarOne :=
  (signFlipVec_at s m i hi).eqTrans (condVal_one (isEq_of_eq heq))

private theorem signFlipVec_ne (s m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ s)) :
    Γ ⊢[PRAAx] entry (signFlipVec s m) i ≐ scalarOne :=
  (signFlipVec_at s m i hi).eqTrans (condVal_zero (isEq_of_ne hne))

/-- Flipping one coordinate `s < m` has determinant `-1`. -/
theorem determinant_signFlipMat (s m : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] rationalEq (determinant (signFlipMat s m) m) (negative scalarOne) := by
  have hdiag : Γ ⊢[PRAAx] isDiagMat (signFlipMat s m) m := by
    refine isDiagMat_intro (signFlipMat s m) m ?_
    let s₂ := Syn.shift (Syn.shift s)
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hsh : Syn.shift (Syn.shift (signFlipMat s m)) = diagMat m₂ (signFlipVec s₂ m₂) := by
      simp only [s₂, m₂, Syn.shift, subst_signFlipMat]; rfl
    rw [hsh]
    exact rationalEq_of_eq (diagMat_off (Γ := Δ) m₂ (signFlipVec s₂ m₂) (var 1) (var 0)
      Prf.hyp2 Prf.hyp1 Prf.hyp0)
  have hdp := determinant_diag_eq_prod (signFlipMat s m) m hdiag
  let D := signFlipMat s m
  let P : Fm PTm (n + 1) :=
    le (var 0) (Syn.shift m) ⟶
      (le (var 0) (Syn.shift s) ⟶ rationalEq (diagProd (Syn.shift D) (var 0)) scalarOne) ⋏
      (lt (Syn.shift s) (var 0) ⟶ rationalEq (diagProd (Syn.shift D) (var 0)) (negative scalarOne))
  have hall : Γ ⊢[PRAAx] .all P := by
    ipra_qfind (by trivial) [P, D, Fm.subst_imp, Fm.subst_and, subst_le, subst_lt, subst_rationalEq,
      subst_diagProd, subst_signFlipMat, subst_negative, subst_scalarOne]
    · refine .impI (.andI (.impI ?_) (.impI ?_))
      · exact rationalEq_of_eq (diagProd_zero D)
      · exact .botE _ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le s) Prf.hyp0))
    · refine .impI ?_
      let k : PTm (n + 1) := var 0
      let s₁ := Syn.shift s
      let m₁ := Syn.shift m
      let D₁ := Syn.shift D
      let Δ := le (succ k) m₁ :: (P : Fm PTm (n + 1)) :: Γ.map Fm.shift
      have hklt : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
      have hkle : Δ ⊢[PRAAx] le k m₁ := le_of_lt hklt
      have ih : Δ ⊢[PRAAx]
          (le k s₁ ⟶ rationalEq (diagProd D₁ k) scalarOne) ⋏
          (lt s₁ k ⟶ rationalEq (diagProd D₁ k) (negative scalarOne)) :=
        Prf.hyp1.impE hkle
      have hsucc : Δ ⊢[PRAAx] diagProd D₁ (succ k) ≐
          multiply (diagProd D₁ k) (cell D₁ k k) :=
        diagProd_succ (Γ := Δ) D₁ k
      have hcellD : Δ ⊢[PRAAx] cell D₁ k k ≐ entry (signFlipVec s₁ m₁) k := by
        simpa only [D₁, D, m₁, s₁, signFlipMat, subst_signFlipMat, subst_diagMat,
          subst_signFlipVec, Syn.shift] using
          diagMat_diag (Γ := Δ) m₁ (signFlipVec s₁ m₁) k k hklt hklt (.eqRefl k)
      refine .orE (ipra_lt_trichotomy k s₁) ?_ (.orE Prf.hyp0 ?_ ?_)
      · refine .andI (.impI ?_) (.impI ?_)
        · have hne : (le (succ k) s₁ :: lt k s₁ :: Δ) ⊢[PRAAx] neg (k ≐ s₁) :=
            ipra_ne_of_lt (Γ := (le (succ k) s₁ :: lt k s₁ :: Δ)) Prf.hyp1
          have hv : (le (succ k) s₁ :: lt k s₁ :: Δ) ⊢[PRAAx] entry (signFlipVec s₁ m₁) k ≐ scalarOne :=
            signFlipVec_ne s₁ m₁ k hklt.wk.wk hne
          have hp : (le (succ k) s₁ :: lt k s₁ :: Δ) ⊢[PRAAx] rationalEq (diagProd D₁ k) scalarOne :=
            ih.wk.wk.andE₁.impE (le_of_lt Prf.hyp1)
          have hmul := rationalEq_multiply_congr hp (rationalEq_of_eq (hcellD.wk.wk.eqTrans hv))
          exact rationalEq_trans (rationalEq_of_eq hsucc.wk.wk)
            (rationalEq_trans hmul (ratEq_mul_one_left scalarOne))
        · have hle_sk : (lt s₁ (succ k) :: lt k s₁ :: Δ) ⊢[PRAAx] le s₁ k :=
            Order.le_of_lt_succ Prf.hyp0
          exact .botE _ (lt_irrefl k _ (lt_of_lt_of_le (Γ := (lt s₁ (succ k) :: lt k s₁ :: Δ))
            Prf.hyp1 hle_sk))
      · let Δ₂ := (k ≐ s₁) :: ((k ≐ s₁) ⋎ lt s₁ k) :: Δ
        refine .andI (.impI ?_) (.impI ?_)
        · exact .botE _ (lt_irrefl k _ (le_congr (Γ := (le (succ k) s₁ :: Δ₂))
            (.eqRefl (succ k)) Prf.hyp1.eqSymm Prf.hyp0))
        · have hv : (lt s₁ (succ k) :: Δ₂) ⊢[PRAAx] entry (signFlipVec s₁ m₁) k ≐ negative scalarOne :=
            signFlipVec_eq s₁ m₁ k hklt.wk.wk.wk Prf.hyp1
          have hp : (lt s₁ (succ k) :: Δ₂) ⊢[PRAAx] rationalEq (diagProd D₁ k) scalarOne :=
            ih.wk.wk.wk.andE₁.impE (le_congr (.eqRefl k) Prf.hyp1 (le_refl k))
          have hmul := rationalEq_multiply_congr hp (rationalEq_of_eq (hcellD.wk.wk.wk.eqTrans hv))
          exact rationalEq_trans (rationalEq_of_eq hsucc.wk.wk.wk)
            (rationalEq_trans hmul (ratEq_mul_one_left (negative scalarOne)))
      · let Δ₃ := lt s₁ k :: ((k ≐ s₁) ⋎ lt s₁ k) :: Δ
        refine .andI (.impI ?_) (.impI ?_)
        · exact .botE _ (lt_irrefl s₁ _ (lt_of_lt_of_le (Γ := (le (succ k) s₁ :: Δ₃))
            Prf.hyp1 (le_trans (le_succ_self k) Prf.hyp0)))
        · have hne : (lt s₁ (succ k) :: Δ₃) ⊢[PRAAx] neg (k ≐ s₁) :=
            ipra_ne_of_gt (Γ := (lt s₁ (succ k) :: Δ₃)) Prf.hyp1
          have hv : (lt s₁ (succ k) :: Δ₃) ⊢[PRAAx] entry (signFlipVec s₁ m₁) k ≐ scalarOne :=
            signFlipVec_ne s₁ m₁ k hklt.wk.wk.wk hne
          have hp : (lt s₁ (succ k) :: Δ₃) ⊢[PRAAx] rationalEq (diagProd D₁ k) (negative scalarOne) :=
            ih.wk.wk.wk.andE₂.impE Prf.hyp1
          have hmul := rationalEq_multiply_congr hp (rationalEq_of_eq (hcellD.wk.wk.wk.eqTrans hv))
          exact rationalEq_trans (rationalEq_of_eq hsucc.wk.wk.wk)
            (rationalEq_trans hmul (ratEq_mul_one_right (negative scalarOne)))
  have hinst : Γ ⊢[PRAAx] le m m ⟶
      (le m s ⟶ rationalEq (diagProd D m) scalarOne) ⋏
      (lt s m ⟶ rationalEq (diagProd D m) (negative scalarOne)) := by
    simpa only [P, D, Fm.subst_imp, Fm.subst_and, subst_le, subst_lt, subst_rationalEq,
      subst_diagProd, subst_signFlipMat, subst_negative, subst_scalarOne,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE m
  exact rationalEq_trans hdp ((hinst.impE (le_refl m)).andE₂.impE hs)

/-- Swapping `r` with `r` is the identity matrix. -/
theorem swapMat_self (m r : PTm n) :
    Γ ⊢[PRAAx] matEq (swapMat m r r) (identityMat m) m m := by
  refine matEq_intro _ _ m m ?_
  let m₂ := Syn.shift (Syn.shift m)
  let r₂ := Syn.shift (Syn.shift r)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp0
  have eq : Δ ⊢[PRAAx] cell (swapMat m₂ r₂ r₂) i j ≐ cell (identityMat m₂) i j := by
    refine .orE (eq_or_ne i r₂) ?_ ?_
    · have hsw : ((i ≐ r₂) :: Δ) ⊢[PRAAx] swapIdx r₂ r₂ i ≐ r₂ := swapIdx_r r₂ r₂ i Prf.hyp0
      refine .orE (eq_or_ne i j) ?_ ?_
      · have he : ((i ≐ j) :: (i ≐ r₂) :: Δ) ⊢[PRAAx] swapIdx r₂ r₂ i ≐ j :=
          hsw.wk.eqTrans (Prf.hyp1.eqSymm.eqTrans Prf.hyp0)
        exact (swapMat_hit m₂ r₂ r₂ i j hi.wk.wk hj.wk.wk he).eqTrans
          (identityMat_diag m₂ i j hi.wk.wk hj.wk.wk Prf.hyp0).eqSymm
      · have hne : (neg (i ≐ j) :: (i ≐ r₂) :: Δ) ⊢[PRAAx] neg (swapIdx r₂ r₂ i ≐ j) :=
          .impI (Prf.hyp1.impE ((Prf.hyp2.eqTrans hsw.wk.wk.eqSymm).eqTrans Prf.hyp0))
        exact (swapMat_miss m₂ r₂ r₂ i j hi.wk.wk hj.wk.wk hne).eqTrans
          (identityMat_off m₂ i j hi.wk.wk hj.wk.wk Prf.hyp0).eqSymm
    · have hsw : (neg (i ≐ r₂) :: Δ) ⊢[PRAAx] swapIdx r₂ r₂ i ≐ i :=
        swapIdx_other r₂ r₂ i Prf.hyp0 Prf.hyp0
      refine .orE (eq_or_ne i j) ?_ ?_
      · exact (swapMat_hit m₂ r₂ r₂ i j hi.wk.wk hj.wk.wk (hsw.wk.eqTrans Prf.hyp0)).eqTrans
          (identityMat_diag m₂ i j hi.wk.wk hj.wk.wk Prf.hyp0).eqSymm
      · have hne : (neg (i ≐ j) :: neg (i ≐ r₂) :: Δ) ⊢[PRAAx] neg (swapIdx r₂ r₂ i ≐ j) :=
          .impI (Prf.hyp1.impE (hsw.wk.wk.eqSymm.eqTrans Prf.hyp0))
        exact (swapMat_miss m₂ r₂ r₂ i j hi.wk.wk hj.wk.wk hne).eqTrans
          (identityMat_off m₂ i j hi.wk.wk hj.wk.wk Prf.hyp0).eqSymm
  simpa only [Δ, m₂, r₂, i, j, Syn.shift, subst_swapMat, subst_identityMat] using rationalEq_of_eq eq

/-- `swapMat m r s` is symmetric in `r, s`. -/
theorem swapMat_comm (m r s : PTm n) :
    Γ ⊢[PRAAx] matEq (swapMat m r s) (swapMat m s r) m m := by
  refine matEq_intro _ _ m m ?_
  let m₂ := Syn.shift (Syn.shift m)
  let r₂ := Syn.shift (Syn.shift r)
  let s₂ := Syn.shift (Syn.shift s)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp0
  have hsw : Δ ⊢[PRAAx] swapIdx r₂ s₂ i ≐ swapIdx s₂ r₂ i := by
    refine .orE (eq_or_ne i r₂) ?_ ?_
    · refine .orE (eq_or_ne i s₂) ?_ ?_
      · exact (swapIdx_r r₂ s₂ i Prf.hyp1).eqTrans
          ((Prf.hyp0.eqSymm.eqTrans Prf.hyp1).eqTrans (swapIdx_r s₂ r₂ i Prf.hyp0).eqSymm)
      · exact (swapIdx_r r₂ s₂ i Prf.hyp1).eqTrans (swapIdx_s s₂ r₂ i Prf.hyp0 Prf.hyp1).eqSymm
    · refine .orE (eq_or_ne i s₂) ?_ ?_
      · exact (swapIdx_s r₂ s₂ i Prf.hyp1 Prf.hyp0).eqTrans (swapIdx_r s₂ r₂ i Prf.hyp0).eqSymm
      · exact (swapIdx_other r₂ s₂ i Prf.hyp1 Prf.hyp0).eqTrans
          (swapIdx_other s₂ r₂ i Prf.hyp0 Prf.hyp1).eqSymm
  have eq := (swapMat_at m₂ r₂ s₂ i j hi hj).eqTrans
    ((condVal_congr (isEq_congr hsw (.eqRefl j)) (.eqRefl scalarOne) (.eqRefl scalarZero)).eqTrans
      (swapMat_at m₂ s₂ r₂ i j hi hj).eqSymm)
  simpa only [Δ, m₂, r₂, s₂, i, j, Syn.shift, subst_swapMat] using rationalEq_of_eq eq

/-- `swapMat m r s` is an involution when `r, s < m`. -/
theorem swapMat_mul_self (m r s : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] matEq (matMul (swapMat m r s) (swapMat m r s) m m m) (identityMat m) m m := by
  refine matEq_intro _ _ m m ?_
  let m₂ := Syn.shift (Syn.shift m)
  let r₂ := Syn.shift (Syn.shift r)
  let s₂ := Syn.shift (Syn.shift s)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ m₂ := by
    simpa only [Δ, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hs₂ : Δ ⊢[PRAAx] lt s₂ m₂ := by
    simpa only [Δ, s₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hs.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp0
  have h1 := matMul_swap_left (swapMat m₂ r₂ s₂) m₂ m₂ r₂ s₂ i j hr₂ hs₂ hi hj
  have hc := rationalEq_of_eq (swapMat_at m₂ r₂ s₂ (swapIdx r₂ s₂ i) j (swapIdx_lt r₂ s₂ i m₂ hr₂ hs₂ hi) hj)
  have hinv := rationalEq_of_eq (condVal_congr (isEq_congr (swapIdx_invol (Γ := Δ) r₂ s₂ i) (.eqRefl j))
    (.eqRefl scalarOne) (.eqRefl scalarZero))
  have hid := rationalEq_of_eq (identityMat_at m₂ i j hi hj).eqSymm
  simpa only [Δ, m₂, r₂, s₂, i, j, Syn.shift, subst_matMul, subst_swapMat, subst_identityMat] using
    rationalEq_trans h1 (rationalEq_trans hc (rationalEq_trans hinv hid))

private theorem swapMat_factor_lt (m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) (hrs : Γ ⊢[PRAAx] lt r s) :
    Γ ⊢[PRAAx] matEq
      (matMul (signFlipMat s m)
        (matMul (rowElimMat m r s scalarOne)
          (matMul (rowElimMat m s r (negative scalarOne)) (rowElimMat m r s scalarOne) m m m)
          m m m) m m m)
      (swapMat m r s) m m := by
  let E₁ := rowElimMat m r s scalarOne
  let E₂ := rowElimMat m s r (negative scalarOne)
  let D := signFlipMat s m
  refine matEq_intro (matMul D (matMul E₁ (matMul E₂ E₁ m m m) m m m) m m m) (swapMat m r s) m m ?_
  let m₂ := Syn.shift (Syn.shift m)
  let r₂ := Syn.shift (Syn.shift r)
  let s₂ := Syn.shift (Syn.shift s)
  let E₁₂ := rowElimMat m₂ r₂ s₂ scalarOne
  let E₂₂ := rowElimMat m₂ s₂ r₂ (negative scalarOne)
  let D₂ := signFlipMat s₂ m₂
  let P₂ := matMul E₂₂ E₁₂ m₂ m₂ m₂
  let P₃ := matMul E₁₂ P₂ m₂ m₂ m₂
  let P₄ := matMul D₂ P₃ m₂ m₂ m₂
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ m₂ := by
    simpa only [Δ, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hs₂ : Δ ⊢[PRAAx] lt s₂ m₂ := by
    simpa only [Δ, s₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hs.shift.shift.wk.wk
  have hrs₂ : Δ ⊢[PRAAx] lt r₂ s₂ := by
    simpa only [Δ, r₂, s₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hrs.shift.shift.wk.wk
  have hne_rs : Δ ⊢[PRAAx] neg (r₂ ≐ s₂) := ipra_ne_of_lt hrs₂
  have hne_sr : Δ ⊢[PRAAx] neg (s₂ ≐ r₂) := ipra_ne_of_gt hrs₂
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp0
  have hD : Δ ⊢[PRAAx] rationalEq (cell P₄ i j) (multiply (entry (signFlipVec s₂ m₂) i) (cell P₃ i j)) :=
    matMul_diag_left (Γ := Δ) (signFlipVec s₂ m₂) P₃ m₂ m₂ i j hi hj
  have req : Δ ⊢[PRAAx] rationalEq (cell P₄ i j) (cell (swapMat m₂ r₂ s₂) i j) := by
    refine .orE (eq_or_ne i r₂) ?_ ?_
    · let Δ₁ := (i ≐ r₂) :: Δ
      have his₁ : Δ₁ ⊢[PRAAx] neg (i ≐ s₂) := .impI (hne_rs.wk.wk.impE (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))
      have hv₁ := signFlipVec_ne s₂ m₂ i hi.wk his₁
      have hcD := rationalEq_trans hD.wk (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_of_eq hv₁) (rationalEq_refl (cell P₃ i j)))
        (ratEq_mul_one_left (cell P₃ i j)))
      have hp3 : Δ₁ ⊢[PRAAx] rationalEq (cell P₃ i j)
          (add (cell P₂ r₂ j) (multiply scalarOne (cell P₂ s₂ j))) :=
        matMul_rowElim_left_hit (Γ := Δ₁) P₂ m₂ m₂ r₂ s₂ scalarOne i j hr₂.wk hs₂.wk hne_rs.wk hi.wk hj.wk Prf.hyp0
      have hp2r : Δ₁ ⊢[PRAAx] rationalEq (cell P₂ r₂ j) (cell E₁₂ r₂ j) :=
        matMul_rowElim_left_miss (Γ := Δ₁) E₁₂ m₂ m₂ s₂ r₂ (negative scalarOne) r₂ j hr₂.wk hj.wk hne_rs.wk
      have hp2s : Δ₁ ⊢[PRAAx] rationalEq (cell P₂ s₂ j)
          (add (cell E₁₂ s₂ j) (multiply (negative scalarOne) (cell E₁₂ r₂ j))) :=
        matMul_rowElim_left_hit (Γ := Δ₁) E₁₂ m₂ m₂ s₂ r₂ (negative scalarOne) s₂ j hs₂.wk hr₂.wk hne_sr.wk hs₂.wk hj.wk (.eqRefl s₂)
      have hBase := rationalEq_trans hcD (rationalEq_trans hp3
        (rationalEq_add_congr hp2r (rationalEq_trans (ratEq_mul_one_left _) hp2s)))
      refine .orE (eq_or_ne j s₂) ?_ ?_
      · have eR : ((j ≐ s₂) :: Δ₁) ⊢[PRAAx] cell E₁₂ r₂ j ≐ scalarOne :=
          rowElimMat_off_hit m₂ r₂ s₂ scalarOne r₂ j hr₂.wk.wk hj.wk.wk
            (.impI (hne_rs.wk.wk.wk.impE (Prf.hyp0.eqTrans Prf.hyp1))) (.eqRefl r₂) Prf.hyp0
        have eS : ((j ≐ s₂) :: Δ₁) ⊢[PRAAx] cell E₁₂ s₂ j ≐ scalarOne :=
          rowElimMat_diag m₂ r₂ s₂ scalarOne s₂ j hs₂.wk.wk hj.wk.wk Prf.hyp0.eqSymm
        have hLHS := rationalEq_trans hBase.wk (rationalEq_trans
          (rationalEq_add_congr (rationalEq_of_eq eR)
            (rationalEq_add_congr (rationalEq_of_eq eS)
              (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq eR))))
          ratEq_neg_add_cancel_triple)
        have hsw : ((j ≐ s₂) :: Δ₁) ⊢[PRAAx] swapIdx r₂ s₂ i ≐ j :=
          (swapIdx_r r₂ s₂ i Prf.hyp1).eqTrans Prf.hyp0.eqSymm
        exact rationalEq_trans hLHS (rationalEq_of_eq (swapMat_hit m₂ r₂ s₂ i j hi.wk.wk hj.wk.wk hsw).eqSymm)
      · have hsw : (neg (j ≐ s₂) :: Δ₁) ⊢[PRAAx] neg (swapIdx r₂ s₂ i ≐ j) :=
          .impI (Prf.hyp1.impE (Prf.hyp0.eqSymm.eqTrans (swapIdx_r r₂ s₂ i Prf.hyp2)))
        have hRHS := rationalEq_of_eq (swapMat_miss m₂ r₂ s₂ i j hi.wk.wk hj.wk.wk hsw).eqSymm
        have eS : (neg (j ≐ s₂) :: Δ₁) ⊢[PRAAx] cell E₁₂ s₂ j ≐ scalarZero :=
          rowElimMat_off_miss m₂ r₂ s₂ scalarOne s₂ j hs₂.wk.wk hj.wk.wk
            (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm)) (.orI₁ hne_sr.wk.wk)
        refine .orE (eq_or_ne j r₂) ?_ ?_
        · have eR : ((j ≐ r₂) :: neg (j ≐ s₂) :: Δ₁) ⊢[PRAAx] cell E₁₂ r₂ j ≐ scalarOne :=
            rowElimMat_diag m₂ r₂ s₂ scalarOne r₂ j hr₂.wk.wk.wk hj.wk.wk.wk Prf.hyp0.eqSymm
          have hLHS := rationalEq_trans hBase.wk.wk (rationalEq_trans
            (rationalEq_add_congr (rationalEq_of_eq eR)
              (rationalEq_add_congr (rationalEq_of_eq eS.wk)
                (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq eR))))
            ratEq_one_add_neg_one_left)
          exact rationalEq_trans hLHS hRHS.wk
        · have hne_rj : (neg (j ≐ r₂) :: neg (j ≐ s₂) :: Δ₁) ⊢[PRAAx] neg (r₂ ≐ j) :=
            .impI (Prf.hyp1.impE Prf.hyp0.eqSymm)
          have eR : (neg (j ≐ r₂) :: neg (j ≐ s₂) :: Δ₁) ⊢[PRAAx] cell E₁₂ r₂ j ≐ scalarZero :=
            rowElimMat_off_miss m₂ r₂ s₂ scalarOne r₂ j hr₂.wk.wk.wk hj.wk.wk.wk hne_rj (.orI₂ Prf.hyp1)
          have hLHS := rationalEq_trans hBase.wk.wk (rationalEq_trans
            (rationalEq_add_congr (rationalEq_of_eq eR)
              (rationalEq_add_congr (rationalEq_of_eq eS.wk) (ratEq_mul_zero_right _ (rationalEq_of_eq eR))))
            (rationalEq_trans (rationalEq_add_congr (rationalEq_refl _) (ratEq_add_zero_left _))
              (ratEq_add_zero_left scalarZero)))
          exact rationalEq_trans hLHS hRHS.wk
    · refine .orE (eq_or_ne i s₂) ?_ ?_
      · let Δ₂ := (i ≐ s₂) :: neg (i ≐ r₂) :: Δ
        have hv₂ : Δ₂ ⊢[PRAAx] entry (signFlipVec s₂ m₂) i ≐ negative scalarOne :=
          signFlipVec_eq s₂ m₂ i hi.wk.wk Prf.hyp0
        have hp3 : Δ₂ ⊢[PRAAx] rationalEq (cell P₃ i j) (cell P₂ i j) :=
          matMul_rowElim_left_miss P₂ m₂ m₂ r₂ s₂ scalarOne i j hi.wk.wk hj.wk.wk Prf.hyp1
        have hp2 : Δ₂ ⊢[PRAAx] rationalEq (cell P₂ i j)
            (add (cell E₁₂ s₂ j) (multiply (negative scalarOne) (cell E₁₂ r₂ j))) :=
          matMul_rowElim_left_hit E₁₂ m₂ m₂ s₂ r₂ (negative scalarOne) i j hs₂.wk.wk hr₂.wk.wk
            hne_sr.wk.wk hi.wk.wk hj.wk.wk Prf.hyp0
        have hBase := rationalEq_trans hD.wk.wk (rationalEq_multiply_congr (rationalEq_of_eq hv₂)
          (rationalEq_trans hp3 hp2))
        refine .orE (eq_or_ne j r₂) ?_ ?_
        · have hne_srj : ((j ≐ r₂) :: Δ₂) ⊢[PRAAx] neg (s₂ ≐ j) :=
            .impI (hne_sr.wk.wk.wk.wk.impE (Prf.hyp0.eqTrans Prf.hyp1))
          have eS : ((j ≐ r₂) :: Δ₂) ⊢[PRAAx] cell E₁₂ s₂ j ≐ scalarZero :=
            rowElimMat_off_miss m₂ r₂ s₂ scalarOne s₂ j hs₂.wk.wk.wk hj.wk.wk.wk hne_srj (.orI₁ hne_sr.wk.wk.wk)
          have eR : ((j ≐ r₂) :: Δ₂) ⊢[PRAAx] cell E₁₂ r₂ j ≐ scalarOne :=
            rowElimMat_diag m₂ r₂ s₂ scalarOne r₂ j hr₂.wk.wk.wk hj.wk.wk.wk Prf.hyp0.eqSymm
          have hLHS := rationalEq_trans hBase.wk (rationalEq_trans
            (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_trans
              (rationalEq_add_congr (rationalEq_of_eq eS)
                (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq eR)))
              (rationalEq_trans (ratEq_add_zero_left _) (ratEq_mul_one_right _))))
            ratEq_neg_neg_one)
          have hsw : ((j ≐ r₂) :: Δ₂) ⊢[PRAAx] swapIdx r₂ s₂ i ≐ j :=
            (swapIdx_s r₂ s₂ i Prf.hyp2 Prf.hyp1).eqTrans Prf.hyp0.eqSymm
          exact rationalEq_trans hLHS (rationalEq_of_eq (swapMat_hit m₂ r₂ s₂ i j hi.wk.wk.wk hj.wk.wk.wk hsw).eqSymm)
        · have hsw : (neg (j ≐ r₂) :: Δ₂) ⊢[PRAAx] neg (swapIdx r₂ s₂ i ≐ j) :=
            .impI (Prf.hyp1.impE (Prf.hyp0.eqSymm.eqTrans (swapIdx_s r₂ s₂ i Prf.hyp3 Prf.hyp2)))
          have hRHS := rationalEq_of_eq (swapMat_miss m₂ r₂ s₂ i j hi.wk.wk.wk hj.wk.wk.wk hsw).eqSymm
          refine .orE (eq_or_ne j s₂) ?_ ?_
          · have eS : ((j ≐ s₂) :: neg (j ≐ r₂) :: Δ₂) ⊢[PRAAx] cell E₁₂ s₂ j ≐ scalarOne :=
              rowElimMat_diag m₂ r₂ s₂ scalarOne s₂ j hs₂.wk.wk.wk.wk hj.wk.wk.wk.wk Prf.hyp0.eqSymm
            have eR : ((j ≐ s₂) :: neg (j ≐ r₂) :: Δ₂) ⊢[PRAAx] cell E₁₂ r₂ j ≐ scalarOne :=
              rowElimMat_off_hit m₂ r₂ s₂ scalarOne r₂ j hr₂.wk.wk.wk.wk hj.wk.wk.wk.wk
                (.impI (Prf.hyp2.impE Prf.hyp0.eqSymm)) (.eqRefl r₂) Prf.hyp0
            have hin : ((j ≐ s₂) :: neg (j ≐ r₂) :: Δ₂) ⊢[PRAAx] rationalEq
                (add scalarOne (multiply (negative scalarOne) scalarOne)) scalarZero :=
              rationalEq_trans (rationalEq_add_congr (rationalEq_refl scalarOne)
                (ratEq_mul_one_right (negative scalarOne)))
                (rationalEq_of_eq (subtract_self scalarOne))
            have hLHS := rationalEq_trans hBase.wk.wk (rationalEq_trans
              (rationalEq_multiply_congr (rationalEq_refl _)
                (rationalEq_trans (rationalEq_add_congr (rationalEq_of_eq eS)
                  (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq eR))) hin))
              (rationalEq_of_eq (multiply_zero_right _)))
            exact rationalEq_trans hLHS hRHS.wk
          · have eS : (neg (j ≐ s₂) :: neg (j ≐ r₂) :: Δ₂) ⊢[PRAAx] cell E₁₂ s₂ j ≐ scalarZero :=
              rowElimMat_off_miss m₂ r₂ s₂ scalarOne s₂ j hs₂.wk.wk.wk.wk hj.wk.wk.wk.wk
                (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm)) (.orI₁ hne_sr.wk.wk.wk.wk)
            have eR : (neg (j ≐ s₂) :: neg (j ≐ r₂) :: Δ₂) ⊢[PRAAx] cell E₁₂ r₂ j ≐ scalarZero :=
              rowElimMat_off_miss m₂ r₂ s₂ scalarOne r₂ j hr₂.wk.wk.wk.wk hj.wk.wk.wk.wk
                (.impI (Prf.hyp2.impE Prf.hyp0.eqSymm)) (.orI₂ Prf.hyp0)
            have hLHS := rationalEq_trans hBase.wk.wk (rationalEq_trans
              (rationalEq_multiply_congr (rationalEq_refl _)
                (rationalEq_trans (rationalEq_add_congr (rationalEq_of_eq eS)
                    (ratEq_mul_zero_right _ (rationalEq_of_eq eR)))
                  (ratEq_add_zero_left scalarZero)))
              (rationalEq_of_eq (multiply_zero_right _)))
            exact rationalEq_trans hLHS hRHS.wk
      · let Δ₃ := neg (i ≐ s₂) :: neg (i ≐ r₂) :: Δ
        have hv₃ : Δ₃ ⊢[PRAAx] entry (signFlipVec s₂ m₂) i ≐ scalarOne :=
          signFlipVec_ne s₂ m₂ i hi.wk.wk Prf.hyp0
        have hp3 : Δ₃ ⊢[PRAAx] rationalEq (cell P₃ i j) (cell P₂ i j) :=
          matMul_rowElim_left_miss P₂ m₂ m₂ r₂ s₂ scalarOne i j hi.wk.wk hj.wk.wk Prf.hyp1
        have hp2 : Δ₃ ⊢[PRAAx] rationalEq (cell P₂ i j) (cell E₁₂ i j) :=
          matMul_rowElim_left_miss E₁₂ m₂ m₂ s₂ r₂ (negative scalarOne) i j hi.wk.wk hj.wk.wk Prf.hyp0
        have hBase := rationalEq_trans hD.wk.wk (rationalEq_trans
          (rationalEq_multiply_congr (rationalEq_of_eq hv₃) (rationalEq_trans hp3 hp2))
          (ratEq_mul_one_left (cell E₁₂ i j)))
        have hsw : Δ₃ ⊢[PRAAx] swapIdx r₂ s₂ i ≐ i :=
          swapIdx_other r₂ s₂ i Prf.hyp1 Prf.hyp0
        refine .orE (eq_or_ne i j) ?_ ?_
        · have eE : ((i ≐ j) :: Δ₃) ⊢[PRAAx] cell E₁₂ i j ≐ scalarOne :=
            rowElimMat_diag m₂ r₂ s₂ scalarOne i j hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0
          have eS : ((i ≐ j) :: Δ₃) ⊢[PRAAx] cell (swapMat m₂ r₂ s₂) i j ≐ scalarOne :=
            swapMat_hit m₂ r₂ s₂ i j hi.wk.wk.wk hj.wk.wk.wk (hsw.wk.eqTrans Prf.hyp0)
          exact rationalEq_trans hBase.wk (rationalEq_of_eq (eE.eqTrans eS.eqSymm))
        · have hne_sw : (neg (i ≐ j) :: Δ₃) ⊢[PRAAx] neg (swapIdx r₂ s₂ i ≐ j) :=
            .impI (Prf.hyp1.impE (hsw.wk.wk.eqSymm.eqTrans Prf.hyp0))
          have eE : (neg (i ≐ j) :: Δ₃) ⊢[PRAAx] cell E₁₂ i j ≐ scalarZero :=
            rowElimMat_off_miss m₂ r₂ s₂ scalarOne i j hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0
              (.orI₁ Prf.hyp2)
          have eS : (neg (i ≐ j) :: Δ₃) ⊢[PRAAx] cell (swapMat m₂ r₂ s₂) i j ≐ scalarZero :=
            swapMat_miss m₂ r₂ s₂ i j hi.wk.wk.wk hj.wk.wk.wk hne_sw
          exact rationalEq_trans hBase.wk (rationalEq_of_eq (eE.eqTrans eS.eqSymm))
  simpa only [Δ, P₄, P₃, P₂, D₂, E₁₂, E₂₂, D, E₁, E₂, m₂, r₂, s₂, i, j, Syn.shift,
    subst_matMul, subst_signFlipMat, subst_rowElimMat, subst_swapMat,
    subst_negative, subst_scalarOne] using req

/-- When `r ≐ s`, `det(swapMat m r s) = 1`. -/
theorem determinant_swapMat_eq (m r s : PTm n) (hrs : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] rationalEq (determinant (swapMat m r s) m) scalarOne := by
  have heq : Γ ⊢[PRAAx] matEq (swapMat m r s) (identityMat m) m m := by
    refine matEq_intro _ _ m m ?_
    let Δ := lt (var 0) (Syn.shift (Syn.shift m)) :: lt (var 1) (Syn.shift (Syn.shift m)) ::
      Γ.map (Fm.shift ∘ Fm.shift)
    have hsr : Δ ⊢[PRAAx] Syn.shift (Syn.shift s) ≐ Syn.shift (Syn.shift r) := by
      simpa only [Δ, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq, Syn.shift] using
        hrs.eqSymm.shift.shift.wk.wk
    have hsw : Δ ⊢[PRAAx]
        swapMat (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s)) ≐
        swapMat (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift r)) := by
      ipra_congr (swapMat (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, hsr] using
        [subst_swapMat]
    have hc : Δ ⊢[PRAAx]
        cell (swapMat (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s)))
          (var 1) (var 0) ≐
        cell (swapMat (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift r)))
          (var 1) (var 0) :=
      cell_congr hsw (.eqRefl _) (.eqRefl _)
    have hself := matEq_at (swapMat_self (Γ := Δ) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift r)))
      (hi := (Prf.hyp1 : Δ ⊢[PRAAx] _)) (hj := Prf.hyp0)
    simpa only [Δ, Syn.shift, subst_swapMat, subst_identityMat] using
      rationalEq_trans (rationalEq_of_eq hc) hself
  exact rationalEq_trans (determinant_congr_matEq _ _ m heq) (determinant_identityMat m)

/-- When `r, s < m` and `r ≠ s`, `det(swapMat m r s) = -1`. -/
theorem determinant_swapMat_ne (m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) (hne : Γ ⊢[PRAAx] neg (r ≐ s)) :
    Γ ⊢[PRAAx] rationalEq (determinant (swapMat m r s) m) (negative scalarOne) := by
  have helper : ∀ (Δ : List (Fm PTm n)) (a b : PTm n),
      (Δ ⊢[PRAAx] lt a m) → (Δ ⊢[PRAAx] lt b m) → (Δ ⊢[PRAAx] lt a b) →
      (Δ ⊢[PRAAx] rationalEq (determinant (swapMat m a b) m) (negative scalarOne)) := by
    intro Δ a b ha hb hab
    have hf := swapMat_factor_lt m a b ha hb hab
    have hd := rationalEq_symm (determinant_congr_matEq _ _ m hf)
    have hmul := rationalEq_trans hd (determinant_matMul (Γ := Δ) _ _ m)
    have hD := determinant_signFlipMat b m hb
    have hE1 := determinant_rowElimMat_lt m a b scalarOne ha hb hab
    have hE2 := determinant_rowElimMat_gt m b a (negative scalarOne) hb ha hab
    have hm2 := rationalEq_trans (determinant_matMul (Γ := Δ) _ _ m)
      (rationalEq_trans (rationalEq_multiply_congr hE2 hE1) (ratEq_mul_one_left scalarOne))
    have hm1 := rationalEq_trans (determinant_matMul (Γ := Δ) _ _ m)
      (rationalEq_trans (rationalEq_multiply_congr hE1 hm2) (ratEq_mul_one_left scalarOne))
    exact rationalEq_trans hmul
      (rationalEq_trans (rationalEq_multiply_congr hD hm1) (ratEq_mul_one_right (negative scalarOne)))
  refine .orE (ipra_lt_trichotomy r s) (helper _ r s hr.wk hs.wk Prf.hyp0) (.orE Prf.hyp0 ?_ ?_)
  · exact .botE _ (hne.wk.wk.impE Prf.hyp0)
  · have hc := determinant_congr_matEq (Γ := Γ) (swapMat m r s) (swapMat m s r) m (swapMat_comm (Γ := Γ) m r s)
    exact rationalEq_trans hc.wk.wk (helper _ s r hs.wk.wk hr.wk.wk Prf.hyp0)

/-- Determinant of `-I_h` is `(-1)^h`. -/
theorem determinant_negIdentity (h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matNeg (identityMat h) h h) h)
      (power (negative scalarOne) h) := by
  have h1 := determinant_congr_matEq _ _ h (matNeg_eq_scaleMat (Γ := Γ) (identityMat h) h h)
  have h2 := determinant_scaleMat (Γ := Γ) (negative scalarOne) (identityMat h) h
  have h3 := rationalEq_multiply_congr (rationalEq_refl (power (negative scalarOne) h))
    (determinant_identityMat (Γ := Γ) h)
  exact rationalEq_trans h1 (rationalEq_trans h2
    (rationalEq_trans h3 (ratEq_mul_one_right (power (negative scalarOne) h))))

/-- Block-permutation matrix swapping block rows `r` and `s` among `v` blocks of size `h × h`. -/
def blockSwapMat (v h r s : PTm n) : PTm n :=
  matKron (swapMat v r s) (identityMat h) v v h h

ipra_subst blockSwapMat [subst_matKron, subst_swapMat, subst_identityMat]

/-- `blockSwapMat v h r s` is an involution when `r, s < v`. -/
theorem blockSwapMat_invol (v h r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r v) (hs : Γ ⊢[PRAAx] lt s v) :
    Γ ⊢[PRAAx] matEq
      (matMul (blockSwapMat v h r s) (blockSwapMat v h r s) (v * h) (v * h) (v * h))
      (identityMat (v * h)) (v * h) (v * h) := by
  have hm := matMul_matKron (Γ := Γ) (swapMat v r s) (identityMat h) (swapMat v r s) (identityMat h)
    v v v h h h
  have hSW := matKron_congr_matEq (swapMat_mul_self v r s hr hs) (matMul_id_left (identityMat h) h h)
  exact matEq_trans hm (matEq_trans hSW (matKron_id v h))

/-- When `r ≐ s`, `det(blockSwapMat v h r s) = 1`. -/
theorem determinant_blockSwapMat_eq (v h r s : PTm n) (hrs : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockSwapMat v h r s) (v * h)) scalarOne := by
  have hd := determinant_matKron (Γ := Γ) (swapMat v r s) (identityMat h) v h
  have hS := rationalEq_trans (power_congr_rat h (determinant_swapMat_eq v r s hrs)) (ratEq_power_one h)
  have hI := rationalEq_trans (power_congr_rat v (determinant_identityMat (Γ := Γ) h)) (ratEq_power_one v)
  exact rationalEq_trans hd (rationalEq_trans (rationalEq_multiply_congr hS hI)
    (ratEq_mul_one_right scalarOne))

/-- When `r, s < v` and `r ≠ s`, `det(blockSwapMat v h r s) = (-1)^h`. -/
theorem determinant_blockSwapMat_ne (v h r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r v) (hs : Γ ⊢[PRAAx] lt s v) (hne : Γ ⊢[PRAAx] neg (r ≐ s)) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockSwapMat v h r s) (v * h))
      (power (negative scalarOne) h) := by
  have hd := determinant_matKron (Γ := Γ) (swapMat v r s) (identityMat h) v h
  have hS := power_congr_rat h (determinant_swapMat_ne v r s hr hs hne)
  have hI := rationalEq_trans (power_congr_rat v (determinant_identityMat (Γ := Γ) h)) (ratEq_power_one v)
  exact rationalEq_trans hd (rationalEq_trans (rationalEq_multiply_congr hS hI)
    (ratEq_mul_one_right (power (negative scalarOne) h)))

/-! ## Section 2: Universal `2 × 2` Block Schur Complement Determinant Theorem -/

/-- Any `(p + q) × (p + q)` matrix decomposes into four `subMat` blocks. -/
theorem matEq_vcat_hcat_subMat (A p q : PTm n) :
    Γ ⊢[PRAAx] matEq A
      (vcatMat
        (hcatMat (subMat A zero zero p p) (subMat A zero p p q) p p q)
        (hcatMat (subMat A p zero q p) (subMat A p p q q) q p q) p q (p + q))
      (p + q) (p + q) := by
  have hv := matEq_vcat_subMat (Γ := Γ) A p q (p + q)
  have ht := matEq_hcat_subMat (Γ := Γ) (subMat A zero zero p (p + q)) p p q
  have hb := matEq_hcat_subMat (Γ := Γ) (subMat A p zero q (p + q)) q p q
  have hzp : Γ ⊢[PRAAx] le (zero + p) p := le_congr (ipra_zero_add p).eqSymm (.eqRefl p) (le_refl p)
  have hzq : Γ ⊢[PRAAx] le (zero + q) q := le_congr (ipra_zero_add q).eqSymm (.eqRefl q) (le_refl q)
  have hzpq : Γ ⊢[PRAAx] le (zero + p) (p + q) :=
    le_congr (ipra_zero_add p).eqSymm (.eqRefl (p + q)) (ipra_le_add_right p q)
  have t1 := matEq_trans
    (matEq_subMat_subMat (A := A) (r0 := zero) (c0 := zero) (M0 := p) (N0 := p + q)
      (r1 := zero) (c1 := zero) (M := p) (N := p) hzp hzpq)
    (matEq_of_eq p p (subMat_congr (.eqRefl A) (ipra_zero_add zero) (ipra_zero_add zero)
      (.eqRefl p) (.eqRefl p)))
  have t2 := matEq_trans
    (matEq_subMat_subMat (A := A) (r0 := zero) (c0 := zero) (M0 := p) (N0 := p + q)
      (r1 := zero) (c1 := p) (M := p) (N := q) hzp (le_refl (p + q)))
    (matEq_of_eq p q (subMat_congr (.eqRefl A) (ipra_zero_add zero) (ipra_zero_add p)
      (.eqRefl p) (.eqRefl q)))
  have b1 := matEq_trans
    (matEq_subMat_subMat (A := A) (r0 := p) (c0 := zero) (M0 := q) (N0 := p + q)
      (r1 := zero) (c1 := zero) (M := q) (N := p) hzq hzpq)
    (matEq_of_eq q p (subMat_congr (.eqRefl A) (ipra_add_zero p) (ipra_zero_add zero)
      (.eqRefl q) (.eqRefl p)))
  have b2 := matEq_trans
    (matEq_subMat_subMat (A := A) (r0 := p) (c0 := zero) (M0 := q) (N0 := p + q)
      (r1 := zero) (c1 := p) (M := q) (N := q) hzq (le_refl (p + q)))
    (matEq_of_eq q q (subMat_congr (.eqRefl A) (ipra_add_zero p) (ipra_zero_add p)
      (.eqRefl q) (.eqRefl q)))
  exact matEq_trans hv (matEq_vcatMat
    (matEq_trans ht (matEq_hcatMat t1 t2))
    (matEq_trans hb (matEq_hcatMat b1 b2)))

/-- Schur complement `A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` of the top-left `p × p` block of `A`. -/
def blockSchur (A p q : PTm n) : PTm n :=
  matSub (subMat A p p q q)
    (matMul (matMul (subMat A p zero q p) (ratInv (subMat A zero zero p p) p) q p p)
      (subMat A zero p p q) q p q) q q

ipra_subst blockSchur [subst_matSub, subst_subMat, subst_matMul, subst_ratInv, PTm.subst_zero]

/-- `blockSchur A p q` respects `matEq A B (p + q) (p + q)` when `det A₁₁ ≠ 0`. -/
theorem blockSchur_congr_matEq {A B p q : PTm n}
    (hAB : Γ ⊢[PRAAx] matEq A B (p + q) (p + q))
    (hA11 : Γ ⊢[PRAAx] nonzero (determinant (subMat A zero zero p p) p)) :
    Γ ⊢[PRAAx] matEq (blockSchur A p q) (blockSchur B p q) q q := by
  have hzpq : Γ ⊢[PRAAx] le (zero + p) (p + q) :=
    le_congr (ipra_zero_add p).eqSymm (.eqRefl (p + q)) (ipra_le_add_right p q)
  have e11 : Γ ⊢[PRAAx] matEq (subMat A zero zero p p) (subMat B zero zero p p) p p :=
    matEq_subMat hzpq hzpq hAB
  have e12 : Γ ⊢[PRAAx] matEq (subMat A zero p p q) (subMat B zero p p q) p q :=
    matEq_subMat hzpq (le_refl (p + q)) hAB
  have e21 : Γ ⊢[PRAAx] matEq (subMat A p zero q p) (subMat B p zero q p) q p :=
    matEq_subMat (le_refl (p + q)) hzpq hAB
  have e22 : Γ ⊢[PRAAx] matEq (subMat A p p q q) (subMat B p p q q) q q :=
    matEq_subMat (le_refl (p + q)) (le_refl (p + q)) hAB
  have eInv := ratInv_congr_matEq e11 hA11
  exact matSub_congr_matEq e22 (matMul_congr_matEq (matMul_congr_matEq e21 eInv) e12)

/-- Block lower-unit elimination factorizes `(p + q) × (p + q)` matrices into block upper triangular
form with diagonal blocks `A₁₁` and `blockSchur A p q`. -/
theorem matMul_blockLowerTri_schur (A p q : PTm n)
    (hA11 : Γ ⊢[PRAAx] nonzero (determinant (subMat A zero zero p p) p)) :
    Γ ⊢[PRAAx] matEq
      (matMul
        (blockLowerTri (identityMat p)
          (matNeg (matMul (subMat A p zero q p) (ratInv (subMat A zero zero p p) p) q p p) q p)
          (identityMat q) p q)
        A (p + q) (p + q) (p + q))
      (blockUpperTri (subMat A zero zero p p) (subMat A zero p p q) (blockSchur A p q) p q)
      (p + q) (p + q) := by
  let A₁₁ := subMat A zero zero p p
  let A₁₂ := subMat A zero p p q
  let A₂₁ := subMat A p zero q p
  let A₂₂ := subMat A p p q q
  let K := matMul A₂₁ (ratInv A₁₁ p) q p p
  let L := blockLowerTri (identityMat p) (matNeg K q p) (identityMat q) p q
  let H₁ := hcatMat A₁₁ A₁₂ p p q
  let H₂ := hcatMat A₂₁ A₂₂ q p q
  have hDec := matEq_vcat_hcat_subMat (Γ := Γ) A p q
  have hLA := matMul_congr_right L (p + q) (p + q) (p + q) hDec
  have hVcat := matMul_vcat_left (Γ := Γ) (hcatMat (identityMat p) (zeroMat p q) p p q)
    (hcatMat (matNeg K q p) (identityMat q) q p q) (vcatMat H₁ H₂ p q (p + q)) p q (p + q) (p + q)
  have hTop : Γ ⊢[PRAAx] matEq
      (matMul (hcatMat (identityMat p) (zeroMat p q) p p q) (vcatMat H₁ H₂ p q (p + q)) p (p + q) (p + q))
      H₁ p (p + q) := by
    have hm := matMul_hcat_vcat (Γ := Γ) (identityMat p) (zeroMat p q) H₁ H₂ p p q (p + q)
    have ha := matAdd_congr_matEq (matMul_id_left (Γ := Γ) H₁ p (p + q)) (matMul_zero_left (Γ := Γ) p q (p + q) H₂)
    exact matEq_trans hm (matEq_trans ha (matAdd_zero_right H₁ p (p + q)))
  have hBot : Γ ⊢[PRAAx] matEq
      (matMul (hcatMat (matNeg K q p) (identityMat q) q p q) (vcatMat H₁ H₂ p q (p + q)) q (p + q) (p + q))
      (hcatMat (zeroMat q p) (blockSchur A p q) q p q) q (p + q) := by
    have hm := matMul_hcat_vcat (Γ := Γ) (matNeg K q p) (identityMat q) H₁ H₂ q p q (p + q)
    have hmLeft := matMul_hcat_right (Γ := Γ) (matNeg K q p) A₁₁ A₁₂ q p p q
    have hKA11 : Γ ⊢[PRAAx] matEq (matMul K A₁₁ q p p) A₂₁ q p :=
      matEq_trans (matMul_assoc A₂₁ (ratInv A₁₁ p) A₁₁ q p p p)
        (matEq_trans (matMul_congr_right A₂₁ q p p (ratInv_mul_left A₁₁ p hA11))
          (matMul_id_right A₂₁ q p))
    have hb1 : Γ ⊢[PRAAx] matEq (matMul (matNeg K q p) A₁₁ q p p) (matNeg A₂₁ q p) q p :=
      matEq_trans (matMul_neg_left K A₁₁ q p p) (matNeg_congr_matEq hKA11)
    have hb2 : Γ ⊢[PRAAx] matEq (matMul (matNeg K q p) A₁₂ q p q)
        (matNeg (matMul K A₁₂ q p q) q q) q q :=
      matMul_neg_left (Γ := Γ) K A₁₂ q p q
    have ha1 := matEq_trans hmLeft (matEq_hcatMat hb1 hb2)
    have ha2 := matMul_id_left (Γ := Γ) H₂ q (p + q)
    have hs := matEq_trans hm (matEq_trans (matAdd_congr_matEq ha1 ha2)
      (matEq_matAdd_hcatMat (matNeg A₂₁ q p) (matNeg (matMul K A₁₂ q p q) q q) A₂₁ A₂₂ q p q))
    have hc1 := matEq_trans (matAdd_comm (Γ := Γ) (matNeg A₂₁ q p) A₂₁ q p) (matAdd_neg_cancel (Γ := Γ) A₂₁ q p)
    have hc2 := matAdd_comm (Γ := Γ) (matNeg (matMul K A₁₂ q p q) q q) A₂₂ q q
    exact matEq_trans hs (matEq_hcatMat hc1 hc2)
  exact matEq_trans hLA (matEq_trans hVcat (matEq_vcatMat hTop hBot))

/-- **Universal 2×2 block Schur-complement determinant theorem**:
`det A = det A₁₁ · det(A₂₂ - A₂₁ A₁₁⁻¹ A₁₂)`. -/
theorem determinant_blockSchur (A p q : PTm n)
    (hA11 : Γ ⊢[PRAAx] nonzero (determinant (subMat A zero zero p p) p)) :
    Γ ⊢[PRAAx] rationalEq (determinant A (p + q))
      (multiply (determinant (subMat A zero zero p p) p) (determinant (blockSchur A p q) q)) := by
  let K := matMul (subMat A p zero q p) (ratInv (subMat A zero zero p p) p) q p p
  let L := blockLowerTri (identityMat p) (matNeg K q p) (identityMat q) p q
  have hDetL : Γ ⊢[PRAAx] rationalEq (determinant L (p + q)) scalarOne :=
    rationalEq_trans (determinant_blockLowerTri (identityMat p) (matNeg K q p) (identityMat q) p q)
      (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat p) (determinant_identityMat q))
        (ratEq_mul_one_left scalarOne))
  have hLHS : Γ ⊢[PRAAx] rationalEq (determinant A (p + q))
      (determinant (matMul L A (p + q) (p + q) (p + q)) (p + q)) :=
    rationalEq_symm (rationalEq_trans (determinant_matMul (Γ := Γ) L A (p + q))
      (rationalEq_trans (rationalEq_multiply_congr hDetL (rationalEq_refl (determinant A (p + q))))
        (ratEq_mul_one_left (determinant A (p + q)))))
  have hSchur := determinant_congr_matEq _ _ (p + q) (matMul_blockLowerTri_schur A p q hA11)
  have hRHS := determinant_blockUpperTri (Γ := Γ) (subMat A zero zero p p) (subMat A zero p p q) (blockSchur A p q) p q
  exact rationalEq_trans hLHS (rationalEq_trans hSchur hRHS)

/-- `p`-adic valuation additivity for the 2×2 block Schur complement. -/
theorem val_determinant_blockSchur (r A p q : PTm n) (hr : Γ ⊢[PRAAx] prime r)
    (hA11 : Γ ⊢[PRAAx] nonzero (determinant (subMat A zero zero p p) p))
    (hS : Γ ⊢[PRAAx] nonzero (determinant (blockSchur A p q) q)) :
    Γ ⊢[PRAAx] nonzero (determinant A (p + q)) ⋏
      ZT.eq (value r (determinant A (p + q)))
        (value r (determinant (subMat A zero zero p p) p) + value r (determinant (blockSchur A p q) q)) := by
  have vm := value_multiply r (determinant (subMat A zero zero p p) p)
    (determinant (blockSchur A p q) q) hr hA11 hS
  have hc := congr_value r (determinant A (p + q))
    (multiply (determinant (subMat A zero zero p p) p) (determinant (blockSchur A p q) q))
    hr vm.andE₁ (determinant_blockSchur A p q hA11)
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq vm.andE₂
  rw [eC, eM]

/-- If the first block column `[A₁₁; A₂₁]` is zero (with `1 ≤ p`), then `det A = 0`. -/
theorem determinant_zero_first_block_col (A p q : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hA11 : Γ ⊢[PRAAx] matEq (subMat A zero zero p p) (zeroMat p p) p p)
    (hA21 : Γ ⊢[PRAAx] matEq (subMat A p zero q p) (zeroMat q p) q p) :
    Γ ⊢[PRAAx] rationalEq (determinant A (p + q)) scalarZero := by
  let A₁₁ := subMat A zero zero p p
  let A₁₂ := subMat A zero p p q
  let A₂₂ := subMat A p p q q
  have hU : Γ ⊢[PRAAx] matEq A (blockUpperTri A₁₁ A₁₂ A₂₂ p q) (p + q) (p + q) :=
    matEq_trans (matEq_vcat_hcat_subMat A p q)
      (matEq_vcatMat (matEq_refl _ p (p + q)) (matEq_hcatMat hA21 (matEq_refl A₂₂ q q)))
  have hDet1 := rationalEq_trans (determinant_congr_matEq _ _ (p + q) hU)
    (determinant_blockUpperTri A₁₁ A₁₂ A₂₂ p q)
  have hZ11 : Γ ⊢[PRAAx] rationalEq (determinant A₁₁ p) scalarZero :=
    rationalEq_trans (determinant_congr_matEq A₁₁ (zeroMat p p) p hA11) (determinant_zeroMat p hp)
  exact rationalEq_trans hDet1 (ratEq_mul_zero_left (determinant A₂₂ q) hZ11)

/-! ## Section 3: Uniform `h × h` Block-Grid Algebra (`blk`) -/

/-- `(r, c)`-th `h × h` block of a block matrix `A`. -/
def blk (A r c h : PTm n) : PTm n :=
  subMat A (r * h) (c * h) h h

ipra_subst blk [subst_subMat, PTm.subst_mul]

theorem blk_congr {A A' r r' c c' h h' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r ≐ r')
    (hc : Γ ⊢[PRAAx] c ≐ c') (hh : Γ ⊢[PRAAx] h ≐ h') :
    Γ ⊢[PRAAx] blk A r c h ≐ blk A' r' c' h' :=
  subMat_congr hA (congrMul hr hh) (congrMul hc hh) hh hh

theorem blk_at (A r c h i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (blk A r c h) i j ≐ cell A (r * h + i) (c * h + j) :=
  subMat_at A (r * h) (c * h) h h i j hi hj

theorem blk_congr_matEq {A B u v h r c : PTm n}
    (hAB : Γ ⊢[PRAAx] matEq A B (u * h) (v * h))
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk A r c h) (blk B r c h) h h := by
  refine matEq_intro _ _ h h ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let u₂ := Syn.shift (Syn.shift u)
  let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h)
  let r₂ := Syn.shift (Syn.shift r)
  let c₂ := Syn.shift (Syn.shift c)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hAB₂ : Δ ⊢[PRAAx] matEq A₂ B₂ (u₂ * h₂) (v₂ * h₂) := by
    simpa only [Δ, A₂, B₂, u₂, v₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, PTm.subst_mul, Syn.shift] using hAB.shift.shift.wk.wk
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have h1 := blk_at (Γ := Δ) A₂ r₂ c₂ h₂ i j Prf.hyp1 Prf.hyp0
  have h2 := matEq_at hAB₂ (ipra_lt_mul_add hr₂ Prf.hyp1) (ipra_lt_mul_add hc₂ Prf.hyp0)
  have h3 := blk_at (Γ := Δ) B₂ r₂ c₂ h₂ i j Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, B₂, h₂, r₂, c₂, i, j, Syn.shift, subst_blk] using
    rationalEq_trans (rationalEq_of_eq h1) (rationalEq_trans h2 (rationalEq_of_eq h3.eqSymm))

/-- Extensionality by `h × h` blocks on `(u * h) × (v * h)`. -/
theorem matEq_of_blk (A B u v h : PTm n)
    (hblk : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift v)) ⟶
        matEq (blk (Syn.shift (Syn.shift A)) (var 1) (var 0) (Syn.shift (Syn.shift h)))
          (blk (Syn.shift (Syn.shift B)) (var 1) (var 0) (Syn.shift (Syn.shift h)))
          (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h))))) :
    Γ ⊢[PRAAx] matEq A B (u * h) (v * h) := by
  refine matEq_intro A B (u * h) (v * h) ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let u₂ := Syn.shift (Syn.shift u)
  let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h)
  let x : PTm (n + 2) := var 1
  let y : PTm (n + 2) := var 0
  let Δ := lt y (v₂ * h₂) :: lt x (u₂ * h₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hx : Δ ⊢[PRAAx] lt x (u₂ * h₂) := Prf.hyp1
  have hy : Δ ⊢[PRAAx] lt y (v₂ * h₂) := Prf.hyp0
  have hmh := lt_factor_right hx
  have hdx := div_mod_at (x := x) hmh
  have hdy := div_mod_at (x := y) hmh
  let r := quo x h₂
  let i := rem x h₂
  let c := quo y h₂
  let j := rem y h₂
  have hr : Δ ⊢[PRAAx] lt r u₂ := kron_quo_lt hx
  have hc : Δ ⊢[PRAAx] lt c v₂ := kron_quo_lt hy
  have hi : Δ ⊢[PRAAx] lt i h₂ := hdx.andE₂
  have hj : Δ ⊢[PRAAx] lt j h₂ := hdy.andE₂
  have hblk₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u₂) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift v₂)) ⟶
        matEq (blk (Syn.shift (Syn.shift A₂)) (var 1) (var 0) (Syn.shift (Syn.shift h₂)))
          (blk (Syn.shift (Syn.shift B₂)) (var 1) (var 0) (Syn.shift (Syn.shift h₂)))
          (Syn.shift (Syn.shift h₂)) (Syn.shift (Syn.shift h₂)))) := by
    have hsh := hblk.shift.shift
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_blk,
      Syn.subst_var, up_var_zero, up2_var_one, subst_up_shift, subst_up2_shift2] at hsh
    simpa only [Δ, A₂, B₂, u₂, v₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
      Syn.shift] using hsh.wk.wk
  have ha1 : Δ ⊢[PRAAx] lt r u₂ ⟶
      .all (lt (var 0) (Syn.shift v₂) ⟶
        matEq (blk (Syn.shift A₂) (Syn.shift r) (var 0) (Syn.shift h₂))
          (blk (Syn.shift B₂) (Syn.shift r) (var 0) (Syn.shift h₂))
          (Syn.shift h₂) (Syn.shift h₂)) := by
    have hi := hblk₂.allE r
    simp only [Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_blk, Syn.subst_var,
      up_var_zero, subst_up_shift, Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one] at hi
    exact hi
  have ha2 : Δ ⊢[PRAAx] lt c v₂ ⟶ matEq (blk A₂ r c h₂) (blk B₂ r c h₂) h₂ h₂ := by
    have hc_imp := (ha1.impE hr).allE c
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_blk, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] at hc_imp
    exact hc_imp
  have hRC : Δ ⊢[PRAAx] matEq (blk A₂ r c h₂) (blk B₂ r c h₂) h₂ h₂ := ha2.impE hc
  have hmid := matEq_at hRC hi hj
  have hpx : Δ ⊢[PRAAx] x ≐ r * h₂ + i := hdx.andE₁.eqTrans (congrAdd (mul_comm h₂ r) (.eqRefl i))
  have hpy : Δ ⊢[PRAAx] y ≐ c * h₂ + j := hdy.andE₁.eqTrans (congrAdd (mul_comm h₂ c) (.eqRefl j))
  have hA := (cell_congr (.eqRefl A₂) hpx hpy).eqTrans (blk_at A₂ r c h₂ i j hi hj).eqSymm
  have hB := (blk_at B₂ r c h₂ i j hi hj).eqTrans (cell_congr (.eqRefl B₂) hpx hpy).eqSymm
  simpa only [Δ, A₂, B₂, u₂, v₂, h₂, x, y, PTm.subst_mul, Syn.shift] using
    rationalEq_trans (rationalEq_of_eq hA) (rationalEq_trans hmid (rationalEq_of_eq hB))

/-- `blk` of `zeroMat`. -/
theorem blk_zeroMat (u v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (zeroMat (u * h) (v * h)) r c h) (zeroMat h h) h h := by
  refine matEq_intro _ _ h h ?_
  let u₂ := Syn.shift (Syn.shift u)
  let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h)
  let r₂ := Syn.shift (Syn.shift r)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) h₂ :: lt (var 1) h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have e1 := blk_at (Γ := Δ) (zeroMat (u₂ * h₂) (v₂ * h₂)) r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have e2 := zeroMat_at (Γ := Δ) (u₂ * h₂) (v₂ * h₂) (r₂ * h₂ + var 1) (c₂ * h₂ + var 0)
    (ipra_lt_mul_add hr₂ Prf.hyp1) (ipra_lt_mul_add hc₂ Prf.hyp0)
  have e3 := zeroMat_at (Γ := Δ) h₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, u₂, v₂, h₂, r₂, c₂, Syn.shift, subst_blk, subst_zeroMat, PTm.subst_mul] using
    rationalEq_of_eq (e1.eqTrans (e2.eqTrans e3.eqSymm))

/-- Diagonal block of `identityMat (u * h)` is `identityMat h`. -/
theorem blk_identityMat_diag (u h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hrc : Γ ⊢[PRAAx] r ≐ c) :
    Γ ⊢[PRAAx] matEq (blk (identityMat (u * h)) r c h) (identityMat h) h h := by
  refine matEq_intro _ _ h h ?_
  let u₂ := Syn.shift (Syn.shift u)
  let h₂ := Syn.shift (Syn.shift h)
  let r₂ := Syn.shift (Syn.shift r)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) h₂ :: lt (var 1) h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hrc₂ : Δ ⊢[PRAAx] r₂ ≐ c₂ := by
    simpa only [Δ, r₂, c₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq, Syn.shift] using
      hrc.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ u₂ := lt_congr hrc₂ (.eqRefl u₂) hr₂
  have e1 := blk_at (Γ := Δ) (identityMat (u₂ * h₂)) r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hid := identityMat_at (u₂ * h₂) (r₂ * h₂ + var 1) (c₂ * h₂ + var 0)
    (ipra_lt_mul_add hr₂ Prf.hyp1) (ipra_lt_mul_add hc₂ Prf.hyp0)
  have hcon := condVal_congr (isEq_congr (congrAdd (congrMul hrc₂ (.eqRefl h₂)) (.eqRefl (var 1)))
    (.eqRefl (c₂ * h₂ + var 0))) (.eqRefl scalarOne) (.eqRefl scalarZero)
  have eq : Δ ⊢[PRAAx] cell (blk (identityMat (u₂ * h₂)) r₂ c₂ h₂) (var 1) (var 0) ≐
      cell (identityMat h₂) (var 1) (var 0) := by
    refine e1.eqTrans (hid.eqTrans (hcon.eqTrans ?_))
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · exact (condVal_one (isEq_of_eq (congrAdd (.eqRefl (c₂ * h₂)) Prf.hyp0))).eqTrans
        (identityMat_diag h₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
    · have hne : (neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx] neg (c₂ * h₂ + var 1 ≐ c₂ * h₂ + var 0) :=
        .impI (Prf.hyp1.impE (add_left_cancel (a := c₂ * h₂) Prf.hyp0))
      exact (condVal_zero (isEq_of_ne hne)).eqTrans
        (identityMat_off h₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
  simpa only [Δ, u₂, h₂, r₂, c₂, Syn.shift, subst_blk, subst_identityMat, PTm.subst_mul] using
    rationalEq_of_eq eq

/-- Off-diagonal block of `identityMat (u * h)` is `zeroMat h h`. -/
theorem blk_identityMat_off (u h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c u)
    (hne : Γ ⊢[PRAAx] neg (r ≐ c)) :
    Γ ⊢[PRAAx] matEq (blk (identityMat (u * h)) r c h) (zeroMat h h) h h := by
  refine matEq_intro _ _ h h ?_
  let u₂ := Syn.shift (Syn.shift u)
  let h₂ := Syn.shift (Syn.shift h)
  let r₂ := Syn.shift (Syn.shift r)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) h₂ :: lt (var 1) h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ u₂ := by
    simpa only [Δ, c₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have hne₂ : Δ ⊢[PRAAx] neg (r₂ ≐ c₂) := by
    simpa only [Δ, r₂, c₂, Fm.shift, List.map_map, Function.comp_apply, neg, Fm.subst_imp,
      Fm.subst_eq, Fm.subst_bot, Syn.shift] using hne.shift.shift.wk.wk
  have hne_cell : Δ ⊢[PRAAx] neg (r₂ * h₂ + var 1 ≐ c₂ * h₂ + var 0) := by
    refine .impI ?_
    have he : ((r₂ * h₂ + var 1 ≐ c₂ * h₂ + var 0) :: Δ) ⊢[PRAAx] h₂ * r₂ + var 1 ≐ h₂ * c₂ + var 0 :=
      ((congrAdd (mul_comm r₂ h₂) (.eqRefl (var 1))).eqSymm.eqTrans Prf.hyp0).eqTrans
        (congrAdd (mul_comm c₂ h₂) (.eqRefl (var 0)))
    exact hne₂.wk.impE (euclid_unique he Prf.hyp2 Prf.hyp1).andE₁
  have e1 := blk_at (Γ := Δ) (identityMat (u₂ * h₂)) r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have e2 := identityMat_off (u₂ * h₂) (r₂ * h₂ + var 1) (c₂ * h₂ + var 0)
    (ipra_lt_mul_add hr₂ Prf.hyp1) (ipra_lt_mul_add hc₂ Prf.hyp0) hne_cell
  have e3 := zeroMat_at (Γ := Δ) h₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, u₂, h₂, r₂, c₂, Syn.shift, subst_blk, subst_identityMat, subst_zeroMat,
    PTm.subst_mul] using rationalEq_of_eq (e1.eqTrans (e2.eqTrans e3.eqSymm))

/-- `blk` commutes with `matAdd`. -/
theorem blk_matAdd (A B u v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (matAdd A B (u * h) (v * h)) r c h)
      (matAdd (blk A r c h) (blk B r c h) h h) h h := by
  refine matEq_intro _ _ h h ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let r₂ := Syn.shift (Syn.shift r); let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) h₂ :: lt (var 1) h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have eL := (blk_at (Γ := Δ) (matAdd A₂ B₂ (u₂ * h₂) (v₂ * h₂)) r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (matAdd_at A₂ B₂ (u₂ * h₂) (v₂ * h₂) (r₂ * h₂ + var 1) (c₂ * h₂ + var 0)
      (ipra_lt_mul_add hr₂ Prf.hyp1) (ipra_lt_mul_add hc₂ Prf.hyp0))
  have eR := (matAdd_at (Γ := Δ) (blk A₂ r₂ c₂ h₂) (blk B₂ r₂ c₂ h₂) h₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (add_congr (blk_at A₂ r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
      (blk_at B₂ r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  simpa only [Δ, A₂, B₂, u₂, v₂, h₂, r₂, c₂, Syn.shift, subst_blk, subst_matAdd, PTm.subst_mul] using
    rationalEq_of_eq (eL.eqTrans eR.eqSymm)

/-- `blk` commutes with `matNeg`. -/
theorem blk_matNeg (A u v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (matNeg A (u * h) (v * h)) r c h)
      (matNeg (blk A r c h) h h) h h := by
  refine matEq_intro _ _ h h ?_
  let A₂ := Syn.shift (Syn.shift A)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let r₂ := Syn.shift (Syn.shift r); let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) h₂ :: lt (var 1) h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have eL := (blk_at (Γ := Δ) (matNeg A₂ (u₂ * h₂) (v₂ * h₂)) r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (matNeg_at A₂ (u₂ * h₂) (v₂ * h₂) (r₂ * h₂ + var 1) (c₂ * h₂ + var 0)
      (ipra_lt_mul_add hr₂ Prf.hyp1) (ipra_lt_mul_add hc₂ Prf.hyp0))
  have eR := (matNeg_at (Γ := Δ) (blk A₂ r₂ c₂ h₂) h₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (negative_congr (blk_at A₂ r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  simpa only [Δ, A₂, u₂, v₂, h₂, r₂, c₂, Syn.shift, subst_blk, subst_matNeg, PTm.subst_mul] using
    rationalEq_of_eq (eL.eqTrans eR.eqSymm)

/-- `blk` commutes with `matSub`. -/
theorem blk_matSub (A B u v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (matSub A B (u * h) (v * h)) r c h)
      (matSub (blk A r c h) (blk B r c h) h h) h h :=
  matEq_trans (blk_matAdd A (matNeg B (u * h) (v * h)) u v h r c hr hc)
    (matAdd_congr_matEq (matEq_refl (blk A r c h) h h) (blk_matNeg B u v h r c hr hc))

/-- `blk` commutes with `scaleMat`. -/
theorem blk_scaleMat (s A u v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (scaleMat s A (u * h) (v * h)) r c h)
      (scaleMat s (blk A r c h) h h) h h := by
  refine matEq_intro _ _ h h ?_
  let s₂ := Syn.shift (Syn.shift s); let A₂ := Syn.shift (Syn.shift A)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let r₂ := Syn.shift (Syn.shift r); let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) h₂ :: lt (var 1) h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have eL := (blk_at (Γ := Δ) (scaleMat s₂ A₂ (u₂ * h₂) (v₂ * h₂)) r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (scaleMat_at s₂ A₂ (u₂ * h₂) (v₂ * h₂) (r₂ * h₂ + var 1) (c₂ * h₂ + var 0)
      (ipra_lt_mul_add hr₂ Prf.hyp1) (ipra_lt_mul_add hc₂ Prf.hyp0))
  have eR := (scaleMat_at (Γ := Δ) s₂ (blk A₂ r₂ c₂ h₂) h₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (multiply_congr (.eqRefl s₂) (blk_at A₂ r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  simpa only [Δ, s₂, A₂, u₂, v₂, h₂, r₂, c₂, Syn.shift, subst_blk, subst_scaleMat, PTm.subst_mul] using
    rationalEq_of_eq (eL.eqTrans eR.eqSymm)

/-- `(r, c)`-th block of `Aᵀ` is the transpose of the `(c, r)`-th block of `A`. -/
theorem blk_transpose (A u v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r v) (hc : Γ ⊢[PRAAx] lt c u) :
    Γ ⊢[PRAAx] matEq (blk (transpose A (u * h) (v * h)) r c h)
      (transpose (blk A c r h) h h) h h := by
  refine matEq_intro _ _ h h ?_
  let A₂ := Syn.shift (Syn.shift A)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let r₂ := Syn.shift (Syn.shift r); let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) h₂ :: lt (var 1) h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ v₂ := by
    simpa only [Δ, r₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ u₂ := by
    simpa only [Δ, c₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have eL := (blk_at (Γ := Δ) (transpose A₂ (u₂ * h₂) (v₂ * h₂)) r₂ c₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (transpose_lookup A₂ (u₂ * h₂) (v₂ * h₂) (r₂ * h₂ + var 1) (c₂ * h₂ + var 0)
      (ipra_lt_mul_add hr₂ Prf.hyp1) (ipra_lt_mul_add hc₂ Prf.hyp0))
  have eR := (transpose_lookup (Γ := Δ) (blk A₂ c₂ r₂ h₂) h₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (blk_at A₂ c₂ r₂ h₂ (var 0) (var 1) Prf.hyp0 Prf.hyp1)
  simpa only [Δ, A₂, u₂, v₂, h₂, r₂, c₂, Syn.shift, subst_blk, subst_transpose, PTm.subst_mul] using
    rationalEq_of_eq (eL.eqTrans eR.eqSymm)

/-- `(r, c)`-th `h × h` block of `A ⊗ B` is `A_{r,c} • B`. -/
theorem blk_matKron (A B u v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (matKron A B u v h h) r c h)
      (scaleMat (cell A r c) B h h) h h := by
  refine matEq_intro _ _ h h ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let r₂ := Syn.shift (Syn.shift r); let c₂ := Syn.shift (Syn.shift c)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have eL1 := blk_at (Γ := Δ) (matKron A₂ B₂ u₂ v₂ h₂ h₂) r₂ c₂ h₂ i j Prf.hyp1 Prf.hyp0
  have eL2 := cell_congr (Γ := Δ) (.eqRefl (matKron A₂ B₂ u₂ v₂ h₂ h₂))
    (congrAdd (mul_comm r₂ h₂) (.eqRefl i)) (congrAdd (mul_comm c₂ h₂) (.eqRefl j))
  have eL3 := matKron_read A₂ B₂ u₂ v₂ h₂ h₂ r₂ i c₂ j hr₂ Prf.hyp1 hc₂ Prf.hyp0
  have eR := scaleMat_at (Γ := Δ) (cell A₂ r₂ c₂) B₂ h₂ h₂ i j Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, B₂, u₂, v₂, h₂, r₂, c₂, i, j, Syn.shift, subst_blk, subst_matKron,
    subst_scaleMat, subst_cell] using rationalEq_of_eq (eL1.eqTrans (eL2.eqTrans (eL3.eqTrans eR.eqSymm)))

/-- Left multiplication by `blockSwapMat u h r₀ s₀` swaps block rows `r₀` and `s₀`. -/
theorem blk_blockSwap_left (A u v h r₀ s₀ r c : PTm n)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ u) (hs₀ : Γ ⊢[PRAAx] lt s₀ u)
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq
      (blk (matMul (blockSwapMat u h r₀ s₀) A (u * h) (u * h) (v * h)) r c h)
      (blk A (swapIdx r₀ s₀ r) c h) h h := by
  refine matEq_intro _ _ h h ?_
  let A₂ := Syn.shift (Syn.shift A)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let r₀₂ := Syn.shift (Syn.shift r₀)
  let s₀₂ := Syn.shift (Syn.shift s₀); let r₂ := Syn.shift (Syn.shift r)
  let c₂ := Syn.shift (Syn.shift c)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₀₂ : Δ ⊢[PRAAx] lt r₀₂ u₂ := by
    simpa only [Δ, r₀₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr₀.shift.shift.wk.wk
  have hs₀₂ : Δ ⊢[PRAAx] lt s₀₂ u₂ := by
    simpa only [Δ, s₀₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hs₀.shift.shift.wk.wk
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  let B₂ := blockSwapMat u₂ h₂ r₀₂ s₀₂
  let x := r₂ * h₂ + i
  let y := c₂ * h₂ + j
  have hx : Δ ⊢[PRAAx] lt x (u₂ * h₂) := ipra_lt_mul_add hr₂ hi
  have hy : Δ ⊢[PRAAx] lt y (v₂ * h₂) := ipra_lt_mul_add hc₂ hj
  let r' := swapIdx r₀₂ s₀₂ r₂
  have hr' : Δ ⊢[PRAAx] lt r' u₂ := swapIdx_lt r₀₂ s₀₂ r₂ u₂ hr₀₂ hs₀₂ hr₂
  let k₀ := r' * h₂ + i
  have hk₀ : Δ ⊢[PRAAx] lt k₀ (u₂ * h₂) := ipra_lt_mul_add hr' hi
  have hhit : Δ ⊢[PRAAx] inst2 scalarBody k₀
      (scalarData (matrix B₂ (u₂ * h₂) (u₂ * h₂)) (matrix A₂ (u₂ * h₂) (v₂ * h₂)) x y) ≐
      embed (cell A₂ k₀ y) := by
    have hb := scalar_body_at (Γ := Δ) (matrix B₂ (u₂ * h₂) (u₂ * h₂))
      (matrix A₂ (u₂ * h₂) (v₂ * h₂)) x y k₀
    have hcSW := (cell_congr (.eqRefl B₂) (congrAdd (mul_comm r₂ h₂) (.eqRefl i))
      (congrAdd (mul_comm r' h₂) (.eqRefl i))).eqTrans
      (matKron_read (swapMat u₂ r₀₂ s₀₂) (identityMat h₂) u₂ u₂ h₂ h₂ r₂ i r' i hr₂ hi hr' hi)
    have hcellB : Δ ⊢[PRAAx] rationalEq (cell B₂ x k₀) scalarOne :=
      rationalEq_trans
        (rationalEq_of_eq (hcSW.eqTrans (multiply_congr (swapMat_hit u₂ r₀₂ s₀₂ r₂ r' hr₂ hr' (.eqRefl r'))
          (identityMat_diag h₂ i i hi hi (.eqRefl i)))))
        (ratEq_mul_one_left scalarOne)
    have hB := (matrix_lookup (Γ := Δ) B₂ (u₂ * h₂) (u₂ * h₂) x k₀ hx hk₀).eqTrans
      (((embed_eq_iff (Γ := Δ) _ _).iffMpr hcellB).eqTrans embed_one)
    have hA := matrix_lookup (Γ := Δ) A₂ (u₂ * h₂) (v₂ * h₂) k₀ y hk₀ hy
    exact hb.eqTrans ((qmul_congr hB hA).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have hzero : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (u₂ * h₂)) ⟶ neg (var 0 ≐ Syn.shift k₀) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix B₂ (u₂ * h₂) (u₂ * h₂)) (matrix A₂ (u₂ * h₂) (v₂ * h₂)) x y)) ≐
        qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₃ := Syn.shift A₂; let B₃ := Syn.shift B₂
    let u₃ := Syn.shift u₂; let v₃ := Syn.shift v₂; let h₃ := Syn.shift h₂
    let r₀₃ := Syn.shift r₀₂; let s₀₃ := Syn.shift s₀₂; let r₃ := Syn.shift r₂
    let r'₃ := Syn.shift r'; let i₃ := Syn.shift i; let x₃ := Syn.shift x; let y₃ := Syn.shift y
    let k₀₃ := Syn.shift k₀; let k : PTm (n + 3) := var 0
    let Δ' := neg (k ≐ k₀₃) :: lt k (u₃ * h₃) :: Δ.map Fm.shift
    have hr₀₃ : Δ' ⊢[PRAAx] lt r₀₃ u₃ := (Order.shift_lt hr₀₂).wk.wk
    have hs₀₃ : Δ' ⊢[PRAAx] lt s₀₃ u₃ := (Order.shift_lt hs₀₂).wk.wk
    have hr₃ : Δ' ⊢[PRAAx] lt r₃ u₃ := (Order.shift_lt hr₂).wk.wk
    have hr'₃ : Δ' ⊢[PRAAx] lt r'₃ u₃ := (Order.shift_lt hr').wk.wk
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk.wk
    have hx₃ : Δ' ⊢[PRAAx] lt x₃ (u₃ * h₃) := by
      simpa only [x₃, u₃, h₃, Syn.shift, PTm.subst_mul] using (Order.shift_lt hx).wk.wk
    have hklt : Δ' ⊢[PRAAx] lt k (u₃ * h₃) := Prf.hyp1
    have hmh₃ := lt_factor_right hx₃
    have hdk := div_mod_at (x := k) hmh₃
    let q := quo k h₃
    let l := rem k h₃
    have hq : Δ' ⊢[PRAAx] lt q u₃ := kron_quo_lt hklt
    have hl : Δ' ⊢[PRAAx] lt l h₃ := hdk.andE₂
    have hpk : Δ' ⊢[PRAAx] k ≐ h₃ * q + l := hdk.andE₁
    have hB₃_eq : B₃ = matKron (swapMat u₃ r₀₃ s₀₃) (identityMat h₃) u₃ u₃ h₃ h₃ := by
      simp only [B₃, B₂, blockSwapMat, u₃, h₃, r₀₃, s₀₃, Syn.shift, subst_matKron, subst_swapMat,
        subst_identityMat]
    have hx₃_eq : x₃ = r₃ * h₃ + i₃ := by
      simp only [x₃, x, r₃, h₃, i₃, Syn.shift, PTm.subst_add, PTm.subst_mul]
    have hcSW : Δ' ⊢[PRAAx] cell B₃ x₃ k ≐
        multiply (cell (swapMat u₃ r₀₃ s₀₃) r₃ q) (cell (identityMat h₃) i₃ l) := by
      rw [hB₃_eq, hx₃_eq]
      exact (cell_congr (.eqRefl _) (congrAdd (mul_comm r₃ h₃) (.eqRefl i₃)) hpk).eqTrans
        (matKron_read (swapMat u₃ r₀₃ s₀₃) (identityMat h₃) u₃ u₃ h₃ h₃ r₃ i₃ q l hr₃ hi₃ hq hl)
    have hcellZero : Δ' ⊢[PRAAx] cell B₃ x₃ k ≐ scalarZero := by
      refine .orE (eq_or_ne q r'₃) ?_ ?_
      · have hne_il : ((q ≐ r'₃) :: Δ') ⊢[PRAAx] neg (i₃ ≐ l) := by
          refine .impI ?_
          have hk0eq : ((i₃ ≐ l) :: (q ≐ r'₃) :: Δ') ⊢[PRAAx] k ≐ k₀₃ :=
            hpk.wk.wk.eqTrans ((congrAdd ((mul_comm h₃ q).eqTrans (congrMul Prf.hyp1 (.eqRefl h₃)))
              Prf.hyp0.eqSymm).eqTrans
              (by simp only [k₀₃, k₀, r'₃, r', h₃, h₂, i₃, i, Syn.shift, PTm.subst_add, PTm.subst_mul]; exact .eqRefl _))
          exact Prf.hyp2.impE hk0eq
        have hid0 := identityMat_off h₃ i₃ l hi₃.wk hl.wk hne_il
        exact hcSW.wk.eqTrans ((multiply_congr (.eqRefl _) hid0).eqTrans (multiply_zero_right _))
      · have hne_r' : (neg (q ≐ r'₃) :: Δ') ⊢[PRAAx] neg (swapIdx r₀₃ s₀₃ r₃ ≐ q) := by
          refine .impI (Prf.hyp1.impE ?_)
          simpa only [r'₃, r', r₀₃, s₀₃, r₃, Syn.shift, subst_swapIdx] using Prf.hyp0.eqSymm
        have hsw0 := swapMat_miss u₃ r₀₃ s₀₃ r₃ q hr₃.wk hq.wk hne_r'
        exact hcSW.wk.eqTrans ((multiply_congr hsw0 (.eqRefl _)).eqTrans (multiply_zero_left _))
    have hB : Δ' ⊢[PRAAx] cell (matrix B₃ (u₃ * h₃) (u₃ * h₃)) x₃ k ≐ qzero :=
      (matrix_lookup (Γ := Δ') B₃ (u₃ * h₃) (u₃ * h₃) x₃ k hx₃ hklt).eqTrans
        ((embed_congr hcellZero).eqTrans embed_zero)
    have hb := scalar_body_at (Γ := Δ') (matrix B₃ (u₃ * h₃) (u₃ * h₃))
      (matrix A₃ (u₃ * h₃) (v₃ * h₃)) x₃ y₃ k
    simpa only [Δ', A₃, B₃, u₃, v₃, h₃, x₃, y₃, k₀₃, k, Syn.shift, subst_scalarData, subst_matrix,
      PTm.subst_mul] using hb.eqTrans ((qmul_congr hB (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum := qsum_single_term scalarBody (u₂ * h₂) k₀
    (scalarData (matrix B₂ (u₂ * h₂) (u₂ * h₂)) (matrix A₂ (u₂ * h₂) (v₂ * h₂)) x y)
    (embed (cell A₂ k₀ y)) hk₀ (embed_canonical _) hhit hzero
  have req := (embed_eq_iff (Γ := Δ) _ _).iffMp
    ((matMul_cell_embedding B₂ A₂ (u₂ * h₂) (u₂ * h₂) (v₂ * h₂) x y hx hy).eqTrans hsum)
  have hL := blk_at (Γ := Δ) (matMul B₂ A₂ (u₂ * h₂) (u₂ * h₂) (v₂ * h₂)) r₂ c₂ h₂ i j hi hj
  have hR := blk_at (Γ := Δ) A₂ r' c₂ h₂ i j hi hj
  simpa only [Δ, B₂, A₂, u₂, v₂, h₂, r₀₂, s₀₂, r₂, c₂, r', i, j, x, y, k₀, Syn.shift,
    subst_blk, subst_matMul, subst_blockSwapMat, subst_swapIdx, PTm.subst_mul] using
    rationalEq_trans (rationalEq_of_eq hL) (rationalEq_trans req (rationalEq_of_eq hR.eqSymm))

/-- Multiplication of a `(u * h) × h` matrix `C` and an `h × (v * h)` matrix `B` blockwise:
`(r, c)`-th `h × h` block of `C · B` equals `(blk C r 0 h) · (blk B 0 c h)`. -/
theorem blk_matMul_single (C B u v h r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (matMul C B (u * h) h (v * h)) r c h)
      (matMul (blk C r zero h) (blk B zero c h) h h h) h h := by
  have hrow := matMul_subMat_rows C B (r * h) h (u * h) h (v * h) (ipra_mul_le_of_lt hr)
  have hcol := matMul_subMat_cols (subMat C (r * h) zero h h) B h h (c * h) h (v * h)
    (ipra_mul_le_of_lt hc)
  have hC : Γ ⊢[PRAAx] matEq (subMat C (r * h) zero h h) (blk C r zero h) h h :=
    matEq_of_eq h h (subMat_congr (.eqRefl C) (.eqRefl (r * h)) (zero_mul h).eqSymm (.eqRefl h) (.eqRefl h))
  have hB : Γ ⊢[PRAAx] matEq (subMat B zero (c * h) h h) (blk B zero c h) h h :=
    matEq_of_eq h h (subMat_congr (.eqRefl B) (zero_mul h).eqSymm (.eqRefl (c * h)) (.eqRefl h) (.eqRefl h))
  have h1 := matMul_congr_matEq hC hB
  have h2 := matEq_trans (matEq_symm h1) hcol
  have hzh : Γ ⊢[PRAAx] le (zero + h) h := le_congr (ipra_zero_add h).eqSymm (.eqRefl h) (le_refl h)
  have h3 := matEq_trans h2 (matEq_subMat hzh (ipra_mul_le_of_lt hc) hrow)
  have h4 := matEq_trans
    (matEq_subMat_subMat (A := matMul C B (u * h) h (v * h))
      (r0 := r * h) (c0 := zero) (M0 := h) (N0 := v * h)
      (r1 := zero) (c1 := c * h) (M := h) (N := h) hzh (ipra_mul_le_of_lt hc))
    (matEq_of_eq h h (subMat_congr (.eqRefl _) (ipra_add_zero (r * h)) (ipra_zero_add (c * h))
      (.eqRefl h) (.eqRefl h)))
  exact matEq_symm (matEq_trans h3 h4)

/-- `(r, c)`-th `h × h` block of `blockSchur A h (v * h)` (`r, c < v`). -/
theorem blk_blockSchur (A v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r v) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (blockSchur A h (v * h)) r c h)
      (matSub (blk A (succ r) (succ c) h)
        (matMul (matMul (blk A (succ r) zero h) (ratInv (blk A zero zero h) h) h h h)
          (blk A zero (succ c) h) h h h) h h) h h := by
  let A₂₂ := subMat A h h (v * h) (v * h)
  let A₂₁ := subMat A h zero (v * h) h
  let A₁₂ := subMat A zero h h (v * h)
  let A₁₁ := subMat A zero zero h h
  let K := matMul A₂₁ (ratInv A₁₁ h) (v * h) h h
  have hsub := blk_matSub A₂₂ (matMul K A₁₂ (v * h) h (v * h)) v v h r c hr hc
  have hzh : Γ ⊢[PRAAx] le (zero + h) h := le_congr (ipra_zero_add h).eqSymm (.eqRefl h) (le_refl h)
  have hz0h : Γ ⊢[PRAAx] le (zero * h + h) h :=
    le_congr ((congrAdd (zero_mul h) (.eqRefl h)).eqTrans (ipra_zero_add h)).eqSymm (.eqRefl h) (le_refl h)
  have e22 : Γ ⊢[PRAAx] matEq (blk A₂₂ r c h) (blk A (succ r) (succ c) h) h h :=
    matEq_trans
      (matEq_subMat_subMat (A := A) (r0 := h) (c0 := h) (M0 := v * h) (N0 := v * h)
        (r1 := r * h) (c1 := c * h) (M := h) (N := h) (ipra_mul_le_of_lt hr) (ipra_mul_le_of_lt hc))
      (matEq_of_eq h h (subMat_congr (.eqRefl A) (ipra_succ_mul_add_comm r h).eqSymm
        (ipra_succ_mul_add_comm c h).eqSymm (.eqRefl h) (.eqRefl h)))
  have hm := blk_matMul_single K A₁₂ v v h r c hr hc
  have hK : Γ ⊢[PRAAx] matEq (blk K r zero h)
      (matMul (blk A (succ r) zero h) (ratInv (blk A zero zero h) h) h h h) h h := by
    have hKrow := matMul_subMat_rows A₂₁ (ratInv A₁₁ h) (r * h) h (v * h) h h (ipra_mul_le_of_lt hr)
    have hK1 : Γ ⊢[PRAAx] matEq (blk K r zero h) (subMat K (r * h) zero h h) h h :=
      matEq_of_eq h h (subMat_congr (.eqRefl K) (.eqRefl (r * h)) (zero_mul h) (.eqRefl h) (.eqRefl h))
    have hA21_blk : Γ ⊢[PRAAx] matEq (subMat A₂₁ (r * h) zero h h) (blk A (succ r) zero h) h h :=
      matEq_trans
        (matEq_subMat_subMat (A := A) (r0 := h) (c0 := zero) (M0 := v * h) (N0 := h)
          (r1 := r * h) (c1 := zero) (M := h) (N := h) (ipra_mul_le_of_lt hr) hzh)
        (matEq_of_eq h h (subMat_congr (.eqRefl A) (ipra_succ_mul_add_comm r h).eqSymm
          ((ipra_zero_add zero).eqTrans (zero_mul h).eqSymm) (.eqRefl h) (.eqRefl h)))
    have hInv : Γ ⊢[PRAAx] ratInv A₁₁ h ≐ ratInv (blk A zero zero h) h := by
      have hA11_eq : Γ ⊢[PRAAx] A₁₁ ≐ blk A zero zero h :=
        subMat_congr (.eqRefl A) (zero_mul h).eqSymm (zero_mul h).eqSymm (.eqRefl h) (.eqRefl h)
      ipra_congr (ratInv (var 0) (var 1) : PTm 2) with [hA11_eq, .eqRefl h] using [subst_ratInv]
    exact matEq_trans hK1 (matEq_trans (matEq_symm hKrow)
      (matMul_congr_matEq hA21_blk (matEq_of_eq h h hInv)))
  have h12 : Γ ⊢[PRAAx] matEq (blk A₁₂ zero c h) (blk A zero (succ c) h) h h :=
    matEq_trans
      (matEq_subMat_subMat (A := A) (r0 := zero) (c0 := h) (M0 := h) (N0 := v * h)
        (r1 := zero * h) (c1 := c * h) (M := h) (N := h) hz0h (ipra_mul_le_of_lt hc))
      (matEq_of_eq h h (subMat_congr (.eqRefl A) (ipra_zero_add (zero * h))
        (ipra_succ_mul_add_comm c h).eqSymm (.eqRefl h) (.eqRefl h)))
  exact matEq_trans hsub (matSub_congr_matEq e22 (matEq_trans hm (matMul_congr_matEq hK h12)))

/-- Schur determinant factorization for a `(succ v) * h` block matrix. -/
theorem determinant_blockSchur_succ (A v h : PTm n)
    (hP : Γ ⊢[PRAAx] nonzero (determinant (blk A zero zero h) h)) :
    Γ ⊢[PRAAx] rationalEq (determinant A (succ v * h))
      (multiply (determinant (blk A zero zero h) h) (determinant (blockSchur A h (v * h)) (v * h))) := by
  have h11_eq : Γ ⊢[PRAAx] subMat A zero zero h h ≐ blk A zero zero h :=
    subMat_congr (.eqRefl A) (zero_mul h).eqSymm (zero_mul h).eqSymm (.eqRefl h) (.eqRefl h)
  have hdet11 : Γ ⊢[PRAAx] determinant (subMat A zero zero h h) h ≐ determinant (blk A zero zero h) h :=
    determinant_congr h11_eq (.eqRefl h)
  have hP' : Γ ⊢[PRAAx] nonzero (determinant (subMat A zero zero h h) h) :=
    nonzero_of_rationalEq hP (rationalEq_of_eq hdet11)
  have hs := determinant_blockSchur A h (v * h) hP'
  have hdetA : Γ ⊢[PRAAx] determinant A (succ v * h) ≐ determinant A (h + v * h) :=
    determinant_congr (.eqRefl A) (ipra_succ_mul_add_comm v h)
  exact rationalEq_trans (rationalEq_of_eq hdetA)
    (rationalEq_trans hs (rationalEq_multiply_congr (rationalEq_of_eq hdet11) (rationalEq_refl _)))

/-- If every block `(r, 0)` in the first block column of a `(succ v) * h` matrix vanishes, then `det A = 0`. -/
theorem determinant_zero_first_block_col_succ (A v h : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hcol : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ v)) ⟶
      matEq (blk (Syn.shift A) (var 0) zero (Syn.shift h))
        (zeroMat (Syn.shift h) (Syn.shift h)) (Syn.shift h) (Syn.shift h))) :
    Γ ⊢[PRAAx] rationalEq (determinant A (succ v * h)) scalarZero := by
  have h0lt : Γ ⊢[PRAAx] lt zero (succ v) := Order.zero_lt_of_eq_succ (.eqRefl (succ v))
  have hb0 : Γ ⊢[PRAAx] matEq (blk A zero zero h) (zeroMat h h) h h := by
    have h0imp := hcol.allE zero
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_blk, subst_zeroMat,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_succ, PTm.subst_zero] at h0imp
    exact h0imp.impE h0lt
  have hA11 : Γ ⊢[PRAAx] matEq (subMat A zero zero h h) (zeroMat h h) h h :=
    matEq_trans (matEq_of_eq h h (subMat_congr (.eqRefl A) (zero_mul h).eqSymm (zero_mul h).eqSymm
      (.eqRefl h) (.eqRefl h))) hb0
  have h1mul : Γ ⊢[PRAAx] one * h ≐ h := LeanProofs.IPRA.one_mul h
  have hA21' : Γ ⊢[PRAAx] matEq (subMat A h zero (v * h) h) (zeroMat (v * h) h) (v * h) (one * h) := by
    refine matEq_of_blk (subMat A h zero (v * h) h) (zeroMat (v * h) h) v one h (.allI (.impI (.allI (.impI ?_))))
    let A₂ := Syn.shift (Syn.shift A)
    let v₂ := Syn.shift (Syn.shift v)
    let h₂ := Syn.shift (Syn.shift h)
    let Δ := lt (var 0) one :: lt (var 1) v₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hr : Δ ⊢[PRAAx] lt (var 1) v₂ := Prf.hyp1
    have hc : Δ ⊢[PRAAx] lt (var 0) one := Prf.hyp0
    have hc0 : Δ ⊢[PRAAx] var 0 ≐ zero :=
      le_antisymm (Order.le_of_lt_succ hc) (zero_le (var 0))
    have hsr : Δ ⊢[PRAAx] lt (succ (var 1)) (succ v₂) := Order.succ_le_succ hr
    have hcol2 : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ v₂)) ⟶
        matEq (blk (Syn.shift A₂) (var 0) zero (Syn.shift h₂))
          (zeroMat (Syn.shift h₂) (Syn.shift h₂)) (Syn.shift h₂) (Syn.shift h₂)) := by
      have hsh := hcol.shift.shift
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_blk,
        subst_zeroMat, PTm.subst_zero, Syn.subst_var, up_var_zero, subst_up_shift] at hsh
      simpa only [Δ, A₂, v₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
        PTm.subst_succ, Syn.shift] using hsh.wk.wk
    have hblkA : Δ ⊢[PRAAx] matEq (blk A₂ (succ (var 1)) zero h₂) (zeroMat h₂ h₂) h₂ h₂ := by
      have hi := hcol2.allE (succ (var 1))
      simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_blk, subst_zeroMat,
        PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hi
      exact hi.impE hsr
    have hzc : Δ ⊢[PRAAx] le (zero * h₂ + h₂) h₂ :=
      le_congr ((congrAdd (zero_mul h₂) (.eqRefl h₂)).eqTrans (ipra_zero_add h₂)).eqSymm
        (.eqRefl h₂) (le_refl h₂)
    have hL : Δ ⊢[PRAAx] matEq (blk (subMat A₂ h₂ zero (v₂ * h₂) h₂) (var 1) (var 0) h₂)
        (blk A₂ (succ (var 1)) zero h₂) h₂ h₂ :=
      matEq_trans (matEq_of_eq h₂ h₂ (blk_congr (.eqRefl _) (.eqRefl _) hc0 (.eqRefl _)))
        (matEq_trans
          (matEq_subMat_subMat (A := A₂) (r0 := h₂) (c0 := zero) (M0 := v₂ * h₂) (N0 := h₂)
            (r1 := var 1 * h₂) (c1 := zero * h₂) (M := h₂) (N := h₂) (ipra_mul_le_of_lt hr) hzc)
          (matEq_of_eq h₂ h₂ (subMat_congr (.eqRefl A₂) (ipra_succ_mul_add_comm (var 1) h₂).eqSymm
            (ipra_zero_add (zero * h₂)) (.eqRefl h₂) (.eqRefl h₂))))
    have hR : Δ ⊢[PRAAx] matEq (blk (zeroMat (v₂ * h₂) h₂) (var 1) (var 0) h₂) (zeroMat h₂ h₂) h₂ h₂ :=
      matEq_trans
        (matEq_of_eq h₂ h₂ (blk_congr (zeroMat_congr (.eqRefl (v₂ * h₂)) (LeanProofs.IPRA.one_mul h₂).eqSymm)
          (.eqRefl _) (.eqRefl _) (.eqRefl _)))
        (blk_zeroMat v₂ one h₂ (var 1) (var 0) hr hc)
    have main : Δ ⊢[PRAAx] matEq (blk (subMat A₂ h₂ zero (v₂ * h₂) h₂) (var 1) (var 0) h₂)
        (blk (zeroMat (v₂ * h₂) h₂) (var 1) (var 0) h₂) h₂ h₂ :=
      matEq_trans hL (matEq_trans hblkA (matEq_symm hR))
    simpa only [Δ, A₂, v₂, h₂, one, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
      subst_lt, subst_matEq, subst_blk, subst_subMat, subst_zeroMat, PTm.subst_mul, PTm.subst_succ,
      PTm.subst_zero, Syn.subst_var, fin_succ_zero_eq_one, Syn.shift] using main
  have hA21 : Γ ⊢[PRAAx] matEq (subMat A h zero (v * h) h) (zeroMat (v * h) h) (v * h) h :=
    matEq_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) h1mul hA21'
  exact rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl A) (ipra_succ_mul_add_comm v h)))
    (determinant_zero_first_block_col A h (v * h) hh hA11 hA21)

/-- Data bundle for one term in the block matrix-multiplication sum `blkMulBody`. -/
def blkMulData (A B r c h i j : PTm n) : PTm n :=
  pairT (pairT A B) (pairT (pairT r c) (pairT h (pairT i j)))

ipra_subst blkMulData [subst_pairT]

/-- Body `(k, x) ↦ embed(cell((blk A r k h · blk B k c h), i, j))` for `GaussianRationalFiniteSum.sum`. -/
def blkMulBody : PTm 2 :=
  embed (cell
    (matMul
      (blk (fstT (fstT (var 1))) (fstT (fstT (sndT (var 1)))) (var 0) (fstT (sndT (sndT (var 1)))))
      (blk (sndT (fstT (var 1))) (var 0) (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))))
      (fstT (sndT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))))
    (fstT (sndT (sndT (sndT (var 1)))))
    (sndT (sndT (sndT (sndT (var 1))))))

theorem blkMulBody_at (A B r c h i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 blkMulBody k (blkMulData A B r c h i j) ≐
      embed (cell (matMul (blk A r k h) (blk B k c h) h h h) i j) := by
  have hp1 := fst_pair (Γ := Γ) (pairT A B) (pairT (pairT r c) (pairT h (pairT i j)))
  have hp2 := snd_pair (Γ := Γ) (pairT A B) (pairT (pairT r c) (pairT h (pairT i j)))
  have hA := (congrFst hp1).eqTrans (fst_pair A B)
  have hB := (congrSnd hp1).eqTrans (snd_pair A B)
  have hrc := (congrFst hp2).eqTrans (fst_pair (pairT r c) (pairT h (pairT i j)))
  have hr := (congrFst hrc).eqTrans (fst_pair r c)
  have hc := (congrSnd hrc).eqTrans (snd_pair r c)
  have hhij := (congrSnd hp2).eqTrans (snd_pair (pairT r c) (pairT h (pairT i j)))
  have hh := (congrFst hhij).eqTrans (fst_pair h (pairT i j))
  have hij := (congrSnd hhij).eqTrans (snd_pair h (pairT i j))
  have hi := (congrFst hij).eqTrans (fst_pair i j)
  have hj := (congrSnd hij).eqTrans (snd_pair i j)
  simp only [blkMulBody, inst2, subst_embed, subst_cell, subst_matMul, subst_blk,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact embed_congr (cell_congr
    (matMul_congr (blk_congr hA hr (.eqRefl k) hh) (blk_congr hB (.eqRefl k) hc hh) hh hh hh)
    hi hj)

/-- Block matrix multiplication at the `(i, j)` cell as a `w`-term sum of `h × h` block products. -/
theorem blk_matMul_cell (A B u w v h r c i j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] embed (cell (blk (matMul A B (u * h) (w * h) (v * h)) r c h) i j) ≐
      sum blkMulBody w (blkMulData A B r c h i j) := by
  let x := r * h + i
  let y := c * h + j
  have hx : Γ ⊢[PRAAx] lt x (u * h) := ipra_lt_mul_add hr hi
  have hy : Γ ⊢[PRAAx] lt y (v * h) := ipra_lt_mul_add hc hj
  let dataM := scalarData (matrix A (u * h) (w * h)) (matrix B (w * h) (v * h)) x y
  have h1 := embed_congr (blk_at (matMul A B (u * h) (w * h) (v * h)) r c h i j hi hj)
  have h2 := matMul_cell_embedding A B (u * h) (w * h) (v * h) x y hx hy
  have h3 := (sum_index_congr (Γ := Γ) scalarBody (mul_comm (Γ := Γ) w h) (.eqRefl dataM)).eqTrans
    (sum_blocks (Γ := Γ) scalarBody h w dataM)
  have h4 : Γ ⊢[PRAAx] sum (blockBody scalarBody) w (pairT h dataM) ≐
      sum blkMulBody w (blkMulData A B r c h i j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (blockBody scalarBody) blkMulBody w
      (pairT h dataM) (blkMulData A B r c h i j) (.allI (.impI ?_))
    let k : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let B₁ := Syn.shift B
    let u₁ := Syn.shift u; let w₁ := Syn.shift w; let v₁ := Syn.shift v; let h₁ := Syn.shift h
    let r₁ := Syn.shift r; let c₁ := Syn.shift c; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let x₁ := Syn.shift x; let y₁ := Syn.shift y; let dataM₁ := Syn.shift dataM
    let Δ := lt k w₁ :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] lt k w₁ := Prf.hyp0
    have hr₁ : Δ ⊢[PRAAx] lt r₁ u₁ := (Order.shift_lt hr).wk
    have hc₁ : Δ ⊢[PRAAx] lt c₁ v₁ := (Order.shift_lt hc).wk
    have hi₁ : Δ ⊢[PRAAx] lt i₁ h₁ := (Order.shift_lt hi).wk
    have hj₁ : Δ ⊢[PRAAx] lt j₁ h₁ := (Order.shift_lt hj).wk
    have hShiftP1 : Syn.shift (pairT h dataM) = pairT h₁ dataM₁ := by
      simp only [h₁, dataM₁, Syn.shift, subst_pairT]
    have hShiftP2 : Syn.shift (blkMulData A B r c h i j) = blkMulData A₁ B₁ r₁ c₁ h₁ i₁ j₁ := by
      simp only [blkMulData, A₁, B₁, r₁, c₁, h₁, i₁, j₁, Syn.shift, subst_pairT]
    rw [hShiftP1, hShiftP2]
    let dataB := scalarData (matrix (blk A₁ r₁ k h₁) h₁ h₁) (matrix (blk B₁ k c₁ h₁) h₁ h₁) i₁ j₁
    have hsBlock := block_body_at (Γ := Δ) scalarBody h₁ k dataM₁
    have hsInner : Δ ⊢[PRAAx] sum (offB scalarBody) h₁ (pairT (h₁ * k) dataM₁) ≐
        sum scalarBody h₁ dataB := by
      refine GaussianRationalFiniteSum.sum_congr_bounded (offB scalarBody) scalarBody h₁
        (pairT (h₁ * k) dataM₁) dataB (.allI (.impI ?_))
      let l : PTm (n + 2) := var 0
      let k₂ := Syn.shift k; let A₂ := Syn.shift A₁; let B₂ := Syn.shift B₁
      let u₂ := Syn.shift u₁; let w₂ := Syn.shift w₁; let v₂ := Syn.shift v₁; let h₂ := Syn.shift h₁
      let r₂ := Syn.shift r₁; let c₂ := Syn.shift c₁; let i₂ := Syn.shift i₁; let j₂ := Syn.shift j₁
      let x₂ := Syn.shift x₁; let y₂ := Syn.shift y₁
      let dataM₂ := Syn.shift dataM₁; let dataB₂ := Syn.shift dataB
      let Δ' := lt l h₂ :: Δ.map Fm.shift
      have hl : Δ' ⊢[PRAAx] lt l h₂ := Prf.hyp0
      have hk₂ : Δ' ⊢[PRAAx] lt k₂ w₂ := (Order.shift_lt hk).wk
      have hr₂ : Δ' ⊢[PRAAx] lt r₂ u₂ := (Order.shift_lt hr₁).wk
      have hc₂ : Δ' ⊢[PRAAx] lt c₂ v₂ := (Order.shift_lt hc₁).wk
      have hi₂ : Δ' ⊢[PRAAx] lt i₂ h₂ := (Order.shift_lt hi₁).wk
      have hj₂ : Δ' ⊢[PRAAx] lt j₂ h₂ := (Order.shift_lt hj₁).wk
      have hx₂ : Δ' ⊢[PRAAx] lt x₂ (u₂ * h₂) := by
        simpa only [x₂, x₁, x, r₂, r₁, h₂, h₁, i₂, i₁, u₂, u₁,
          Syn.shift, PTm.subst_add, PTm.subst_mul] using ipra_lt_mul_add hr₂ hi₂
      have hy₂ : Δ' ⊢[PRAAx] lt y₂ (v₂ * h₂) := by
        simpa only [y₂, y₁, y, c₂, c₁, h₂, h₁, j₂, j₁, v₂, v₁,
          Syn.shift, PTm.subst_add, PTm.subst_mul] using ipra_lt_mul_add hc₂ hj₂
      have hkl : Δ' ⊢[PRAAx] lt (k₂ * h₂ + l) (w₂ * h₂) := ipra_lt_mul_add hk₂ hl
      have hhkl : Δ' ⊢[PRAAx] lt (h₂ * k₂ + l) (w₂ * h₂) :=
        lt_congr (congrAdd (mul_comm k₂ h₂) (.eqRefl l)) (.eqRefl _) hkl
      have hShiftM : Syn.shift (pairT (h₁ * k) dataM₁) = pairT (h₂ * k₂) dataM₂ := by
        simp only [h₂, k₂, dataM₂, Syn.shift, subst_pairT, PTm.subst_mul]
      rw [hShiftM]
      have hdm₂ : dataM₂ = scalarData (matrix A₂ (u₂ * h₂) (w₂ * h₂)) (matrix B₂ (w₂ * h₂) (v₂ * h₂)) x₂ y₂ := by
        simp only [dataM₂, dataM₁, dataM, A₂, A₁, B₂, B₁, u₂, u₁, w₂, w₁, v₂, v₁, h₂, h₁,
          x₂, x₁, y₂, y₁, Syn.shift, subst_scalarData, subst_matrix, PTm.subst_mul]
      have hdb₂ : dataB₂ = scalarData (matrix (blk A₂ r₂ k₂ h₂) h₂ h₂) (matrix (blk B₂ k₂ c₂ h₂) h₂ h₂) i₂ j₂ := by
        simp only [dataB₂, dataB, A₂, B₂, r₂, k₂, c₂, h₂, i₂, j₂, Syn.shift, subst_scalarData,
          subst_matrix, subst_blk]
      change Δ' ⊢[PRAAx] inst2 (offB scalarBody) l (pairT (h₂ * k₂) dataM₂) ≐ inst2 scalarBody l dataB₂
      rw [hdm₂, hdb₂]
      have sL1 := (LeanProofs.IPRA.inst2_offB_pair (Γ := Δ') scalarBody l (h₂ * k₂)
        (scalarData (matrix A₂ (u₂ * h₂) (w₂ * h₂)) (matrix B₂ (w₂ * h₂) (v₂ * h₂)) x₂ y₂)).eqTrans
        (scalar_body_at (Γ := Δ') (matrix A₂ (u₂ * h₂) (w₂ * h₂)) (matrix B₂ (w₂ * h₂) (v₂ * h₂)) x₂ y₂ (h₂ * k₂ + l))
      have sR1 := scalar_body_at (Γ := Δ') (matrix (blk A₂ r₂ k₂ h₂) h₂ h₂)
        (matrix (blk B₂ k₂ c₂ h₂) h₂ h₂) i₂ j₂ l
      have hA_eq : Δ' ⊢[PRAAx]
          cell (matrix A₂ (u₂ * h₂) (w₂ * h₂)) x₂ (h₂ * k₂ + l) ≐
          cell (matrix (blk A₂ r₂ k₂ h₂) h₂ h₂) i₂ l := by
        have m1 := matrix_lookup (Γ := Δ') A₂ (u₂ * h₂) (w₂ * h₂) x₂ (h₂ * k₂ + l) hx₂ hhkl
        have m2 := matrix_lookup (Γ := Δ') (blk A₂ r₂ k₂ h₂) h₂ h₂ i₂ l hi₂ hl
        have hx₂_eq : Δ' ⊢[PRAAx] r₂ * h₂ + i₂ ≐ x₂ := by
          simp only [x₂, x₁, x, r₂, r₁, h₂, h₁, i₂, i₁, Syn.shift, PTm.subst_add, PTm.subst_mul]
          exact .eqRefl _
        have hcA := (blk_at (Γ := Δ') A₂ r₂ k₂ h₂ i₂ l hi₂ hl).eqTrans
          (cell_congr (.eqRefl A₂) hx₂_eq (congrAdd (mul_comm k₂ h₂) (.eqRefl l)))
        exact m1.eqTrans ((embed_congr hcA.eqSymm).eqTrans m2.eqSymm)
      have hB_eq : Δ' ⊢[PRAAx]
          cell (matrix B₂ (w₂ * h₂) (v₂ * h₂)) (h₂ * k₂ + l) y₂ ≐
          cell (matrix (blk B₂ k₂ c₂ h₂) h₂ h₂) l j₂ := by
        have m1 := matrix_lookup (Γ := Δ') B₂ (w₂ * h₂) (v₂ * h₂) (h₂ * k₂ + l) y₂ hhkl hy₂
        have m2 := matrix_lookup (Γ := Δ') (blk B₂ k₂ c₂ h₂) h₂ h₂ l j₂ hl hj₂
        have hy₂_eq : Δ' ⊢[PRAAx] c₂ * h₂ + j₂ ≐ y₂ := by
          simp only [y₂, y₁, y, c₂, c₁, h₂, h₁, j₂, j₁, Syn.shift, PTm.subst_add, PTm.subst_mul]
          exact .eqRefl _
        have hcB := (blk_at (Γ := Δ') B₂ k₂ c₂ h₂ l j₂ hl hj₂).eqTrans
          (cell_congr (.eqRefl B₂) (congrAdd (mul_comm k₂ h₂) (.eqRefl l)) hy₂_eq)
        exact m1.eqTrans ((embed_congr hcB.eqSymm).eqTrans m2.eqSymm)
      exact sL1.eqTrans ((qmul_congr hA_eq hB_eq).eqTrans sR1.eqSymm)
    have hMat := matMul_cell_embedding (Γ := Δ) (blk A₁ r₁ k h₁) (blk B₁ k c₁ h₁) h₁ h₁ h₁ i₁ j₁ hi₁ hj₁
    exact hsBlock.eqTrans (hsInner.eqTrans (hMat.eqSymm.eqTrans (blkMulBody_at (Γ := Δ) A₁ B₁ r₁ c₁ h₁ i₁ j₁ k).eqSymm))
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

end LeanProofs.IPRA.Analysis.RationalBlockSchur
