import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-!
# Rational Associative/Commutative `∗`-Algebras, Basis Trace Gram Matrices, and Block Trace Metrics

General rational linear algebra module (outside `GRH/`) implementing:

1. **Section 0 — Rational Matrix-Sum Bridge, Column Vectors, and Trace Conjugation**:
   `matMulSumBody`, `matMul_cell_eq_ratSum`, column slices `colOfMat`, standard basis column
   vectors `stdCol`, and `matTrace_conj_invol`.
2. **Section 1 — Finite-Dimensional Rational Associative/Commutative Algebras in Regular
   Representation**:
   defines `regRep E h x`, `algCoords X u h`, `algMul E h x y`, `algNorm E h x`, `algTrace E h x`,
   `inRegAlg E u h X`, `isRatAlg E u h`, and `isCommRatAlg E u h`.
   Proves `regRep_stdCol`, linearity (`regRep_zero`, `regRep_add`, `regRep_scale`, `regRep_neg`,
   `regRep_sub`), four Fubini interchange laws (`matMul_regRep_left_at`,
   `matMul_regRep_right_at`, `regRep_matMul_col_at`, `matTrace_mul_regRep`), `algCoords_regRep`,
   `regRep_col_regRep`, `regRep_algMul`, `regRep_comm`, closure of `inRegAlg` under matrix
   operations and rational matrix inversion (`inRegAlg_ratInv`), and norm/trace identities.
3. **Section 2 — Commutative `∗`-Algebras and the Basis Trace Gram Matrix `T`**:
   defines `algStar C h x`, `isStarAlg E u C h`, and `basisTraceGram E C h` with `(i, j)`-entry
   `tr(L(C_i) E_j)`. Proves `algStar_invol`, `regRep_algStar`, `algTrace_star`, `algNorm_star`,
   `basisTraceGram_symmetric`, `basisTraceGram_mul_regRep_at`, and `basisTraceGram_adjoint_regRep`.
4. **Section 3 — Block Trace Metrics `H₀(G) = (I_v ⊗ T) G`, `∗`-Adjoints, Pullbacks, Weighted
   Metrics, and Determinant / Valuation Identities**:
   defines `blockMetric T v h`, `traceForm T G v h`, `starAdjoint T B u v h`, and
   `weightedTraceMetric w T v h`. Proves block compatibility (`blk_blockMetric_diag/off`,
   `blk_mul_blockMetric_left/right`, `blk_traceForm`, `blk_starAdjoint`, `blk_starAdjoint_regRep`),
   `traceForm_entry_eq_trace`, `traceForm_symmetric_of_hermitian`, `traceForm_pullback` /
   `traceForm_pullback_starAdjoint`, `weightedTraceMetric_gram_factor`, and determinant /
   `p`-adic valuation laws (`determinant_blockMetric`, `determinant_traceForm`,
   `val_determinant_traceForm`, `determinant_traceForm_gram`, `determinant_weightedTraceMetric`,
   `ratInv_weightedTraceMetric`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open GaussianRationalMatrixFiniteSums
  (scalarDot subst_scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalHorner (qzero qadd qmul subst_qzero canonical)
open GaussianRationalSyntheticDivision (qmul_congr qzero_canonical qmul_zero_left qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum subst_sum sum_congr_bounded)
open RationalGaussianEmbedding
  (scalarZero scalarOne embed subst_embed subst_scalarZero subst_scalarOne
    embed_congr embed_equal embed_eq_iff embed_zero embed_one embed_multiply embed_canonical)
open RationalGaussianRealPart (embedBody embed_sum)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry)
open RationalFiniteFubini (row column rowSumBody columnSumBody row_sum_at column_sum_at fubini)
open RationalFiniteSum (term sum_ext subst_term termwiseEq)
open RationalSumLinearity (scaledBody scaledSum scaled_term sum_homogeneous)
open RationalSumSingle (supportedAt sum_value)
open RationalArithmetic
  (add multiply negative recode subst_add subst_multiply subst_negative subst_recode
    recode_guard recode_equal)
open RationalAlgebra
  (add_congr multiply_congr negative_congr add_commutative add_associative
    multiply_commutative multiply_associative multiply_add multiply_negative negative_involution)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalDivision
  (divide subtract subst_subtract rationalEq_of_eq rationalEq_refl rationalEq_symm
    rationalEq_trans rationalEq_recode recode_eq_of_rationalEq
    rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr
    add_zero_left add_zero_right subtract_self
    multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right positive_nonzero)
open RationalNormalForm (wellFormed subst_wellFormed normalize_well_formed normalize_fixed_point)
open RationalLocalExceptional
  (matMul_add_right matMul_add_left matNeg_eq_scaleMat matMul_neg_left matMul_neg_right
    scaleMat_add scaleMat_neg matInv_unique)
open RationalLocalInversion
  (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right
    scaleMat_scaleMat scaleMat_one determinant_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalDefect (matEq_subMat matMul_subMat_rows matMul_subMat_cols)
open RationalMatrixAlgebra
  (isEq subst_isEq condVal subst_condVal isEq_of_eq isEq_of_ne condVal_one condVal_zero
    cell_congr identityMat subst_identityMat identityMat_at identityMat_diag identityMat_off
    diagMat subst_diagMat diagMat_at diagMat_diag diagMat_off
    matMul_diag_left matMul_diag_right
    matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr subst_matEq
    matMul subst_matMul matMul_cell_embedding matMul_congr matMul_congr_left matMul_congr_right
    matMul_assoc matMul_id_left matMul_id_right qsum_single_term subst_up_shift
    determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat
    matEq_matMul_product)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalBlockTriangular
  (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg matNeg_at matNeg_congr_matEq
    matAdd subst_matAdd matAdd_at matAdd_congr_matEq
    matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc
    matMul_zero_left matMul_zero_right transpose_zeroMat transpose_identityMat
    determinant_transpose)
open RationalDeterminantGramMatrix
  (gramMatrix subst_gramMatrix determinant_gram)
open RationalPositiveDefiniteInverse
  (ratInv subst_ratInv ratInv_mul_right ratInv_mul_left ratInv_nonzero_det ratInv_congr_matEq
    ratInv_transpose ratInv_symmetric ratInv_matMul symmetric_to_matEq_transpose
    symmetric_of_matEq_transpose)
open RationalSymmetricFactorization (symmetric subst_symmetric)
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matSub_at matSub_congr_matEq matMul_sub_left matMul_sub_right
    transpose_matAdd transpose_matNeg transpose_matSub transpose_scaleMat
    matTrace subst_matTrace matTrace_congr matTrace_well_formed matTrace_congr_matEq
    matTrace_zero matTrace_id matTrace_add matTrace_scale matTrace_neg matTrace_sub
    matTrace_transpose matTrace_mul_cyclic metricGram subst_metricGram)
open RationalMetricTraceInequalities
  (rectMetricAdjoint subst_rectMetricAdjoint rectMetricAdjoint_congr_matEq)
open RationalKroneckerProduct
  (matKron subst_matKron matKron_at matKron_read matKron_congr_matEq matKron_id
    matKron_scale_left matKron_scale_right matKron_add_left matKron_add_right
    transpose_matKron matMul_matKron metricGram_matKron gramMatrix_matKron
    determinant_matKron_id_left determinant_matKron_id_right determinant_matKron
    val_determinant_matKron nonzero_determinant_matKron ratInv_matKron
    determinant_zero lt_factor_right kron_lt_mul kron_quo_lt matMul_congr_matEq)
open RationalBlockSchur
  (blk subst_blk blk_congr blk_at blk_congr_matEq matEq_of_blk
    blk_zeroMat blk_identityMat_diag blk_identityMat_off blk_matAdd blk_matNeg blk_matSub
    blk_scaleMat blk_transpose blk_matKron blkMulData subst_blkMulData blkMulBody blkMulBody_at
    blk_matMul_cell determinant_zeroMat)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalPrimeValuation
  (nonzero subst_nonzero value subst_value congr_value value_multiply value_of_representation)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Helpers, Rational `matMul` Sum Bridge, Column Slices, and Trace Conjugation -/

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  LeanProofs.IPRA.zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  LeanProofs.IPRA.add_zero a

private theorem ipra_ne_symm {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] neg (b ≐ a) :=
  .impI (h.wk.impE Prf.hyp0.eqSymm)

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

private theorem scalarZero_wellFormed : Γ ⊢[PRAAx] wellFormed (scalarZero : PTm n) :=
  normalize_well_formed (ZT.ofNat zero) one (le_refl one)

@[simp] private theorem subst_one {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem congrRecode {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] recode a ≐ recode b := by
  ipra_congr (recode (var 0) : PTm 1) with [h] using [subst_recode]

private theorem matEq_of_eq {A B : PTm n} (M N : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N :=
  matEq_congr (.eqRefl A) h (.eqRefl M) (.eqRefl N) (matEq_refl A M N)

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (value_of_representation two scalarOne one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl _) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one)
    (LeanProofs.IPRA.Analysis.RationalIntegerNormalization.normalize_preserves_value
      (ZT.ofNat one) one (le_refl one))).andE₁

private theorem ratEq_mul_one_left (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply scalarOne x) x :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_left x)) (rationalEq_recode x)

private theorem ratEq_mul_one_right (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply x scalarOne) x :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right x)) (rationalEq_recode x)

private theorem ratEq_mul_zero_right (x : PTm n) {y : PTm n}
    (hy : Γ ⊢[PRAAx] rationalEq y scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply x y) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl x) hy)
    (rationalEq_of_eq (multiply_zero_right x))

private theorem mul_middle_swap (a b c : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply a (multiply b c)) (multiply b (multiply a c)) :=
  rationalEq_of_eq
    ((multiply_associative a b c).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative a b) (.eqRefl c)).eqTrans (multiply_associative b a c)))

private theorem zero_lt_one : Γ ⊢[PRAAx] lt (zero : PTm n) one :=
  Order.zero_lt_of_eq_succ (.eqRefl one)

private theorem lt_one_eq_zero {i : PTm n} (hi : Γ ⊢[PRAAx] lt i one) :
    Γ ⊢[PRAAx] i ≐ zero :=
  le_antisymm (Order.le_of_lt_succ hi) (zero_le i)

private theorem ratInv_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] matEq (ratInv (identityMat m) m) (identityMat m) m m := by
  have hDet : Γ ⊢[PRAAx] nonzero (determinant (identityMat m) m) :=
    nonzero_of_rationalEq scalar_one_nonzero (determinant_identityMat m)
  exact matInv_unique (identityMat m) (ratInv (identityMat m) m) (identityMat m) m
    (ratInv_mul_left (identityMat m) m hDet) (matMul_id_left (identityMat m) m m)

private theorem nonzero_det_of_inv_left (C m : PTm n)
    (hC : Γ ⊢[PRAAx] matEq (matMul C C m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant C m) := by
  have hEq : Γ ⊢[PRAAx] rationalEq (multiply (determinant C m) (determinant C m)) scalarOne :=
    rationalEq_trans (rationalEq_symm (determinant_matMul C C m))
      (rationalEq_trans (determinant_congr_matEq _ _ m hC) (determinant_identityMat m))
  have hNZ := nonzero_of_rationalEq scalar_one_nonzero hEq
  exact ((RationalLocalSmith.nonzero_multiply_iff (determinant C m) (determinant C m)).iffMp hNZ).andE₁

private theorem ratSum_single (f : PTm 2) (N k x : PTm n)
    (hk : Γ ⊢[PRAAx] lt k N)
    (hOff : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
      rationalEq (term f (var 0) (Syn.shift x)) scalarZero)) :
    Γ ⊢[PRAAx] rationalEq (RationalFiniteSum.sum f N x) (term f k x) := by
  let g : PTm 2 := condVal (isEq (var 0) (fstT (var 1)))
    (recode (term f (fstT (var 1)) (sndT (var 1)))) scalarZero
  have hgOff : Γ ⊢[PRAAx] supportedAt g N k (pairT k x) := by
    refine .allI (.impI (.impI ?_))
    let N₁ := Syn.shift N; let k₁ := Syn.shift k; let x₁ := Syn.shift x
    let r : PTm (n + 1) := var 0
    let Δ := neg (r ≐ k₁) :: lt r N₁ :: Γ.map Fm.shift
    have hp1 : Δ ⊢[PRAAx] fstT (Syn.shift (pairT k x)) ≐ k₁ := by
      simp only [k₁, x₁, Syn.shift, subst_pairT]; exact fst_pair k₁ x₁
    have hne' : Δ ⊢[PRAAx] neg (r ≐ fstT (Syn.shift (pairT k x))) :=
      .impI ((Prf.hyp0 : Δ ⊢[PRAAx] neg (r ≐ k₁)).wk.impE (Prf.hyp0.eqTrans hp1.wk))
    simp only [g, inst2, subst_condVal, subst_isEq, subst_recode, subst_term,
      subst_fstT, subst_sndT, subst_scalarZero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact condVal_zero (isEq_of_ne hne')
  have hgHit : Γ ⊢[PRAAx] inst2 g k (pairT k x) ≐ recode (term f k x) := by
    simp only [g, inst2, subst_condVal, subst_isEq, subst_recode, subst_term,
      subst_fstT, subst_sndT, subst_scalarZero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc1 : Γ ⊢[PRAAx] condVal (isEq k (fstT (pairT k x)))
        (recode (term f (fstT (pairT k x)) (sndT (pairT k x)))) scalarZero ≐
        recode (term f (fstT (pairT k x)) (sndT (pairT k x))) :=
      condVal_one (isEq_of_eq (fst_pair k x).eqSymm)
    exact hc1.eqTrans (congrRecode (congrInst2 f (fst_pair k x) (snd_pair k x)))
  have hSingle := sum_value g N k (pairT k x) (recode (term f k x)) hk hgOff hgHit
    (recode_guard (term f k x))
  have hExt : Γ ⊢[PRAAx] termwiseEq f g N x (pairT k x) := by
    refine .allI (.impI ?_)
    let N₁ := Syn.shift N; let k₁ := Syn.shift k; let x₁ := Syn.shift x
    let r : PTm (n + 1) := var 0
    let Δ := lt r N₁ :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] lt r N₁ := Prf.hyp0
    refine .orE (eq_or_ne r k₁) ?_ ?_
    · have hp1 : ((r ≐ k₁) :: Δ) ⊢[PRAAx] fstT (Syn.shift (pairT k x)) ≐ r := by
        simp only [k₁, x₁, Syn.shift, subst_pairT]; exact (fst_pair k₁ x₁).eqTrans Prf.hyp0.eqSymm
      have hp2 : ((r ≐ k₁) :: Δ) ⊢[PRAAx] sndT (Syn.shift (pairT k x)) ≐ x₁ := by
        simp only [k₁, x₁, Syn.shift, subst_pairT]; exact snd_pair k₁ x₁
      have hgVal : ((r ≐ k₁) :: Δ) ⊢[PRAAx]
          term g r (Syn.shift (pairT k x)) ≐ recode (term f r x₁) := by
        change ((r ≐ k₁) :: Δ) ⊢[PRAAx] inst2 g r (Syn.shift (pairT k x)) ≐ recode (inst2 f r x₁)
        simp only [g, inst2, subst_condVal, subst_isEq, subst_recode, subst_term,
          subst_fstT, subst_sndT, subst_scalarZero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (condVal_one (isEq_of_eq hp1.eqSymm)).eqTrans
          (congrRecode (congrInst2 f hp1 hp2))
      exact rationalEq_trans (rationalEq_symm (rationalEq_recode (term f r x₁))) (rationalEq_of_eq hgVal.eqSymm)
    · have hp1 : (neg (r ≐ k₁) :: Δ) ⊢[PRAAx] fstT (Syn.shift (pairT k x)) ≐ k₁ := by
        simp only [k₁, x₁, Syn.shift, subst_pairT]; exact fst_pair k₁ x₁
      have hne' : (neg (r ≐ k₁) :: Δ) ⊢[PRAAx] neg (r ≐ fstT (Syn.shift (pairT k x))) :=
        .impI (Prf.hyp1.impE (Prf.hyp0.eqTrans hp1.wk))
      have hgZero : (neg (r ≐ k₁) :: Δ) ⊢[PRAAx]
          term g r (Syn.shift (pairT k x)) ≐ scalarZero := by
        change (neg (r ≐ k₁) :: Δ) ⊢[PRAAx] inst2 g r (Syn.shift (pairT k x)) ≐ scalarZero
        simp only [g, inst2, subst_condVal, subst_isEq, subst_recode, subst_term,
          subst_fstT, subst_sndT, subst_scalarZero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact condVal_zero (isEq_of_ne hne')
      have hOff' : Δ ⊢[PRAAx] lt r N₁ ⟶ neg (r ≐ k₁) ⟶
          rationalEq (term f r x₁) scalarZero := by
        have h0 : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
            neg (var 0 ≐ Syn.shift k₁) ⟶ rationalEq (term f (var 0) (Syn.shift x₁)) scalarZero) := by
          have hs := hOff.shift
          simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, LeanProofs.IPRA.subst_neg,
            Fm.subst_eq, subst_rationalEq, subst_term, subst_scalarZero, Syn.subst_var,
            up_var_zero, subst_up_shift] at hs
          exact hs
        have h1 : Γ.map Fm.shift ⊢[PRAAx] lt r N₁ ⟶ neg (r ≐ k₁) ⟶
            rationalEq (term f r x₁) scalarZero := by
          simpa only [Fm.subst_imp, subst_lt, LeanProofs.IPRA.subst_neg, Fm.subst_eq,
            subst_rationalEq, subst_term, subst_scalarZero, Syn.subst_var, Syn.inst_zero,
            Syn.subst_inst_shift] using h0.allE r
        exact h1.wk
      have hTermZero := (hOff'.impE hr).wk.impE Prf.hyp0
      exact rationalEq_trans hTermZero (rationalEq_of_eq hgZero.eqSymm)
  exact rationalEq_trans (rationalEq_of_eq ((sum_ext f g N x (pairT k x) hExt).eqTrans hSingle))
    (recode_equal (term f k x))

/-- Canonical rational multiplication sum body: `(l, (A, B, i, j)) ↦ cell A i l * cell B l j`. -/
def matMulSumBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (fstT (sndT (sndT (var 1)))) (var 0))
    (cell (fstT (sndT (var 1))) (var 0) (sndT (sndT (sndT (var 1)))))

theorem inst2_matMulSumBody (A B i j l : PTm n) :
    Γ ⊢[PRAAx] inst2 matMulSumBody l (pairT A (pairT B (pairT i j))) ≐
      multiply (cell A i l) (cell B l j) := by
  have h1 := fst_pair (Γ := Γ) A (pairT B (pairT i j))
  have h2 := snd_pair (Γ := Γ) A (pairT B (pairT i j))
  have hB := (congrFst h2).eqTrans (fst_pair B (pairT i j))
  have hij := (congrSnd h2).eqTrans (snd_pair B (pairT i j))
  have hi := (congrFst hij).eqTrans (fst_pair i j)
  have hj := (congrSnd hij).eqTrans (snd_pair i j)
  simp only [matMulSumBody, inst2, subst_multiply, subst_cell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact multiply_congr (cell_congr h1 hi (.eqRefl l)) (cell_congr hB (.eqRefl l) hj)

/-- Entry `(i, j)` of `matMul A B M K N` equals the canonical rational sum `∑_{l<K} A_{i,l} B_{l,j}`. -/
theorem matMul_cell_eq_ratSum (A B M K N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M K N) i j)
      (RationalFiniteSum.sum matMulSumBody K (pairT A (pairT B (pairT i j)))) := by
  let x := pairT A (pairT B (pairT i j))
  have hMat := matMul_cell_embedding (Γ := Γ) A B M K N i j hi hj
  have hSum : Γ ⊢[PRAAx] embed (RationalFiniteSum.sum matMulSumBody K x) ≐
      scalarDot (matrix A M K) (matrix B K N) K i j := by
    refine (embed_sum matMulSumBody K x).eqTrans ?_
    refine GaussianRationalFiniteSum.sum_congr_bounded (embedBody matMulSumBody) scalarBody K x
      (scalarData (matrix A M K) (matrix B K N) i j) (.allI (.impI ?_))
    let l : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let B₁ := Syn.shift B
    let M₁ := Syn.shift M; let K₁ := Syn.shift K; let N₁ := Syn.shift N
    let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let Δ := lt l K₁ :: Γ.map Fm.shift
    have hl : Δ ⊢[PRAAx] lt l K₁ := Prf.hyp0
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := (Order.shift_lt hi).wk
    have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := (Order.shift_lt hj).wk
    have hs1 : Syn.shift x = pairT A₁ (pairT B₁ (pairT i₁ j₁)) := by
      simp only [x, A₁, B₁, i₁, j₁, Syn.shift, subst_pairT]
    have hs2 : Syn.shift (scalarData (matrix A M K) (matrix B K N) i j) =
        scalarData (matrix A₁ M₁ K₁) (matrix B₁ K₁ N₁) i₁ j₁ := by
      simp only [A₁, B₁, M₁, K₁, N₁, i₁, j₁, Syn.shift, subst_scalarData, subst_matrix]
    rw [hs1, hs2]
    have hL : Δ ⊢[PRAAx] inst2 (embedBody matMulSumBody) l (pairT A₁ (pairT B₁ (pairT i₁ j₁))) ≐
        qmul (embed (cell A₁ i₁ l)) (embed (cell B₁ l j₁)) := by
      simp only [embedBody, inst2, subst_embed]
      rw [show Syn.subst ![l, pairT A₁ (pairT B₁ (pairT i₁ j₁))] matMulSumBody =
          inst2 matMulSumBody l (pairT A₁ (pairT B₁ (pairT i₁ j₁))) by rfl]
      exact (embed_congr (inst2_matMulSumBody A₁ B₁ i₁ j₁ l)).eqTrans (embed_multiply _ _)
    have hA := matrix_lookup (Γ := Δ) A₁ M₁ K₁ i₁ l hi₁ hl
    have hB := matrix_lookup (Γ := Δ) B₁ K₁ N₁ l j₁ hl hj₁
    have hR := scalar_body_at (Γ := Δ) (matrix A₁ M₁ K₁) (matrix B₁ K₁ N₁) i₁ j₁ l
    exact hL.eqTrans ((qmul_congr hA.eqSymm hB.eqSymm).eqTrans hR.eqSymm)
  exact (embed_eq_iff (Γ := Γ) _ _).iffMp (hMat.eqTrans hSum.eqSymm)

/-- Extract column `k` of an `m`-row matrix `A` as an `m × 1` column matrix. -/
def colOfMat (A k m : PTm n) : PTm n := subMat A zero k m one

ipra_subst colOfMat [subst_subMat, PTm.subst_zero, subst_one]

/-- Standard `k`-th basis column vector of length `h` (`h × 1` matrix). -/
def stdCol (h k : PTm n) : PTm n := colOfMat (identityMat h) k h

ipra_subst stdCol [subst_colOfMat, subst_identityMat]

theorem colOfMat_congr {A A' k k' m m' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hk : Γ ⊢[PRAAx] k ≐ k') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] colOfMat A k m ≐ colOfMat A' k' m' := by
  ipra_congr (colOfMat (var 0) (var 1) (var 2) : PTm 3) with [hA, hk, hm] using [subst_colOfMat]

theorem colOfMat_at (A k m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (colOfMat A k m) i zero ≐ cell A i k :=
  (subMat_at A zero k m one i zero hi zero_lt_one).eqTrans
    (cell_congr (.eqRefl A) (ipra_zero_add i) (ipra_add_zero k))

theorem colOfMat_congr_matEq {A B k m n_ : PTm n} (hAB : Γ ⊢[PRAAx] matEq A B m n_)
    (hk : Γ ⊢[PRAAx] lt k n_) :
    Γ ⊢[PRAAx] matEq (colOfMat A k m) (colOfMat B k m) m one := by
  refine matEq_intro _ _ m one ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let k₂ := Syn.shift (Syn.shift k); let m₂ := Syn.shift (Syn.shift m); let n₂ := Syn.shift (Syn.shift n_)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j one :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1
  have hj0 : Δ ⊢[PRAAx] j ≐ zero := lt_one_eq_zero Prf.hyp0
  have hk₂ : Δ ⊢[PRAAx] lt k₂ n₂ := by
    simpa only [Δ, k₂, n₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hk.shift.shift.wk.wk
  have hAB₂ : Δ ⊢[PRAAx] matEq A₂ B₂ m₂ n₂ := by
    simpa only [Δ, A₂, B₂, m₂, n₂, Fm.shift, List.map_map, Function.comp_apply, subst_matEq, Syn.shift] using
      hAB.shift.shift.wk.wk
  have hL := (cell_congr (.eqRefl _) (.eqRefl i) hj0).eqTrans (colOfMat_at A₂ k₂ m₂ i hi)
  have hR := (cell_congr (.eqRefl _) (.eqRefl i) hj0).eqTrans (colOfMat_at B₂ k₂ m₂ i hi)
  have hCell := matEq_at hAB₂ hi hk₂
  simpa only [Δ, A₂, B₂, k₂, m₂, i, j, one, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
    subst_matEq, subst_colOfMat, subst_lt, PTm.subst_succ, PTm.subst_zero, Syn.subst_var,
    fin_succ_zero_eq_one, Syn.shift] using
    rationalEq_trans (rationalEq_of_eq hL) (rationalEq_trans hCell (rationalEq_of_eq hR.eqSymm))

theorem stdCol_diag (h k i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k h)
    (hik : Γ ⊢[PRAAx] i ≐ k) :
    Γ ⊢[PRAAx] cell (stdCol h k) i zero ≐ scalarOne :=
  (colOfMat_at (identityMat h) k h i hi).eqTrans (identityMat_diag h i k hi hk hik)

theorem stdCol_off (h k i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k h)
    (hne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] cell (stdCol h k) i zero ≐ scalarZero :=
  (colOfMat_at (identityMat h) k h i hi).eqTrans (identityMat_off h i k hi hk hne)

theorem matMul_stdCol (A m h k : PTm n) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (matMul A (stdCol h k) m h one) (colOfMat A k m) m one := by
  have hk1 : Γ ⊢[PRAAx] le (k + one) h := le_congr (succ_eq_add_one k) (.eqRefl h) hk
  have hCol := matMul_subMat_cols A (identityMat h) m h k one h hk1
  have hm0 : Γ ⊢[PRAAx] le (zero + m) m :=
    le_congr (ipra_zero_add m).eqSymm (.eqRefl m) (le_refl m)
  have hId := matEq_subMat hm0 hk1 (matMul_id_right A m h)
  exact matEq_trans hCol hId

/-- Conjugating a matrix by an involution `C` (`C² = I`) preserves trace. -/
theorem matTrace_conj_invol (C X h : PTm n)
    (hC2 : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h) :
    Γ ⊢[PRAAx] matTrace (matMul C (matMul X C h h h) h h h) h ≐ matTrace X h :=
  (matTrace_mul_cyclic C (matMul X C h h h) h h).eqTrans
    ((matTrace_congr_matEq (matMul_assoc X C C h h h h)).eqTrans
      ((matTrace_congr_matEq (matMul_congr_right X h h h hC2)).eqTrans
        (matTrace_congr_matEq (matMul_id_right X h h))))

/-! ## Section 1: Finite-Dimensional Rational Algebras in Regular Representation -/

/-- Sum body `(k, (x, E, i, j)) ↦ x_{k,0} · (E_k)_{i,j}` for the regular representation. -/
def regRepBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (var 0) zero)
    (cell (entry (fstT (sndT (var 1))) (var 0)) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))))

theorem inst2_regRepBody (x E i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 regRepBody k (pairT x (pairT E (pairT i j))) ≐
      multiply (cell x k zero) (cell (entry E k) i j) := by
  have hx := fst_pair (Γ := Γ) x (pairT E (pairT i j))
  have hp := snd_pair (Γ := Γ) x (pairT E (pairT i j))
  have hE := (congrFst hp).eqTrans (fst_pair E (pairT i j))
  have hij := (congrSnd hp).eqTrans (snd_pair E (pairT i j))
  have hi := (congrFst hij).eqTrans (fst_pair i j)
  have hj := (congrSnd hij).eqTrans (snd_pair i j)
  simp only [regRepBody, inst2, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
    PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact multiply_congr (cell_congr hx (.eqRefl k) (.eqRefl zero))
    (cell_congr (entry_congr hE (.eqRefl k)) hi hj)

/-- `(i, j)`-entry of the regular representation `L(x) = ∑_{k<h} x_k E_k`. -/
def regRepCell (E h x i j : PTm n) : PTm n :=
  RationalFiniteSum.sum regRepBody h (pairT x (pairT E (pairT i j)))

ipra_subst regRepCell [subst_sum, subst_pairT]

theorem regRepCell_congr {E E' h h' x x' i i' j j' : PTm n}
    (hE : Γ ⊢[PRAAx] E ≐ E') (hh : Γ ⊢[PRAAx] h ≐ h') (hx : Γ ⊢[PRAAx] x ≐ x')
    (hi : Γ ⊢[PRAAx] i ≐ i') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] regRepCell E h x i j ≐ regRepCell E' h' x' i' j' := by
  ipra_congr (regRepCell (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hE, hh, hx, hi, hj] using [subst_regRepCell]

/-- Table body for `regRep E h x`. -/
def regRepTableBody : PTm 3 :=
  regRepCell (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

/-- Regular representation matrix `L(x) = ∑_{k<h} x_k E_k : h × h`. -/
def regRep (E h x : PTm n) : PTm n :=
  table regRepTableBody h h (pairT E (pairT h x))

ipra_subst regRep [subst_table, subst_pairT]

theorem regRep_congr {E E' h h' x x' : PTm n}
    (hE : Γ ⊢[PRAAx] E ≐ E') (hh : Γ ⊢[PRAAx] h ≐ h') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] regRep E h x ≐ regRep E' h' x' := by
  ipra_congr (regRep (var 0) (var 1) (var 2) : PTm 3) with [hE, hh, hx] using [subst_regRep]

theorem regRep_at (E h x i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (regRep E h x) i j ≐ regRepCell E h x i j := by
  have ht := table_lookup (Γ := Γ) regRepTableBody h h (pairT E (pairT h x)) i j hi hj
  have h1 := fst_pair (Γ := Γ) E (pairT h x)
  have h2 := snd_pair (Γ := Γ) E (pairT h x)
  have hh := (congrFst h2).eqTrans (fst_pair h x)
  have hx := (congrSnd h2).eqTrans (snd_pair h x)
  simp only [regRepTableBody, subst_regRepCell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at ht
  exact ht.eqTrans (regRepCell_congr h1 hh hx (.eqRefl i) (.eqRefl j))

theorem regRep_congr_matEq {E h x y : PTm n} (hxy : Γ ⊢[PRAAx] matEq x y h one) :
    Γ ⊢[PRAAx] matEq (regRep E h x) (regRep E h y) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let h₂ := Syn.shift (Syn.shift h)
  let x₂ := Syn.shift (Syn.shift x); let y₂ := Syn.shift (Syn.shift y)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hxy₂ : Δ ⊢[PRAAx] matEq x₂ y₂ h₂ one := by
    simpa only [Δ, x₂, y₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_matEq,
      subst_one, Syn.shift] using hxy.shift.shift.wk.wk
  have hL := regRep_at (Γ := Δ) E₂ h₂ x₂ i j hi hj
  have hR := regRep_at (Γ := Δ) E₂ h₂ y₂ i j hi hj
  have hSum : Δ ⊢[PRAAx] regRepCell E₂ h₂ x₂ i j ≐ regRepCell E₂ h₂ y₂ i j := by
    refine sum_ext regRepBody regRepBody h₂ (pairT x₂ (pairT E₂ (pairT i j)))
      (pairT y₂ (pairT E₂ (pairT i j))) (.allI (.impI ?_))
    let r : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let h₃ := Syn.shift h₂; let x₃ := Syn.shift x₂; let y₃ := Syn.shift y₂
    let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let Δ' := lt r h₃ :: Δ.map Fm.shift
    have hr : Δ' ⊢[PRAAx] lt r h₃ := Prf.hyp0
    have hxy₃ : Δ' ⊢[PRAAx] matEq x₃ y₃ h₃ one := by
      simpa only [Δ', x₃, y₃, h₃, Fm.shift, subst_matEq, subst_one, Syn.shift] using hxy₂.shift.wk
    have hs1 : Syn.shift (pairT x₂ (pairT E₂ (pairT i j))) = pairT x₃ (pairT E₃ (pairT i₃ j₃)) := by
      simp only [x₃, E₃, i₃, j₃, Syn.shift, subst_pairT]
    have hs2 : Syn.shift (pairT y₂ (pairT E₂ (pairT i j))) = pairT y₃ (pairT E₃ (pairT i₃ j₃)) := by
      simp only [y₃, E₃, i₃, j₃, Syn.shift, subst_pairT]
    rw [hs1, hs2, term, term]
    have ht1 := inst2_regRepBody (Γ := Δ') x₃ E₃ i₃ j₃ r
    have ht2 := inst2_regRepBody (Γ := Δ') y₃ E₃ i₃ j₃ r
    have hCell := matEq_at hxy₃ hr (zero_lt_one (Γ := Δ'))
    exact rationalEq_trans (rationalEq_of_eq ht1)
      (rationalEq_trans (rationalEq_multiply_congr hCell (rationalEq_refl _))
        (rationalEq_of_eq ht2.eqSymm))
  simpa only [Δ, E₂, h₂, x₂, y₂, i, j, Syn.shift, subst_regRep] using
    rationalEq_of_eq (hL.eqTrans (hSum.eqTrans hR.eqSymm))

/-- Coordinates of a matrix `X` applied to unit `u`: `X · u : h × 1`. -/
def algCoords (X u h : PTm n) : PTm n := matMul X u h h one
ipra_subst algCoords [subst_matMul, subst_one]

/-- Algebra product in coordinates: `algMul E h x y := L(x) · y : h × 1`. -/
def algMul (E h x y : PTm n) : PTm n := matMul (regRep E h x) y h h one
ipra_subst algMul [subst_matMul, subst_regRep, subst_one]

/-- Field/algebra norm `det(L(x))`. -/
def algNorm (E h x : PTm n) : PTm n := determinant (regRep E h x) h
ipra_subst algNorm [subst_determinant, subst_regRep]

/-- Field/algebra trace `tr(L(x))`. -/
def algTrace (E h x : PTm n) : PTm n := matTrace (regRep E h x) h
ipra_subst algTrace [subst_matTrace, subst_regRep]

/-- Predicate asserting `X` belongs to the regular algebra generated by `(E, u)`. -/
def inRegAlg (E u h X : PTm n) : Fm PTm n := matEq X (regRep E h (algCoords X u h)) h h
ipra_subst inRegAlg [subst_matEq, subst_regRep, subst_algCoords]

/-- Right-unit axiom: `E_k · u = e_k` for every `k < h`. -/
def isAlgRightUnit (E u h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶
    matEq (algCoords (entry (Syn.shift E) (var 0)) (Syn.shift u) (Syn.shift h))
      (stdCol (Syn.shift h) (var 0)) (Syn.shift h) one)

@[simp] theorem subst_isAlgRightUnit {l : ℕ} (σ : Fin n → PTm l) (E u h : PTm n) :
    Fm.subst (isAlgRightUnit E u h) σ =
      isAlgRightUnit (Syn.subst σ E) (Syn.subst σ u) (Syn.subst σ h) := by
  simp only [isAlgRightUnit, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_algCoords,
    subst_entry, subst_stdCol, subst_one, Syn.subst_var, up_var_zero, subst_up_shift]

/-- Basis associativity axiom: `E_r · E_s = L(col_s(E_r))` for all `r, s < h`. -/
def isAlgAssoc (E h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift h)) ⟶
      matEq (matMul (entry (Syn.shift (Syn.shift E)) (var 1))
          (entry (Syn.shift (Syn.shift E)) (var 0))
          (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)))
        (regRep (Syn.shift (Syn.shift E)) (Syn.shift (Syn.shift h))
          (colOfMat (entry (Syn.shift (Syn.shift E)) (var 1)) (var 0) (Syn.shift (Syn.shift h))))
        (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h))))

@[simp] theorem subst_isAlgAssoc {l : ℕ} (σ : Fin n → PTm l) (E h : PTm n) :
    Fm.subst (isAlgAssoc E h) σ = isAlgAssoc (Syn.subst σ E) (Syn.subst σ h) := by
  simp only [isAlgAssoc, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
    subst_entry, subst_regRep, subst_colOfMat, Syn.subst_var,
    up_var_zero, up2_var_one, subst_up_shift, subst_up2_shift2]

/-- Basis commutativity axiom: `E_r · E_s = E_s · E_r` for all `r, s < h`. -/
def isAlgComm (E h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift h)) ⟶
      matEq (matMul (entry (Syn.shift (Syn.shift E)) (var 1))
          (entry (Syn.shift (Syn.shift E)) (var 0))
          (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)))
        (matMul (entry (Syn.shift (Syn.shift E)) (var 0))
          (entry (Syn.shift (Syn.shift E)) (var 1))
          (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)))
        (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h))))

@[simp] theorem subst_isAlgComm {l : ℕ} (σ : Fin n → PTm l) (E h : PTm n) :
    Fm.subst (isAlgComm E h) σ = isAlgComm (Syn.subst σ E) (Syn.subst σ h) := by
  simp only [isAlgComm, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
    subst_entry, Syn.subst_var, up_var_zero, up2_var_one, subst_up_shift, subst_up2_shift2]

/-- Associative unital rational algebra predicate on basis multiplication table `E` and unit `u`. -/
def isRatAlg (E u h : PTm n) : Fm PTm n :=
  isAlgRightUnit E u h ⋏ matEq (regRep E h u) (identityMat h) h h ⋏ isAlgAssoc E h

@[simp] theorem subst_isRatAlg {l : ℕ} (σ : Fin n → PTm l) (E u h : PTm n) :
    Fm.subst (isRatAlg E u h) σ = isRatAlg (Syn.subst σ E) (Syn.subst σ u) (Syn.subst σ h) := by
  simp only [isRatAlg, Fm.subst_and, subst_isAlgRightUnit, subst_matEq, subst_regRep,
    subst_identityMat, subst_isAlgAssoc]

/-- Commutative unital rational algebra predicate. -/
def isCommRatAlg (E u h : PTm n) : Fm PTm n :=
  isRatAlg E u h ⋏ isAlgComm E h

@[simp] theorem subst_isCommRatAlg {l : ℕ} (σ : Fin n → PTm l) (E u h : PTm n) :
    Fm.subst (isCommRatAlg E u h) σ =
      isCommRatAlg (Syn.subst σ E) (Syn.subst σ u) (Syn.subst σ h) := by
  simp only [isCommRatAlg, Fm.subst_and, subst_isRatAlg, subst_isAlgComm]

theorem isRatAlg_rightUnit_at {E u h k : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg E u h)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (algCoords (entry E k) u h) (stdCol h k) h one := by
  have hi := hAlg.andE₁.allE k
  simp only [isAlgRightUnit, Fm.subst_imp, subst_lt, subst_matEq, subst_algCoords, subst_entry,
    subst_stdCol, subst_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hi
  exact hi.impE hk

theorem isRatAlg_leftUnit {E u h : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] matEq (regRep E h u) (identityMat h) h h :=
  hAlg.andE₂.andE₁

theorem isRatAlg_assoc_at {E u h r s : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg E u h)
    (hr : Γ ⊢[PRAAx] lt r h) (hs : Γ ⊢[PRAAx] lt s h) :
    Γ ⊢[PRAAx] matEq (matMul (entry E r) (entry E s) h h h)
      (regRep E h (colOfMat (entry E r) s h)) h h := by
  have h1 := hAlg.andE₂.andE₂.allE r
  simp only [isAlgAssoc, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
    subst_entry, subst_regRep, subst_colOfMat, Syn.subst_var, up_var_zero, subst_up_shift,
    Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one] at h1
  have h2 := (h1.impE hr).allE s
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_entry, subst_regRep,
    subst_colOfMat, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
  exact h2.impE hs

theorem isCommRatAlg_comm_at {E u h r s : PTm n} (hC : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (hr : Γ ⊢[PRAAx] lt r h) (hs : Γ ⊢[PRAAx] lt s h) :
    Γ ⊢[PRAAx] matEq (matMul (entry E r) (entry E s) h h h)
      (matMul (entry E s) (entry E r) h h h) h h := by
  have h1 := hC.andE₂.allE r
  simp only [isAlgComm, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
    subst_entry, Syn.subst_var, up_var_zero, subst_up_shift,
    Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one] at h1
  have h2 := (h1.impE hr).allE s
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_entry, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h2
  exact h2.impE hs

theorem regRep_stdCol (E h k : PTm n) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (regRep E h (stdCol h k)) (entry E k) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let h₂ := Syn.shift (Syn.shift h)
  let k₂ := Syn.shift (Syn.shift k)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hk₂ : Δ ⊢[PRAAx] lt k₂ h₂ := by
    simpa only [Δ, k₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hk.shift.shift.wk.wk
  have hAt := regRep_at (Γ := Δ) E₂ h₂ (stdCol h₂ k₂) i j hi hj
  let d := pairT (stdCol h₂ k₂) (pairT E₂ (pairT i j))
  have hOff : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h₂) ⟶ neg (var 0 ≐ Syn.shift k₂) ⟶
      rationalEq (term regRepBody (var 0) (Syn.shift d)) scalarZero) := by
    refine .allI (.impI (.impI ?_))
    let r : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let h₃ := Syn.shift h₂; let k₃ := Syn.shift k₂
    let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let Δ' := neg (r ≐ k₃) :: lt r h₃ :: Δ.map Fm.shift
    have hr : Δ' ⊢[PRAAx] lt r h₃ := Prf.hyp1
    have hk₃ : Δ' ⊢[PRAAx] lt k₃ h₃ := (Order.shift_lt hk₂).wk.wk
    have hs : Syn.shift d = pairT (stdCol h₃ k₃) (pairT E₃ (pairT i₃ j₃)) := by
      simp only [d, h₃, k₃, E₃, i₃, j₃, Syn.shift, subst_pairT, subst_stdCol]
    rw [hs, term]
    have ht := inst2_regRepBody (Γ := Δ') (stdCol h₃ k₃) E₃ i₃ j₃ r
    have h0 := stdCol_off (Γ := Δ') h₃ k₃ r hr hk₃ Prf.hyp0
    exact rationalEq_of_eq (ht.eqTrans ((multiply_congr h0 (.eqRefl _)).eqTrans (multiply_zero_left _)))
  have hSum := ratSum_single regRepBody h₂ k₂ d hk₂ hOff
  have hHit := inst2_regRepBody (Γ := Δ) (stdCol h₂ k₂) E₂ i j k₂
  have h1 := stdCol_diag (Γ := Δ) h₂ k₂ k₂ hk₂ hk₂ (.eqRefl k₂)
  have hFinal := rationalEq_trans (rationalEq_of_eq hAt)
    (rationalEq_trans hSum
      (rationalEq_trans (rationalEq_of_eq (hHit.eqTrans (multiply_congr h1 (.eqRefl _))))
        (ratEq_mul_one_left (cell (entry E₂ k₂) i j))))
  simpa only [Δ, E₂, h₂, k₂, i, j, Syn.shift, subst_regRep, subst_stdCol, subst_entry] using hFinal

theorem regRep_zero (E h : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep E h (zeroMat h one)) (zeroMat h h) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let h₂ := Syn.shift (Syn.shift h)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hAt := regRep_at (Γ := Δ) E₂ h₂ (zeroMat h₂ one) i j Prf.hyp1 Prf.hyp0
  have hZCell := zeroMat_at (Γ := Δ) h₂ h₂ i j Prf.hyp1 Prf.hyp0
  have hSumZ : Δ ⊢[PRAAx] regRepCell E₂ h₂ (zeroMat h₂ one) i j ≐
      RationalFiniteSum.sum RationalSumConstants.constantBody h₂ scalarZero := by
    refine sum_ext regRepBody RationalSumConstants.constantBody h₂ _ _ (.allI (.impI ?_))
    let r : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let h₃ := Syn.shift h₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let Δ' := lt r h₃ :: Δ.map Fm.shift
    have hs : Syn.shift (pairT (zeroMat h₂ one) (pairT E₂ (pairT i j))) =
        pairT (zeroMat h₃ one) (pairT E₃ (pairT i₃ j₃)) := by
      simp only [h₃, E₃, i₃, j₃, one, Syn.shift, subst_pairT, subst_zeroMat, PTm.subst_succ, PTm.subst_zero]
    have hsz : Syn.shift (scalarZero : PTm (n + 2)) = scalarZero := subst_scalarZero _
    rw [hs, hsz, RationalSumConstants.term_constant, term]
    have ht := inst2_regRepBody (Γ := Δ') (zeroMat h₃ one) E₃ i₃ j₃ r
    have h0 := zeroMat_at (Γ := Δ') h₃ one r zero Prf.hyp0 (zero_lt_one (Γ := Δ'))
    exact rationalEq_of_eq (ht.eqTrans ((multiply_congr h0 (.eqRefl _)).eqTrans (multiply_zero_left _)))
  have hConst := (RationalSumConstants.sum_constant (Γ := Δ) h₂ scalarZero scalarZero_wellFormed).eqTrans
    (multiply_zero_left _)
  simpa only [Δ, E₂, h₂, i, j, Syn.shift, subst_regRep, subst_zeroMat, subst_one] using
    rationalEq_of_eq (hAt.eqTrans (hSumZ.eqTrans (hConst.eqTrans hZCell.eqSymm)))

theorem regRep_add (E h x y : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep E h (matAdd x y h one))
      (matAdd (regRep E h x) (regRep E h y) h h) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let h₂ := Syn.shift (Syn.shift h)
  let x₂ := Syn.shift (Syn.shift x); let y₂ := Syn.shift (Syn.shift y)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hAtL := regRep_at (Γ := Δ) E₂ h₂ (matAdd x₂ y₂ h₂ one) i j hi hj
  have hAtR := (matAdd_at (regRep E₂ h₂ x₂) (regRep E₂ h₂ y₂) h₂ h₂ i j hi hj).eqTrans
    (add_congr (regRep_at (Γ := Δ) E₂ h₂ x₂ i j hi hj) (regRep_at (Γ := Δ) E₂ h₂ y₂ i j hi hj))
  have hExt : Δ ⊢[PRAAx] termwiseEq regRepBody (RationalSumAdditivity.addedBody regRepBody regRepBody)
      h₂ (pairT (matAdd x₂ y₂ h₂ one) (pairT E₂ (pairT i j)))
      (pairT (pairT x₂ (pairT E₂ (pairT i j))) (pairT y₂ (pairT E₂ (pairT i j)))) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let h₃ := Syn.shift h₂
    let x₃ := Syn.shift x₂; let y₃ := Syn.shift y₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let Δ' := lt r h₃ :: Δ.map Fm.shift
    have hr : Δ' ⊢[PRAAx] lt r h₃ := Prf.hyp0
    have hsL : Syn.shift (pairT (matAdd x₂ y₂ h₂ one) (pairT E₂ (pairT i j))) =
        pairT (matAdd x₃ y₃ h₃ one) (pairT E₃ (pairT i₃ j₃)) := by
      simp only [x₃, y₃, h₃, E₃, i₃, j₃, one, Syn.shift, subst_pairT, subst_matAdd, PTm.subst_succ, PTm.subst_zero]
    have hsR : Syn.shift (pairT (pairT x₂ (pairT E₂ (pairT i j))) (pairT y₂ (pairT E₂ (pairT i j)))) =
        pairT (pairT x₃ (pairT E₃ (pairT i₃ j₃))) (pairT y₃ (pairT E₃ (pairT i₃ j₃))) := by
      simp only [x₃, y₃, E₃, i₃, j₃, Syn.shift, subst_pairT]
    rw [hsL, hsR, term, term]
    have htL := (inst2_regRepBody (Γ := Δ') (matAdd x₃ y₃ h₃ one) E₃ i₃ j₃ r).eqTrans
      (multiply_congr (matAdd_at x₃ y₃ h₃ one r zero hr (zero_lt_one (Γ := Δ'))) (.eqRefl _))
    have htDist : Δ' ⊢[PRAAx] multiply (add (cell x₃ r zero) (cell y₃ r zero)) (cell (entry E₃ r) i₃ j₃) ≐
        add (multiply (cell x₃ r zero) (cell (entry E₃ r) i₃ j₃))
          (multiply (cell y₃ r zero) (cell (entry E₃ r) i₃ j₃)) :=
      (multiply_commutative (Γ := Δ') (add (cell x₃ r zero) (cell y₃ r zero)) (cell (entry E₃ r) i₃ j₃)).eqTrans
        ((multiply_add (cell (entry E₃ r) i₃ j₃) (cell x₃ r zero) (cell y₃ r zero)).eqTrans
          (add_congr (multiply_commutative _ _) (multiply_commutative _ _)))
    have htR := (RationalSumAdditivity.added_term (Γ := Δ') regRepBody regRepBody r
      (pairT x₃ (pairT E₃ (pairT i₃ j₃))) (pairT y₃ (pairT E₃ (pairT i₃ j₃)))).eqTrans
      (add_congr (inst2_regRepBody x₃ E₃ i₃ j₃ r) (inst2_regRepBody y₃ E₃ i₃ j₃ r))
    exact rationalEq_of_eq (htL.eqTrans (htDist.eqTrans htR.eqSymm))
  have hSum := (sum_ext regRepBody (RationalSumAdditivity.addedBody regRepBody regRepBody) h₂
      (pairT (matAdd x₂ y₂ h₂ one) (pairT E₂ (pairT i j)))
      (pairT (pairT x₂ (pairT E₂ (pairT i j))) (pairT y₂ (pairT E₂ (pairT i j)))) hExt).eqTrans
    (RationalSumAdditivity.sum_additive regRepBody regRepBody h₂
      (pairT x₂ (pairT E₂ (pairT i j))) (pairT y₂ (pairT E₂ (pairT i j))))
  simpa only [Δ, E₂, h₂, x₂, y₂, i, j, Syn.shift, subst_regRep, subst_matAdd, subst_one] using
    rationalEq_of_eq (hAtL.eqTrans (hSum.eqTrans hAtR.eqSymm))

theorem regRep_scale (s E h x : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep E h (scaleMat s x h one)) (scaleMat s (regRep E h x) h h) h h := by
  refine matEq_intro _ _ h h ?_
  let s₂ := Syn.shift (Syn.shift s); let E₂ := Syn.shift (Syn.shift E)
  let h₂ := Syn.shift (Syn.shift h); let x₂ := Syn.shift (Syn.shift x)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hAtL := regRep_at (Γ := Δ) E₂ h₂ (scaleMat s₂ x₂ h₂ one) i j hi hj
  have hAtR := (scaleMat_at s₂ (regRep E₂ h₂ x₂) h₂ h₂ i j hi hj).eqTrans
    (multiply_congr (.eqRefl s₂) (regRep_at (Γ := Δ) E₂ h₂ x₂ i j hi hj))
  have hExt : Δ ⊢[PRAAx] termwiseEq regRepBody (scaledBody regRepBody) h₂
      (pairT (scaleMat s₂ x₂ h₂ one) (pairT E₂ (pairT i j)))
      (pairT s₂ (pairT x₂ (pairT E₂ (pairT i j)))) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 3) := var 0
    let s₃ := Syn.shift s₂; let E₃ := Syn.shift E₂; let h₃ := Syn.shift h₂
    let x₃ := Syn.shift x₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let Δ' := lt r h₃ :: Δ.map Fm.shift
    have hr : Δ' ⊢[PRAAx] lt r h₃ := Prf.hyp0
    have hsL : Syn.shift (pairT (scaleMat s₂ x₂ h₂ one) (pairT E₂ (pairT i j))) =
        pairT (scaleMat s₃ x₃ h₃ one) (pairT E₃ (pairT i₃ j₃)) := by
      simp only [s₃, x₃, h₃, E₃, i₃, j₃, one, Syn.shift, subst_pairT, subst_scaleMat, PTm.subst_succ, PTm.subst_zero]
    have hsR : Syn.shift (pairT s₂ (pairT x₂ (pairT E₂ (pairT i j)))) =
        pairT s₃ (pairT x₃ (pairT E₃ (pairT i₃ j₃))) := by
      simp only [s₃, x₃, E₃, i₃, j₃, Syn.shift, subst_pairT]
    rw [hsL, hsR, term, term]
    have htL := (inst2_regRepBody (Γ := Δ') (scaleMat s₃ x₃ h₃ one) E₃ i₃ j₃ r).eqTrans
      ((multiply_congr (scaleMat_at s₃ x₃ h₃ one r zero hr (zero_lt_one (Γ := Δ'))) (.eqRefl _)).eqTrans
        (multiply_associative s₃ _ _))
    have htR := (scaled_term (Γ := Δ') regRepBody r s₃ (pairT x₃ (pairT E₃ (pairT i₃ j₃)))).eqTrans
      (multiply_congr (.eqRefl s₃) (inst2_regRepBody x₃ E₃ i₃ j₃ r))
    exact rationalEq_of_eq (htL.eqTrans htR.eqSymm)
  have hSum := (sum_ext regRepBody (scaledBody regRepBody) h₂
      (pairT (scaleMat s₂ x₂ h₂ one) (pairT E₂ (pairT i j)))
      (pairT s₂ (pairT x₂ (pairT E₂ (pairT i j)))) hExt).eqTrans
    (sum_homogeneous regRepBody h₂ s₂ (pairT x₂ (pairT E₂ (pairT i j))))
  simpa only [Δ, s₂, E₂, h₂, x₂, i, j, Syn.shift, subst_regRep, subst_scaleMat, subst_one] using
    rationalEq_of_eq (hAtL.eqTrans (hSum.eqTrans hAtR.eqSymm))

theorem regRep_neg (E h x : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep E h (matNeg x h one)) (matNeg (regRep E h x) h h) h h := by
  have h1 := regRep_congr_matEq (E := E) (matNeg_eq_scaleMat (Γ := Γ) x h one)
  have h2 := regRep_scale (Γ := Γ) (negative scalarOne) E h x
  have h3 := matEq_symm (matNeg_eq_scaleMat (Γ := Γ) (regRep E h x) h h)
  exact matEq_trans h1 (matEq_trans h2 h3)

theorem regRep_sub (E h x y : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep E h (matSub x y h one))
      (matSub (regRep E h x) (regRep E h y) h h) h h := by
  unfold matSub
  exact matEq_trans (regRep_add E h x (matNeg y h one))
    (matAdd_congr_matEq (matEq_refl _ _ _) (regRep_neg E h y))

/-! ### Four Fubini Interchange Laws for `regRep` -/

/-- Canonical sum body for `(A · L(x))_{i, j} = ∑_{k<h} x_k · (A · E_k)_{i, j}`. -/
def matMulRegRepLeftBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (var 0) zero)
    (cell (matMul (fstT (sndT (var 1))) (entry (fstT (sndT (sndT (var 1)))) (var 0))
      (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (sndT (sndT (var 1))))))
      (fstT (sndT (sndT (sndT (sndT (var 1)))))))
      (fstT (sndT (sndT (sndT (sndT (sndT (var 1)))))))
      (sndT (sndT (sndT (sndT (sndT (sndT (var 1))))))))

theorem inst2_matMulRegRepLeftBody (x A E m h i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 matMulRegRepLeftBody k
        (pairT x (pairT A (pairT E (pairT m (pairT h (pairT i j)))))) ≐
      multiply (cell x k zero) (cell (matMul A (entry E k) m h h) i j) := by
  simp only [matMulRegRepLeftBody, inst2, subst_multiply, subst_cell, subst_matMul, subst_entry,
    subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have px := fst_pair (Γ := Γ) x (pairT A (pairT E (pairT m (pairT h (pairT i j)))))
  have p1 := snd_pair (Γ := Γ) x (pairT A (pairT E (pairT m (pairT h (pairT i j)))))
  have pA := (congrFst p1).eqTrans (fst_pair A (pairT E (pairT m (pairT h (pairT i j)))))
  have p2 := (congrSnd p1).eqTrans (snd_pair A (pairT E (pairT m (pairT h (pairT i j)))))
  have pE := (congrFst p2).eqTrans (fst_pair E (pairT m (pairT h (pairT i j))))
  have p3 := (congrSnd p2).eqTrans (snd_pair E (pairT m (pairT h (pairT i j))))
  have pm := (congrFst p3).eqTrans (fst_pair m (pairT h (pairT i j)))
  have p4 := (congrSnd p3).eqTrans (snd_pair m (pairT h (pairT i j)))
  have ph := (congrFst p4).eqTrans (fst_pair h (pairT i j))
  have p5 := (congrSnd p4).eqTrans (snd_pair h (pairT i j))
  have pi := (congrFst p5).eqTrans (fst_pair i j)
  have pj := (congrSnd p5).eqTrans (snd_pair i j)
  exact multiply_congr (cell_congr px (.eqRefl k) (.eqRefl zero))
    (cell_congr (matMul_congr pA (entry_congr pE (.eqRefl k)) pm ph ph) pi pj)

/-- `(A · L(x))_{i, j} = ∑_{k<h} x_{k,0} · (A · E_k)_{i, j}` for `i < m`, `j < h`. -/
theorem matMul_regRep_left_at (A E m h x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (regRep E h x) m h h) i j)
      (RationalFiniteSum.sum matMulRegRepLeftBody h (pairT x (pairT A (pairT E (pairT m (pairT h (pairT i j))))))) := by
  let data := pairT A (pairT x (pairT E (pairT m (pairT h (pairT i j)))))
  let xLeft := pairT A (pairT (regRep E h x) (pairT i j))
  let xRight := pairT x (pairT A (pairT E (pairT m (pairT h (pairT i j)))))
  let triBody : PTm 3 :=
    multiply (cell (fstT (var 2)) (fstT (sndT (sndT (sndT (sndT (sndT (var 2))))))) (var 0))
      (multiply (cell (fstT (sndT (var 2))) (var 1) zero)
        (cell (entry (fstT (sndT (sndT (var 2)))) (var 1)) (var 0)
          (sndT (sndT (sndT (sndT (sndT (sndT (var 2)))))))))
  have h1 := matMul_cell_eq_ratSum A (regRep E h x) m h h i j hi hj
  have hL : Γ ⊢[PRAAx] termwiseEq matMulSumBody (rowSumBody triBody) h xLeft (pairT h data) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let E₁ := Syn.shift E; let m₁ := Syn.shift m; let h₁ := Syn.shift h
    let x₁ := Syn.shift x; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let data₁ := Syn.shift data
    let Δ := lt r h₁ :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] lt r h₁ := Prf.hyp0
    have hj₁ : Δ ⊢[PRAAx] lt j₁ h₁ := (Order.shift_lt hj).wk
    have hsL : Syn.shift xLeft = pairT A₁ (pairT (regRep E₁ h₁ x₁) (pairT i₁ j₁)) := by
      simp only [xLeft, A₁, E₁, h₁, x₁, i₁, j₁, Syn.shift, subst_pairT, subst_regRep]
    have hsP : Syn.shift (pairT h data) = pairT h₁ data₁ := by
      simp only [h₁, data₁, Syn.shift, subst_pairT]
    rw [hsL, hsP, term, term]
    have htL := (inst2_matMulSumBody (Γ := Δ) A₁ (regRep E₁ h₁ x₁) i₁ j₁ r).eqTrans
      (multiply_congr (.eqRefl _) (regRep_at E₁ h₁ x₁ r j₁ hr hj₁))
    have htRow := row_sum_at (Γ := Δ) triBody r h₁ data₁
    have hInner : Δ ⊢[PRAAx] scaledSum regRepBody h₁ (cell A₁ i₁ r) (pairT x₁ (pairT E₁ (pairT r j₁))) ≐
        row triBody r h₁ data₁ := by
      refine sum_ext (scaledBody regRepBody) (rowBody triBody) h₁ _ _ (.allI (.impI ?_))
      let k : PTm (n + 2) := var 0
      let r₂ := Syn.shift r; let A₂ := Syn.shift A₁; let x₂ := Syn.shift x₁; let E₂ := Syn.shift E₁
      let m₂ := Syn.shift m₁; let h₂ := Syn.shift h₁; let i₂ := Syn.shift i₁; let j₂ := Syn.shift j₁
      let data₂ := Syn.shift data₁
      let Δ' := lt k h₂ :: Δ.map Fm.shift
      have hs1 : Syn.shift (pairT (cell A₁ i₁ r) (pairT x₁ (pairT E₁ (pairT r j₁)))) =
          pairT (cell A₂ i₂ r₂) (pairT x₂ (pairT E₂ (pairT r₂ j₂))) := by
        simp only [A₂, i₂, r₂, x₂, E₂, j₂, Syn.shift, subst_pairT, subst_cell]
      have hs2 : Syn.shift (pairT r data₁) = pairT r₂ data₂ := by
        simp only [r₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT A₂ (pairT x₂ (pairT E₂ (pairT m₂ (pairT h₂ (pairT i₂ j₂))))) := by
        simp only [data₂, data₁, data, A₂, A₁, x₂, x₁, E₂, E₁, m₂, m₁, h₂, h₁, i₂, i₁, j₂, j₁,
          Syn.shift, subst_pairT]
      rw [hs1, hs2, term, term]
      have hS1 := (scaled_term (Γ := Δ') regRepBody k (cell A₂ i₂ r₂)
        (pairT x₂ (pairT E₂ (pairT r₂ j₂)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_regRepBody x₂ E₂ r₂ j₂ k))
      have hS2 : Δ' ⊢[PRAAx] inst2 (rowBody triBody) k (pairT r₂ data₂) ≐
          multiply (cell A₂ i₂ r₂) (multiply (cell x₂ k zero) (cell (entry E₂ k) r₂ j₂)) := by
        refine (row_entry (Γ := Δ') triBody r₂ k data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
          PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have pA := fst_pair (Γ := Δ') A₂ (pairT x₂ (pairT E₂ (pairT m₂ (pairT h₂ (pairT i₂ j₂)))))
        have p1 := snd_pair (Γ := Δ') A₂ (pairT x₂ (pairT E₂ (pairT m₂ (pairT h₂ (pairT i₂ j₂)))))
        have px := (congrFst p1).eqTrans (fst_pair x₂ _)
        have p2 := (congrSnd p1).eqTrans (snd_pair x₂ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₂ _)
        have p3 := (congrSnd p2).eqTrans (snd_pair E₂ _)
        have p4 := (congrSnd p3).eqTrans (snd_pair m₂ _)
        have p5 := (congrSnd p4).eqTrans (snd_pair h₂ _)
        have pi := (congrFst p5).eqTrans (fst_pair i₂ j₂)
        have pj := (congrSnd p5).eqTrans (snd_pair i₂ j₂)
        exact multiply_congr (cell_congr pA pi (.eqRefl r₂))
          (multiply_congr (cell_congr px (.eqRefl k) (.eqRefl zero))
            (cell_congr (entry_congr pE (.eqRefl k)) (.eqRefl r₂) pj))
      exact rationalEq_of_eq (hS1.eqTrans hS2.eqSymm)
    have hHomo := (sum_homogeneous (Γ := Δ) regRepBody h₁ (cell A₁ i₁ r) (pairT x₁ (pairT E₁ (pairT r j₁)))).eqSymm
    exact rationalEq_of_eq (htL.eqTrans (hHomo.eqTrans (hInner.eqTrans htRow.eqSymm)))
  have hR : Γ ⊢[PRAAx] termwiseEq (columnSumBody triBody) matMulRegRepLeftBody h (pairT h data) xRight := by
    refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let E₁ := Syn.shift E; let m₁ := Syn.shift m; let h₁ := Syn.shift h
    let x₁ := Syn.shift x; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let data₁ := Syn.shift data
    let Δ := lt k h₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ m₁ := (Order.shift_lt hi).wk
    have hj₁ : Δ ⊢[PRAAx] lt j₁ h₁ := (Order.shift_lt hj).wk
    have hsP : Syn.shift (pairT h data) = pairT h₁ data₁ := by
      simp only [h₁, data₁, Syn.shift, subst_pairT]
    have hsR : Syn.shift xRight = pairT x₁ (pairT A₁ (pairT E₁ (pairT m₁ (pairT h₁ (pairT i₁ j₁))))) := by
      simp only [xRight, x₁, A₁, E₁, m₁, h₁, i₁, j₁, Syn.shift, subst_pairT]
    rw [hsP, hsR, term, term]
    have htCol := column_sum_at (Γ := Δ) triBody k h₁ data₁
    have hInner : Δ ⊢[PRAAx] column triBody k h₁ data₁ ≐
        scaledSum matMulSumBody h₁ (cell x₁ k zero) (pairT A₁ (pairT (entry E₁ k) (pairT i₁ j₁))) := by
      refine sum_ext (columnBody triBody) (scaledBody matMulSumBody) h₁ _ _ (.allI (.impI ?_))
      let r : PTm (n + 2) := var 0
      let k₂ := Syn.shift k; let A₂ := Syn.shift A₁; let x₂ := Syn.shift x₁; let E₂ := Syn.shift E₁
      let m₂ := Syn.shift m₁; let h₂ := Syn.shift h₁; let i₂ := Syn.shift i₁; let j₂ := Syn.shift j₁
      let data₂ := Syn.shift data₁
      let Δ' := lt r h₂ :: Δ.map Fm.shift
      have hs1 : Syn.shift (pairT k data₁) = pairT k₂ data₂ := by
        simp only [k₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT A₂ (pairT x₂ (pairT E₂ (pairT m₂ (pairT h₂ (pairT i₂ j₂))))) := by
        simp only [data₂, data₁, data, A₂, A₁, x₂, x₁, E₂, E₁, m₂, m₁, h₂, h₁, i₂, i₁, j₂, j₁,
          Syn.shift, subst_pairT]
      have hs2 : Syn.shift (pairT (cell x₁ k zero) (pairT A₁ (pairT (entry E₁ k) (pairT i₁ j₁)))) =
          pairT (cell x₂ k₂ zero) (pairT A₂ (pairT (entry E₂ k₂) (pairT i₂ j₂))) := by
        simp only [x₂, k₂, A₂, E₂, i₂, j₂, Syn.shift, subst_pairT, subst_cell, subst_entry, PTm.subst_zero]
      rw [hs1, hs2, term, term]
      have hS1 : Δ' ⊢[PRAAx] inst2 (columnBody triBody) r (pairT k₂ data₂) ≐
          multiply (cell A₂ i₂ r) (multiply (cell x₂ k₂ zero) (cell (entry E₂ k₂) r j₂)) := by
        refine (column_entry (Γ := Δ') triBody r k₂ data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
          PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have pA := fst_pair (Γ := Δ') A₂ (pairT x₂ (pairT E₂ (pairT m₂ (pairT h₂ (pairT i₂ j₂)))))
        have p1 := snd_pair (Γ := Δ') A₂ (pairT x₂ (pairT E₂ (pairT m₂ (pairT h₂ (pairT i₂ j₂)))))
        have px := (congrFst p1).eqTrans (fst_pair x₂ _)
        have p2 := (congrSnd p1).eqTrans (snd_pair x₂ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₂ _)
        have p3 := (congrSnd p2).eqTrans (snd_pair E₂ _)
        have p4 := (congrSnd p3).eqTrans (snd_pair m₂ _)
        have p5 := (congrSnd p4).eqTrans (snd_pair h₂ _)
        have pi := (congrFst p5).eqTrans (fst_pair i₂ j₂)
        have pj := (congrSnd p5).eqTrans (snd_pair i₂ j₂)
        exact multiply_congr (cell_congr pA pi (.eqRefl r))
          (multiply_congr (cell_congr px (.eqRefl k₂) (.eqRefl zero))
            (cell_congr (entry_congr pE (.eqRefl k₂)) (.eqRefl r) pj))
      have hSwap := mul_middle_swap (Γ := Δ') (cell A₂ i₂ r) (cell x₂ k₂ zero) (cell (entry E₂ k₂) r j₂)
      have hS2 := (scaled_term (Γ := Δ') matMulSumBody r (cell x₂ k₂ zero)
        (pairT A₂ (pairT (entry E₂ k₂) (pairT i₂ j₂)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_matMulSumBody A₂ (entry E₂ k₂) i₂ j₂ r))
      exact rationalEq_trans (rationalEq_of_eq hS1) (rationalEq_trans hSwap (rationalEq_of_eq hS2.eqSymm))
    have hHomo := sum_homogeneous (Γ := Δ) matMulSumBody h₁ (cell x₁ k zero) (pairT A₁ (pairT (entry E₁ k) (pairT i₁ j₁)))
    have hMat := rationalEq_symm (matMul_cell_eq_ratSum A₁ (entry E₁ k) m₁ h₁ h₁ i₁ j₁ hi₁ hj₁)
    have hEqR := inst2_matMulRegRepLeftBody (Γ := Δ) x₁ A₁ E₁ m₁ h₁ i₁ j₁ k
    exact rationalEq_trans (rationalEq_of_eq (htCol.eqTrans (hInner.eqTrans hHomo)))
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hMat)
        (rationalEq_of_eq hEqR.eqSymm))
  exact rationalEq_trans h1
    (rationalEq_of_eq ((sum_ext matMulSumBody (rowSumBody triBody) h xLeft (pairT h data) hL).eqTrans
      ((RationalFiniteFubini.fubini triBody h h data).eqTrans
        (sum_ext (columnSumBody triBody) matMulRegRepLeftBody h (pairT h data) xRight hR))))

/-- Canonical sum body for `(L(x) · B)_{i, j} = ∑_{k<h} x_k · (E_k · B)_{i, j}`. -/
def matMulRegRepRightBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (var 0) zero)
    (cell (matMul (entry (fstT (sndT (sndT (var 1)))) (var 0)) (fstT (sndT (var 1)))
      (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (sndT (var 1)))))
      (fstT (sndT (sndT (sndT (sndT (var 1)))))))
      (fstT (sndT (sndT (sndT (sndT (sndT (var 1)))))))
      (sndT (sndT (sndT (sndT (sndT (sndT (var 1))))))))

theorem inst2_matMulRegRepRightBody (x B E h n_ i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 matMulRegRepRightBody k
        (pairT x (pairT B (pairT E (pairT h (pairT n_ (pairT i j)))))) ≐
      multiply (cell x k zero) (cell (matMul (entry E k) B h h n_) i j) := by
  simp only [matMulRegRepRightBody, inst2, subst_multiply, subst_cell, subst_matMul, subst_entry,
    subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have px := fst_pair (Γ := Γ) x (pairT B (pairT E (pairT h (pairT n_ (pairT i j)))))
  have p1 := snd_pair (Γ := Γ) x (pairT B (pairT E (pairT h (pairT n_ (pairT i j)))))
  have pB := (congrFst p1).eqTrans (fst_pair B (pairT E (pairT h (pairT n_ (pairT i j)))))
  have p2 := (congrSnd p1).eqTrans (snd_pair B (pairT E (pairT h (pairT n_ (pairT i j)))))
  have pE := (congrFst p2).eqTrans (fst_pair E (pairT h (pairT n_ (pairT i j))))
  have p3 := (congrSnd p2).eqTrans (snd_pair E (pairT h (pairT n_ (pairT i j))))
  have ph := (congrFst p3).eqTrans (fst_pair h (pairT n_ (pairT i j)))
  have p4 := (congrSnd p3).eqTrans (snd_pair h (pairT n_ (pairT i j)))
  have pn := (congrFst p4).eqTrans (fst_pair n_ (pairT i j))
  have p5 := (congrSnd p4).eqTrans (snd_pair n_ (pairT i j))
  have pi := (congrFst p5).eqTrans (fst_pair i j)
  have pj := (congrSnd p5).eqTrans (snd_pair i j)
  exact multiply_congr (cell_congr px (.eqRefl k) (.eqRefl zero))
    (cell_congr (matMul_congr (entry_congr pE (.eqRefl k)) pB ph ph pn) pi pj)

/-- `(L(x) · B)_{i, j} = ∑_{k<h} x_{k,0} · (E_k · B)_{i, j}` for `i < h`, `j < n_`. -/
theorem matMul_regRep_right_at (B E h n_ x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j n_) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (regRep E h x) B h h n_) i j)
      (RationalFiniteSum.sum matMulRegRepRightBody h (pairT x (pairT B (pairT E (pairT h (pairT n_ (pairT i j))))))) := by
  let data := pairT B (pairT x (pairT E (pairT h (pairT n_ (pairT i j)))))
  let xLeft := pairT (regRep E h x) (pairT B (pairT i j))
  let xRight := pairT x (pairT B (pairT E (pairT h (pairT n_ (pairT i j)))))
  let triBody : PTm 3 :=
    multiply (cell (fstT (var 2)) (var 0) (sndT (sndT (sndT (sndT (sndT (sndT (var 2))))))))
      (multiply (cell (fstT (sndT (var 2))) (var 1) zero)
        (cell (entry (fstT (sndT (sndT (var 2)))) (var 1))
          (fstT (sndT (sndT (sndT (sndT (sndT (var 2))))))) (var 0)))
  have h1 := matMul_cell_eq_ratSum (regRep E h x) B h h n_ i j hi hj
  have hL : Γ ⊢[PRAAx] termwiseEq matMulSumBody (rowSumBody triBody) h xLeft (pairT h data) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 1) := var 0
    let B₁ := Syn.shift B; let E₁ := Syn.shift E; let h₁ := Syn.shift h; let n₁ := Syn.shift n_
    let x₁ := Syn.shift x; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let data₁ := Syn.shift data
    let Δ := lt r h₁ :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] lt r h₁ := Prf.hyp0
    have hi₁ : Δ ⊢[PRAAx] lt i₁ h₁ := (Order.shift_lt hi).wk
    have hsL : Syn.shift xLeft = pairT (regRep E₁ h₁ x₁) (pairT B₁ (pairT i₁ j₁)) := by
      simp only [xLeft, B₁, E₁, h₁, x₁, i₁, j₁, Syn.shift, subst_pairT, subst_regRep]
    have hsP : Syn.shift (pairT h data) = pairT h₁ data₁ := by
      simp only [h₁, data₁, Syn.shift, subst_pairT]
    rw [hsL, hsP, term, term]
    have htL := (inst2_matMulSumBody (Γ := Δ) (regRep E₁ h₁ x₁) B₁ i₁ j₁ r).eqTrans
      ((multiply_congr (regRep_at E₁ h₁ x₁ i₁ r hi₁ hr) (.eqRefl _)).eqTrans
        (multiply_commutative _ (cell B₁ r j₁)))
    have htRow := row_sum_at (Γ := Δ) triBody r h₁ data₁
    have hInner : Δ ⊢[PRAAx] scaledSum regRepBody h₁ (cell B₁ r j₁) (pairT x₁ (pairT E₁ (pairT i₁ r))) ≐
        row triBody r h₁ data₁ := by
      refine sum_ext (scaledBody regRepBody) (rowBody triBody) h₁ _ _ (.allI (.impI ?_))
      let k : PTm (n + 2) := var 0
      let r₂ := Syn.shift r; let B₂ := Syn.shift B₁; let x₂ := Syn.shift x₁; let E₂ := Syn.shift E₁
      let h₂ := Syn.shift h₁; let n₂ := Syn.shift n₁; let i₂ := Syn.shift i₁; let j₂ := Syn.shift j₁
      let data₂ := Syn.shift data₁
      let Δ' := lt k h₂ :: Δ.map Fm.shift
      have hs1 : Syn.shift (pairT (cell B₁ r j₁) (pairT x₁ (pairT E₁ (pairT i₁ r)))) =
          pairT (cell B₂ r₂ j₂) (pairT x₂ (pairT E₂ (pairT i₂ r₂))) := by
        simp only [B₂, r₂, j₂, x₂, E₂, i₂, Syn.shift, subst_pairT, subst_cell]
      have hs2 : Syn.shift (pairT r data₁) = pairT r₂ data₂ := by
        simp only [r₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT B₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT n₂ (pairT i₂ j₂))))) := by
        simp only [data₂, data₁, data, B₂, B₁, x₂, x₁, E₂, E₁, h₂, h₁, n₂, n₁, i₂, i₁, j₂, j₁,
          Syn.shift, subst_pairT]
      rw [hs1, hs2, term, term]
      have hS1 := (scaled_term (Γ := Δ') regRepBody k (cell B₂ r₂ j₂)
        (pairT x₂ (pairT E₂ (pairT i₂ r₂)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_regRepBody x₂ E₂ i₂ r₂ k))
      have hS2 : Δ' ⊢[PRAAx] inst2 (rowBody triBody) k (pairT r₂ data₂) ≐
          multiply (cell B₂ r₂ j₂) (multiply (cell x₂ k zero) (cell (entry E₂ k) i₂ r₂)) := by
        refine (row_entry (Γ := Δ') triBody r₂ k data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
          PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have pB := fst_pair (Γ := Δ') B₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT n₂ (pairT i₂ j₂)))))
        have p1 := snd_pair (Γ := Δ') B₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT n₂ (pairT i₂ j₂)))))
        have px := (congrFst p1).eqTrans (fst_pair x₂ _)
        have p2 := (congrSnd p1).eqTrans (snd_pair x₂ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₂ _)
        have p3 := (congrSnd p2).eqTrans (snd_pair E₂ _)
        have p4 := (congrSnd p3).eqTrans (snd_pair h₂ _)
        have p5 := (congrSnd p4).eqTrans (snd_pair n₂ _)
        have pi := (congrFst p5).eqTrans (fst_pair i₂ j₂)
        have pj := (congrSnd p5).eqTrans (snd_pair i₂ j₂)
        exact multiply_congr (cell_congr pB (.eqRefl r₂) pj)
          (multiply_congr (cell_congr px (.eqRefl k) (.eqRefl zero))
            (cell_congr (entry_congr pE (.eqRefl k)) pi (.eqRefl r₂)))
      exact rationalEq_of_eq (hS1.eqTrans hS2.eqSymm)
    have hHomo := (sum_homogeneous (Γ := Δ) regRepBody h₁ (cell B₁ r j₁) (pairT x₁ (pairT E₁ (pairT i₁ r)))).eqSymm
    exact rationalEq_of_eq (htL.eqTrans (hHomo.eqTrans (hInner.eqTrans htRow.eqSymm)))
  have hR : Γ ⊢[PRAAx] termwiseEq (columnSumBody triBody) matMulRegRepRightBody h (pairT h data) xRight := by
    refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let B₁ := Syn.shift B; let E₁ := Syn.shift E; let h₁ := Syn.shift h; let n₁ := Syn.shift n_
    let x₁ := Syn.shift x; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let data₁ := Syn.shift data
    let Δ := lt k h₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ h₁ := (Order.shift_lt hi).wk
    have hj₁ : Δ ⊢[PRAAx] lt j₁ n₁ := (Order.shift_lt hj).wk
    have hsP : Syn.shift (pairT h data) = pairT h₁ data₁ := by
      simp only [h₁, data₁, Syn.shift, subst_pairT]
    have hsR : Syn.shift xRight = pairT x₁ (pairT B₁ (pairT E₁ (pairT h₁ (pairT n₁ (pairT i₁ j₁))))) := by
      simp only [xRight, x₁, B₁, E₁, h₁, n₁, i₁, j₁, Syn.shift, subst_pairT]
    rw [hsP, hsR, term, term]
    have htCol := column_sum_at (Γ := Δ) triBody k h₁ data₁
    have hInner : Δ ⊢[PRAAx] column triBody k h₁ data₁ ≐
        scaledSum matMulSumBody h₁ (cell x₁ k zero) (pairT (entry E₁ k) (pairT B₁ (pairT i₁ j₁))) := by
      refine sum_ext (columnBody triBody) (scaledBody matMulSumBody) h₁ _ _ (.allI (.impI ?_))
      let r : PTm (n + 2) := var 0
      let k₂ := Syn.shift k; let B₂ := Syn.shift B₁; let x₂ := Syn.shift x₁; let E₂ := Syn.shift E₁
      let h₂ := Syn.shift h₁; let n₂ := Syn.shift n₁; let i₂ := Syn.shift i₁; let j₂ := Syn.shift j₁
      let data₂ := Syn.shift data₁
      let Δ' := lt r h₂ :: Δ.map Fm.shift
      have hs1 : Syn.shift (pairT k data₁) = pairT k₂ data₂ := by
        simp only [k₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT B₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT n₂ (pairT i₂ j₂))))) := by
        simp only [data₂, data₁, data, B₂, B₁, x₂, x₁, E₂, E₁, h₂, h₁, n₂, n₁, i₂, i₁, j₂, j₁,
          Syn.shift, subst_pairT]
      have hs2 : Syn.shift (pairT (cell x₁ k zero) (pairT (entry E₁ k) (pairT B₁ (pairT i₁ j₁)))) =
          pairT (cell x₂ k₂ zero) (pairT (entry E₂ k₂) (pairT B₂ (pairT i₂ j₂))) := by
        simp only [x₂, k₂, E₂, B₂, i₂, j₂, Syn.shift, subst_pairT, subst_cell, subst_entry, PTm.subst_zero]
      rw [hs1, hs2, term, term]
      have hS1 : Δ' ⊢[PRAAx] inst2 (columnBody triBody) r (pairT k₂ data₂) ≐
          multiply (cell B₂ r j₂) (multiply (cell x₂ k₂ zero) (cell (entry E₂ k₂) i₂ r)) := by
        refine (column_entry (Γ := Δ') triBody r k₂ data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
          PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have pB := fst_pair (Γ := Δ') B₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT n₂ (pairT i₂ j₂)))))
        have p1 := snd_pair (Γ := Δ') B₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT n₂ (pairT i₂ j₂)))))
        have px := (congrFst p1).eqTrans (fst_pair x₂ _)
        have p2 := (congrSnd p1).eqTrans (snd_pair x₂ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₂ _)
        have p3 := (congrSnd p2).eqTrans (snd_pair E₂ _)
        have p4 := (congrSnd p3).eqTrans (snd_pair h₂ _)
        have p5 := (congrSnd p4).eqTrans (snd_pair n₂ _)
        have pi := (congrFst p5).eqTrans (fst_pair i₂ j₂)
        have pj := (congrSnd p5).eqTrans (snd_pair i₂ j₂)
        exact multiply_congr (cell_congr pB (.eqRefl r) pj)
          (multiply_congr (cell_congr px (.eqRefl k₂) (.eqRefl zero))
            (cell_congr (entry_congr pE (.eqRefl k₂)) pi (.eqRefl r)))
      have hSwap := mul_middle_swap (Γ := Δ') (cell B₂ r j₂) (cell x₂ k₂ zero) (cell (entry E₂ k₂) i₂ r)
      have hComm := multiply_congr (.eqRefl (cell x₂ k₂ zero))
        (multiply_commutative (Γ := Δ') (cell B₂ r j₂) (cell (entry E₂ k₂) i₂ r))
      have hS2 := (scaled_term (Γ := Δ') matMulSumBody r (cell x₂ k₂ zero)
        (pairT (entry E₂ k₂) (pairT B₂ (pairT i₂ j₂)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_matMulSumBody (entry E₂ k₂) B₂ i₂ j₂ r))
      exact rationalEq_trans (rationalEq_of_eq hS1)
        (rationalEq_trans hSwap (rationalEq_of_eq (hComm.eqTrans hS2.eqSymm)))
    have hHomo := sum_homogeneous (Γ := Δ) matMulSumBody h₁ (cell x₁ k zero) (pairT (entry E₁ k) (pairT B₁ (pairT i₁ j₁)))
    have hMat := rationalEq_symm (matMul_cell_eq_ratSum (entry E₁ k) B₁ h₁ h₁ n₁ i₁ j₁ hi₁ hj₁)
    have hEqR := inst2_matMulRegRepRightBody (Γ := Δ) x₁ B₁ E₁ h₁ n₁ i₁ j₁ k
    exact rationalEq_trans (rationalEq_of_eq (htCol.eqTrans (hInner.eqTrans hHomo)))
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hMat)
        (rationalEq_of_eq hEqR.eqSymm))
  exact rationalEq_trans h1
    (rationalEq_of_eq ((sum_ext matMulSumBody (rowSumBody triBody) h xLeft (pairT h data) hL).eqTrans
      ((RationalFiniteFubini.fubini triBody h h data).eqTrans
        (sum_ext (columnSumBody triBody) matMulRegRepRightBody h (pairT h data) xRight hR))))

/-- Canonical sum body for `(L(A · x))_{i, j} = ∑_{k<h} x_k · L(col_k A)_{i, j}`. -/
def regRepMatMulColBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (var 0) zero)
    (cell (regRep (fstT (sndT (sndT (var 1)))) (fstT (sndT (sndT (sndT (var 1)))))
        (colOfMat (fstT (sndT (var 1))) (var 0) (fstT (sndT (sndT (sndT (var 1)))))))
      (fstT (sndT (sndT (sndT (sndT (var 1))))))
      (sndT (sndT (sndT (sndT (sndT (var 1)))))))

theorem inst2_regRepMatMulColBody (x A E h i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 regRepMatMulColBody k (pairT x (pairT A (pairT E (pairT h (pairT i j))))) ≐
      multiply (cell x k zero) (cell (regRep E h (colOfMat A k h)) i j) := by
  simp only [regRepMatMulColBody, inst2, subst_multiply, subst_cell, subst_regRep, subst_colOfMat,
    subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have px := fst_pair (Γ := Γ) x (pairT A (pairT E (pairT h (pairT i j))))
  have p1 := snd_pair (Γ := Γ) x (pairT A (pairT E (pairT h (pairT i j))))
  have pA := (congrFst p1).eqTrans (fst_pair A (pairT E (pairT h (pairT i j))))
  have p2 := (congrSnd p1).eqTrans (snd_pair A (pairT E (pairT h (pairT i j))))
  have pE := (congrFst p2).eqTrans (fst_pair E (pairT h (pairT i j)))
  have p3 := (congrSnd p2).eqTrans (snd_pair E (pairT h (pairT i j)))
  have ph := (congrFst p3).eqTrans (fst_pair h (pairT i j))
  have p4 := (congrSnd p3).eqTrans (snd_pair h (pairT i j))
  have pi := (congrFst p4).eqTrans (fst_pair i j)
  have pj := (congrSnd p4).eqTrans (snd_pair i j)
  exact multiply_congr (cell_congr px (.eqRefl k) (.eqRefl zero))
    (cell_congr (regRep_congr pE ph (colOfMat_congr pA (.eqRefl k) ph)) pi pj)

/-- `(L(A · x))_{i, j} = ∑_{k<h} x_{k,0} · L(col_k A)_{i, j}` for `i, j < h`. -/
theorem regRep_matMul_col_at (A E h x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (regRep E h (matMul A x h h one)) i j)
      (RationalFiniteSum.sum regRepMatMulColBody h (pairT x (pairT A (pairT E (pairT h (pairT i j)))))) := by
  let data := pairT A (pairT x (pairT E (pairT h (pairT i j))))
  let xLeft := pairT (matMul A x h h one) (pairT E (pairT i j))
  let xRight := pairT x (pairT A (pairT E (pairT h (pairT i j))))
  let triBody : PTm 3 :=
    multiply (cell (entry (fstT (sndT (sndT (var 2)))) (var 0))
        (fstT (sndT (sndT (sndT (sndT (var 2)))))) (sndT (sndT (sndT (sndT (sndT (var 2)))))))
      (multiply (cell (fstT (var 2)) (var 0) (var 1)) (cell (fstT (sndT (var 2))) (var 1) zero))
  have h1 := rationalEq_of_eq (regRep_at E h (matMul A x h h one) i j hi hj)
  have hL : Γ ⊢[PRAAx] termwiseEq regRepBody (rowSumBody triBody) h xLeft (pairT h data) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let E₁ := Syn.shift E; let h₁ := Syn.shift h
    let x₁ := Syn.shift x; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let data₁ := Syn.shift data
    let Δ := lt r h₁ :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] lt r h₁ := Prf.hyp0
    have hsL : Syn.shift xLeft = pairT (matMul A₁ x₁ h₁ h₁ one) (pairT E₁ (pairT i₁ j₁)) := by
      simp only [xLeft, A₁, x₁, E₁, h₁, i₁, j₁, one, Syn.shift, subst_pairT, subst_matMul,
        PTm.subst_succ, PTm.subst_zero]
    have hsP : Syn.shift (pairT h data) = pairT h₁ data₁ := by
      simp only [h₁, data₁, Syn.shift, subst_pairT]
    rw [hsL, hsP, term, term]
    have hMat := rationalEq_multiply_congr
      (rationalEq_refl (cell (entry E₁ r) i₁ j₁))
      (matMul_cell_eq_ratSum A₁ x₁ h₁ h₁ one r zero hr (zero_lt_one (Γ := Δ)))
    have htL := (inst2_regRepBody (Γ := Δ) (matMul A₁ x₁ h₁ h₁ one) E₁ i₁ j₁ r).eqTrans
      (multiply_commutative _ _)
    have htRow := row_sum_at (Γ := Δ) triBody r h₁ data₁
    have hInner : Δ ⊢[PRAAx]
        scaledSum matMulSumBody h₁ (cell (entry E₁ r) i₁ j₁) (pairT A₁ (pairT x₁ (pairT r zero))) ≐
        row triBody r h₁ data₁ := by
      refine sum_ext (scaledBody matMulSumBody) (rowBody triBody) h₁ _ _ (.allI (.impI ?_))
      let k : PTm (n + 2) := var 0
      let r₂ := Syn.shift r; let A₂ := Syn.shift A₁; let x₂ := Syn.shift x₁; let E₂ := Syn.shift E₁
      let h₂ := Syn.shift h₁; let i₂ := Syn.shift i₁; let j₂ := Syn.shift j₁
      let data₂ := Syn.shift data₁
      let Δ' := lt k h₂ :: Δ.map Fm.shift
      have hs1 : Syn.shift (pairT (cell (entry E₁ r) i₁ j₁) (pairT A₁ (pairT x₁ (pairT r zero)))) =
          pairT (cell (entry E₂ r₂) i₂ j₂) (pairT A₂ (pairT x₂ (pairT r₂ zero))) := by
        simp only [E₂, r₂, i₂, j₂, A₂, x₂, Syn.shift, subst_pairT, subst_cell, subst_entry, PTm.subst_zero]
      have hs2 : Syn.shift (pairT r data₁) = pairT r₂ data₂ := by
        simp only [r₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT A₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT i₂ j₂)))) := by
        simp only [data₂, data₁, data, A₂, A₁, x₂, x₁, E₂, E₁, h₂, h₁, i₂, i₁, j₂, j₁,
          Syn.shift, subst_pairT]
      rw [hs1, hs2, term, term]
      have hS1 := (scaled_term (Γ := Δ') matMulSumBody k (cell (entry E₂ r₂) i₂ j₂)
        (pairT A₂ (pairT x₂ (pairT r₂ zero)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_matMulSumBody A₂ x₂ r₂ zero k))
      have hS2 : Δ' ⊢[PRAAx] inst2 (rowBody triBody) k (pairT r₂ data₂) ≐
          multiply (cell (entry E₂ r₂) i₂ j₂) (multiply (cell A₂ r₂ k) (cell x₂ k zero)) := by
        refine (row_entry (Γ := Δ') triBody r₂ k data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
          PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have pA := fst_pair (Γ := Δ') A₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT i₂ j₂))))
        have p1 := snd_pair (Γ := Δ') A₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT i₂ j₂))))
        have px := (congrFst p1).eqTrans (fst_pair x₂ _)
        have p2 := (congrSnd p1).eqTrans (snd_pair x₂ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₂ _)
        have p3 := (congrSnd p2).eqTrans (snd_pair E₂ _)
        have p4 := (congrSnd p3).eqTrans (snd_pair h₂ _)
        have pi := (congrFst p4).eqTrans (fst_pair i₂ j₂)
        have pj := (congrSnd p4).eqTrans (snd_pair i₂ j₂)
        exact multiply_congr (cell_congr (entry_congr pE (.eqRefl r₂)) pi pj)
          (multiply_congr (cell_congr pA (.eqRefl r₂) (.eqRefl k))
            (cell_congr px (.eqRefl k) (.eqRefl zero)))
      exact rationalEq_of_eq (hS1.eqTrans hS2.eqSymm)
    have hHomo := (sum_homogeneous (Γ := Δ) matMulSumBody h₁ (cell (entry E₁ r) i₁ j₁) (pairT A₁ (pairT x₁ (pairT r zero)))).eqSymm
    exact rationalEq_trans (rationalEq_of_eq htL)
      (rationalEq_trans hMat (rationalEq_of_eq (hHomo.eqTrans (hInner.eqTrans htRow.eqSymm))))
  have hR : Γ ⊢[PRAAx] termwiseEq (columnSumBody triBody) regRepMatMulColBody h (pairT h data) xRight := by
    refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let E₁ := Syn.shift E; let h₁ := Syn.shift h
    let x₁ := Syn.shift x; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let data₁ := Syn.shift data
    let Δ := lt k h₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ h₁ := (Order.shift_lt hi).wk
    have hj₁ : Δ ⊢[PRAAx] lt j₁ h₁ := (Order.shift_lt hj).wk
    have hsP : Syn.shift (pairT h data) = pairT h₁ data₁ := by
      simp only [h₁, data₁, Syn.shift, subst_pairT]
    have hsR : Syn.shift xRight = pairT x₁ (pairT A₁ (pairT E₁ (pairT h₁ (pairT i₁ j₁)))) := by
      simp only [xRight, x₁, A₁, E₁, h₁, i₁, j₁, Syn.shift, subst_pairT]
    rw [hsP, hsR, term, term]
    have htCol := column_sum_at (Γ := Δ) triBody k h₁ data₁
    have hInner : Δ ⊢[PRAAx] column triBody k h₁ data₁ ≐
        scaledSum regRepBody h₁ (cell x₁ k zero) (pairT (colOfMat A₁ k h₁) (pairT E₁ (pairT i₁ j₁))) := by
      refine sum_ext (columnBody triBody) (scaledBody regRepBody) h₁ _ _ (.allI (.impI ?_))
      let r : PTm (n + 2) := var 0
      let k₂ := Syn.shift k; let A₂ := Syn.shift A₁; let x₂ := Syn.shift x₁; let E₂ := Syn.shift E₁
      let h₂ := Syn.shift h₁; let i₂ := Syn.shift i₁; let j₂ := Syn.shift j₁
      let data₂ := Syn.shift data₁
      let Δ' := lt r h₂ :: Δ.map Fm.shift
      have hr : Δ' ⊢[PRAAx] lt r h₂ := Prf.hyp0
      have hs1 : Syn.shift (pairT k data₁) = pairT k₂ data₂ := by
        simp only [k₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT A₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT i₂ j₂)))) := by
        simp only [data₂, data₁, data, A₂, A₁, x₂, x₁, E₂, E₁, h₂, h₁, i₂, i₁, j₂, j₁,
          Syn.shift, subst_pairT]
      have hs2 : Syn.shift (pairT (cell x₁ k zero) (pairT (colOfMat A₁ k h₁) (pairT E₁ (pairT i₁ j₁)))) =
          pairT (cell x₂ k₂ zero) (pairT (colOfMat A₂ k₂ h₂) (pairT E₂ (pairT i₂ j₂))) := by
        simp only [x₂, k₂, A₂, h₂, E₂, i₂, j₂, Syn.shift, subst_pairT, subst_cell, subst_colOfMat, PTm.subst_zero]
      rw [hs1, hs2, term, term]
      have hS1 : Δ' ⊢[PRAAx] inst2 (columnBody triBody) r (pairT k₂ data₂) ≐
          multiply (cell (entry E₂ r) i₂ j₂) (multiply (cell A₂ r k₂) (cell x₂ k₂ zero)) := by
        refine (column_entry (Γ := Δ') triBody r k₂ data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
          PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have pA := fst_pair (Γ := Δ') A₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT i₂ j₂))))
        have p1 := snd_pair (Γ := Δ') A₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT i₂ j₂))))
        have px := (congrFst p1).eqTrans (fst_pair x₂ _)
        have p2 := (congrSnd p1).eqTrans (snd_pair x₂ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₂ _)
        have p3 := (congrSnd p2).eqTrans (snd_pair E₂ _)
        have p4 := (congrSnd p3).eqTrans (snd_pair h₂ _)
        have pi := (congrFst p4).eqTrans (fst_pair i₂ j₂)
        have pj := (congrSnd p4).eqTrans (snd_pair i₂ j₂)
        exact multiply_congr (cell_congr (entry_congr pE (.eqRefl r)) pi pj)
          (multiply_congr (cell_congr pA (.eqRefl r) (.eqRefl k₂))
            (cell_congr px (.eqRefl k₂) (.eqRefl zero)))
      have hS1' := hS1.eqTrans
        (multiply_congr (.eqRefl _) (multiply_commutative (cell A₂ r k₂) (cell x₂ k₂ zero)))
      have hSwap := mul_middle_swap (Γ := Δ') (cell (entry E₂ r) i₂ j₂) (cell x₂ k₂ zero) (cell A₂ r k₂)
      have hComm := multiply_congr (.eqRefl (cell x₂ k₂ zero))
        (multiply_commutative (Γ := Δ') (cell (entry E₂ r) i₂ j₂) (cell A₂ r k₂))
      have hColAt := (colOfMat_at (Γ := Δ') A₂ k₂ h₂ r hr).eqSymm
      have hS2 := (scaled_term (Γ := Δ') regRepBody r (cell x₂ k₂ zero)
        (pairT (colOfMat A₂ k₂ h₂) (pairT E₂ (pairT i₂ j₂)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_regRepBody (colOfMat A₂ k₂ h₂) E₂ i₂ j₂ r))
      exact rationalEq_trans (rationalEq_of_eq hS1')
        (rationalEq_trans hSwap (rationalEq_of_eq (hComm.eqTrans
          ((multiply_congr (.eqRefl _) (multiply_congr hColAt (.eqRefl _))).eqTrans hS2.eqSymm))))
    have hHomo := sum_homogeneous (Γ := Δ) regRepBody h₁ (cell x₁ k zero) (pairT (colOfMat A₁ k h₁) (pairT E₁ (pairT i₁ j₁)))
    have hReg := (regRep_at (Γ := Δ) E₁ h₁ (colOfMat A₁ k h₁) i₁ j₁ hi₁ hj₁).eqSymm
    have hEqR := inst2_regRepMatMulColBody (Γ := Δ) x₁ A₁ E₁ h₁ i₁ j₁ k
    exact rationalEq_of_eq (htCol.eqTrans (hInner.eqTrans
      (hHomo.eqTrans ((multiply_congr (.eqRefl _) hReg).eqTrans hEqR.eqSymm))))
  exact rationalEq_trans h1
    (rationalEq_of_eq ((sum_ext regRepBody (rowSumBody triBody) h xLeft (pairT h data) hL).eqTrans
      ((RationalFiniteFubini.fubini triBody h h data).eqTrans
        (sum_ext (columnSumBody triBody) regRepMatMulColBody h (pairT h data) xRight hR))))

/-- Canonical sum body for `tr(M · L(x)) = ∑_{k<h} x_k · tr(M · E_k)`. -/
def matTraceMulRegRepBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (var 0) zero)
    (matTrace (matMul (fstT (sndT (var 1))) (entry (fstT (sndT (sndT (var 1)))) (var 0))
      (sndT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))))
      (sndT (sndT (sndT (var 1)))))

theorem inst2_matTraceMulRegRepBody (x M E h k : PTm n) :
    Γ ⊢[PRAAx] inst2 matTraceMulRegRepBody k (pairT x (pairT M (pairT E h))) ≐
      multiply (cell x k zero) (matTrace (matMul M (entry E k) h h h) h) := by
  simp only [matTraceMulRegRepBody, inst2, subst_multiply, subst_cell, subst_matTrace, subst_matMul,
    subst_entry, subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have px := fst_pair (Γ := Γ) x (pairT M (pairT E h))
  have p1 := snd_pair (Γ := Γ) x (pairT M (pairT E h))
  have pM := (congrFst p1).eqTrans (fst_pair M (pairT E h))
  have p2 := (congrSnd p1).eqTrans (snd_pair M (pairT E h))
  have pE := (congrFst p2).eqTrans (fst_pair E h)
  have ph := (congrSnd p2).eqTrans (snd_pair E h)
  exact multiply_congr (cell_congr px (.eqRefl k) (.eqRefl zero))
    (matTrace_congr (matMul_congr pM (entry_congr pE (.eqRefl k)) ph ph ph) ph)

/-- `tr(M · L(x)) = ∑_{k<h} x_{k,0} · tr(M · E_k)`. -/
theorem matTrace_mul_regRep (M E h x : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul M (regRep E h x) h h h) h ≐
      RationalFiniteSum.sum matTraceMulRegRepBody h (pairT x (pairT M (pairT E h))) := by
  let data := pairT M (pairT x (pairT E h))
  let triBody : PTm 3 :=
    multiply (cell (fstT (sndT (var 2))) (var 1) zero)
      (cell (matMul (fstT (var 2)) (entry (fstT (sndT (sndT (var 2)))) (var 1))
        (sndT (sndT (sndT (var 2)))) (sndT (sndT (sndT (var 2)))) (sndT (sndT (sndT (var 2)))))
        (var 0) (var 0))
  let xRight := pairT x (pairT M (pairT E h))
  have hL : Γ ⊢[PRAAx] termwiseEq RationalMatrixTraceAndProjectors.diagSumBody (rowSumBody triBody)
      h (matMul M (regRep E h x) h h h) (pairT h data) := by
    refine .allI (.impI ?_)
    let i : PTm (n + 1) := var 0
    let M₁ := Syn.shift M; let E₁ := Syn.shift E; let h₁ := Syn.shift h; let x₁ := Syn.shift x
    let data₁ := Syn.shift data
    let Δ := lt i h₁ :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i h₁ := Prf.hyp0
    have hs1 : Syn.shift (matMul M (regRep E h x) h h h) = matMul M₁ (regRep E₁ h₁ x₁) h₁ h₁ h₁ := by
      simp only [M₁, E₁, h₁, x₁, Syn.shift, subst_matMul, subst_regRep]
    have hsP : Syn.shift (pairT h data) = pairT h₁ data₁ := by
      simp only [h₁, data₁, Syn.shift, subst_pairT]
    rw [hs1, hsP, term, term, RationalMatrixTraceAndProjectors.inst2_diagSumBody]
    have hMat := matMul_regRep_left_at (Γ := Δ) M₁ E₁ h₁ h₁ x₁ i i hi hi
    have hInner : Δ ⊢[PRAAx] RationalFiniteSum.sum matMulRegRepLeftBody h₁
        (pairT x₁ (pairT M₁ (pairT E₁ (pairT h₁ (pairT h₁ (pairT i i)))))) ≐ row triBody i h₁ data₁ := by
      refine sum_ext matMulRegRepLeftBody (rowBody triBody) h₁ _ _ (.allI (.impI ?_))
      let k : PTm (n + 2) := var 0
      let i₂ := Syn.shift i; let M₂ := Syn.shift M₁; let x₂ := Syn.shift x₁
      let E₂ := Syn.shift E₁; let h₂ := Syn.shift h₁; let data₂ := Syn.shift data₁
      let Δ' := lt k h₂ :: Δ.map Fm.shift
      have hd2 : data₂ = pairT M₂ (pairT x₂ (pairT E₂ h₂)) := by
        simp only [data₂, data₁, data, M₂, M₁, x₂, x₁, E₂, E₁, h₂, h₁, Syn.shift, subst_pairT]
      have hsS : Syn.shift (pairT x₁ (pairT M₁ (pairT E₁ (pairT h₁ (pairT h₁ (pairT i i)))))) =
          pairT x₂ (pairT M₂ (pairT E₂ (pairT h₂ (pairT h₂ (pairT i₂ i₂))))) := by
        simp only [x₂, M₂, E₂, h₂, i₂, Syn.shift, subst_pairT]
      have hsR : Syn.shift (pairT i data₁) = pairT i₂ data₂ := by
        simp only [i₂, data₂, Syn.shift, subst_pairT]
      rw [hsS, hsR, term, term]
      have hT1 := inst2_matMulRegRepLeftBody (Γ := Δ') x₂ M₂ E₂ h₂ h₂ i₂ i₂ k
      have hT2 : Δ' ⊢[PRAAx] inst2 (rowBody triBody) k (pairT i₂ data₂) ≐
          multiply (cell x₂ k zero) (cell (matMul M₂ (entry E₂ k) h₂ h₂ h₂) i₂ i₂) := by
        refine (row_entry (Γ := Δ') triBody i₂ k data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_matMul, subst_entry,
          subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have pM := fst_pair (Γ := Δ') M₂ (pairT x₂ (pairT E₂ h₂))
        have p1 := snd_pair (Γ := Δ') M₂ (pairT x₂ (pairT E₂ h₂))
        have px := (congrFst p1).eqTrans (fst_pair x₂ _)
        have p2 := (congrSnd p1).eqTrans (snd_pair x₂ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₂ h₂)
        have ph := (congrSnd p2).eqTrans (snd_pair E₂ h₂)
        exact multiply_congr (cell_congr px (.eqRefl k) (.eqRefl zero))
          (cell_congr (matMul_congr pM (entry_congr pE (.eqRefl k)) ph ph ph) (.eqRefl i₂) (.eqRefl i₂))
      exact rationalEq_of_eq (hT1.eqTrans hT2.eqSymm)
    exact rationalEq_trans hMat (rationalEq_of_eq (hInner.eqTrans (row_sum_at triBody i h₁ data₁).eqSymm))
  have hR : Γ ⊢[PRAAx] termwiseEq (columnSumBody triBody) matTraceMulRegRepBody h (pairT h data) xRight := by
    refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let M₁ := Syn.shift M; let E₁ := Syn.shift E; let h₁ := Syn.shift h; let x₁ := Syn.shift x
    let data₁ := Syn.shift data
    let Δ := lt k h₁ :: Γ.map Fm.shift
    have hsP : Syn.shift (pairT h data) = pairT h₁ data₁ := by
      simp only [h₁, data₁, Syn.shift, subst_pairT]
    have hsR : Syn.shift xRight = pairT x₁ (pairT M₁ (pairT E₁ h₁)) := by
      simp only [xRight, x₁, M₁, E₁, h₁, Syn.shift, subst_pairT]
    rw [hsP, hsR, term, term]
    have htCol := column_sum_at (Γ := Δ) triBody k h₁ data₁
    have hInner : Δ ⊢[PRAAx] column triBody k h₁ data₁ ≐
        scaledSum RationalMatrixTraceAndProjectors.diagSumBody h₁ (cell x₁ k zero)
          (matMul M₁ (entry E₁ k) h₁ h₁ h₁) := by
      refine sum_ext (columnBody triBody) (scaledBody RationalMatrixTraceAndProjectors.diagSumBody)
        h₁ _ _ (.allI (.impI ?_))
      let i : PTm (n + 2) := var 0
      let k₂ := Syn.shift k; let M₂ := Syn.shift M₁; let x₂ := Syn.shift x₁
      let E₂ := Syn.shift E₁; let h₂ := Syn.shift h₁; let data₂ := Syn.shift data₁
      let Δ' := lt i h₂ :: Δ.map Fm.shift
      have hs1 : Syn.shift (pairT k data₁) = pairT k₂ data₂ := by
        simp only [k₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT M₂ (pairT x₂ (pairT E₂ h₂)) := by
        simp only [data₂, data₁, data, M₂, M₁, x₂, x₁, E₂, E₁, h₂, h₁, Syn.shift, subst_pairT]
      have hs2 : Syn.shift (pairT (cell x₁ k zero) (matMul M₁ (entry E₁ k) h₁ h₁ h₁)) =
          pairT (cell x₂ k₂ zero) (matMul M₂ (entry E₂ k₂) h₂ h₂ h₂) := by
        simp only [x₂, k₂, M₂, E₂, h₂, Syn.shift, subst_pairT, subst_cell, subst_matMul, subst_entry, PTm.subst_zero]
      rw [hs1, hs2, term, term]
      have hS1 : Δ' ⊢[PRAAx] inst2 (columnBody triBody) i (pairT k₂ data₂) ≐
          multiply (cell x₂ k₂ zero) (cell (matMul M₂ (entry E₂ k₂) h₂ h₂ h₂) i i) := by
        refine (column_entry (Γ := Δ') triBody i k₂ data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_matMul, subst_entry,
          subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have pM := fst_pair (Γ := Δ') M₂ (pairT x₂ (pairT E₂ h₂))
        have p1 := snd_pair (Γ := Δ') M₂ (pairT x₂ (pairT E₂ h₂))
        have px := (congrFst p1).eqTrans (fst_pair x₂ _)
        have p2 := (congrSnd p1).eqTrans (snd_pair x₂ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₂ h₂)
        have ph := (congrSnd p2).eqTrans (snd_pair E₂ h₂)
        exact multiply_congr (cell_congr px (.eqRefl k₂) (.eqRefl zero))
          (cell_congr (matMul_congr pM (entry_congr pE (.eqRefl k₂)) ph ph ph) (.eqRefl i) (.eqRefl i))
      have hS2 : Δ' ⊢[PRAAx] inst2 (scaledBody RationalMatrixTraceAndProjectors.diagSumBody) i
          (pairT (cell x₂ k₂ zero) (matMul M₂ (entry E₂ k₂) h₂ h₂ h₂)) ≐
          multiply (cell x₂ k₂ zero) (cell (matMul M₂ (entry E₂ k₂) h₂ h₂ h₂) i i) := by
        refine (scaled_term (Γ := Δ') RationalMatrixTraceAndProjectors.diagSumBody i
          (cell x₂ k₂ zero) (matMul M₂ (entry E₂ k₂) h₂ h₂ h₂)).eqTrans ?_
        rw [term, RationalMatrixTraceAndProjectors.inst2_diagSumBody]; exact .eqRefl _
      exact rationalEq_of_eq (hS1.eqTrans hS2.eqSymm)
    have hHomo := sum_homogeneous (Γ := Δ) RationalMatrixTraceAndProjectors.diagSumBody h₁
      (cell x₁ k zero) (matMul M₁ (entry E₁ k) h₁ h₁ h₁)
    have hEqR := inst2_matTraceMulRegRepBody (Γ := Δ) x₁ M₁ E₁ h₁ k
    exact rationalEq_of_eq (htCol.eqTrans (hInner.eqTrans (hHomo.eqTrans hEqR.eqSymm)))
  exact (sum_ext RationalMatrixTraceAndProjectors.diagSumBody (rowSumBody triBody) h
      (matMul M (regRep E h x) h h h) (pairT h data) hL).eqTrans
    ((RationalFiniteFubini.fubini triBody h h data).eqTrans
      (sum_ext (columnSumBody triBody) matTraceMulRegRepBody h (pairT h data) xRight hR))

/-! ### Algebra Structure Theorems (`algCoords_regRep`, `regRep_col_regRep`, `regRep_algMul`, `inRegAlg_ratInv`) -/

theorem algCoords_regRep (E u h x : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] matEq (algCoords (regRep E h x) u h) x h one := by
  refine matEq_intro _ _ h one ?_
  let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift u)
  let h₂ := Syn.shift (Syn.shift h); let x₂ := Syn.shift (Syn.shift x)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j one :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj0 : Δ ⊢[PRAAx] j ≐ zero := lt_one_eq_zero Prf.hyp0
  have hAlg₂ : Δ ⊢[PRAAx] isRatAlg E₂ u₂ h₂ := by
    simpa only [Δ, E₂, u₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isRatAlg, Syn.shift] using
      hAlg.shift.shift.wk.wk
  have h1 := rationalEq_trans
    (rationalEq_of_eq (cell_congr (.eqRefl (algCoords (regRep E₂ h₂ x₂) u₂ h₂)) (.eqRefl i) hj0))
    (matMul_regRep_right_at (Γ := Δ) u₂ E₂ h₂ one x₂ i zero hi (zero_lt_one (Γ := Δ)))
  let d := pairT x₂ (pairT u₂ (pairT E₂ (pairT h₂ (pairT one (pairT i zero)))))
  have hOff : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h₂) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      rationalEq (term matMulRegRepRightBody (var 0) (Syn.shift d)) scalarZero) := by
    refine .allI (.impI (.impI ?_))
    let k : PTm (n + 3) := var 0
    let x₃ := Syn.shift x₂; let u₃ := Syn.shift u₂; let E₃ := Syn.shift E₂
    let h₃ := Syn.shift h₂; let i₃ := Syn.shift i
    let Δ' := neg (k ≐ i₃) :: lt k h₃ :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt k h₃ := Prf.hyp1
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk.wk
    have hAlg₃ : Δ' ⊢[PRAAx] isRatAlg E₃ u₃ h₃ := by
      simpa only [Δ', E₃, u₃, h₃, Fm.shift, subst_isRatAlg, Syn.shift] using hAlg₂.shift.wk.wk
    have hRU := matEq_at (isRatAlg_rightUnit_at hAlg₃ hk) hi₃ (zero_lt_one (Γ := Δ'))
    have hStd := stdCol_off (Γ := Δ') h₃ k i₃ hi₃ hk (ipra_ne_symm Prf.hyp0)
    have hZero := rationalEq_trans hRU (rationalEq_of_eq hStd)
    have hs : Syn.shift d = pairT x₃ (pairT u₃ (pairT E₃ (pairT h₃ (pairT one (pairT i₃ zero))))) := by
      simp only [d, x₃, u₃, E₃, h₃, i₃, one, Syn.shift, subst_pairT, PTm.subst_succ, PTm.subst_zero]
    rw [hs, term]
    have hEq := inst2_matMulRegRepRightBody (Γ := Δ') x₃ u₃ E₃ h₃ one i₃ zero k
    exact rationalEq_trans (rationalEq_of_eq hEq) (ratEq_mul_zero_right (cell x₃ k zero) hZero)
  have hSingle := ratSum_single matMulRegRepRightBody h₂ i d hi hOff
  have hHit := inst2_matMulRegRepRightBody (Γ := Δ) x₂ u₂ E₂ h₂ one i zero i
  have hRUi := matEq_at (isRatAlg_rightUnit_at hAlg₂ hi) hi (zero_lt_one (Γ := Δ))
  have hStdi := stdCol_diag (Γ := Δ) h₂ i i hi hi (.eqRefl i)
  have hHitVal := rationalEq_trans (rationalEq_of_eq hHit)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_trans hRUi (rationalEq_of_eq hStdi)))
      (ratEq_mul_one_right (cell x₂ i zero)))
  have hR := rationalEq_of_eq (cell_congr (.eqRefl x₂) (.eqRefl i) hj0).eqSymm
  simpa only [Δ, E₂, u₂, h₂, x₂, i, j, one, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
    subst_matEq, subst_algCoords, subst_regRep, subst_lt, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, fin_succ_zero_eq_one, Syn.shift] using
    rationalEq_trans h1 (rationalEq_trans hSingle (rationalEq_trans hHitVal hR))

/-- Column `k` of `L(x)` has regular representation `L(x) · E_k`. -/
theorem regRep_col_regRep (E u h x k : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (regRep E h (colOfMat (regRep E h x) k h))
      (matMul (regRep E h x) (entry E k) h h h) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift u)
  let h₂ := Syn.shift (Syn.shift h); let x₂ := Syn.shift (Syn.shift x); let k₂ := Syn.shift (Syn.shift k)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hk₂ : Δ ⊢[PRAAx] lt k₂ h₂ := by
    simpa only [Δ, k₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hk.shift.shift.wk.wk
  have hAlg₂ : Δ ⊢[PRAAx] isRatAlg E₂ u₂ h₂ := by
    simpa only [Δ, E₂, u₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isRatAlg, Syn.shift] using
      hAlg.shift.shift.wk.wk
  have h1 := rationalEq_of_eq (regRep_at (Γ := Δ) E₂ h₂ (colOfMat (regRep E₂ h₂ x₂) k₂ h₂) i j hi hj)
  have hR := matMul_regRep_right_at (Γ := Δ) (entry E₂ k₂) E₂ h₂ h₂ x₂ i j hi hj
  let data := pairT x₂ (pairT E₂ (pairT h₂ (pairT k₂ (pairT i j))))
  let xLeft := pairT (colOfMat (regRep E₂ h₂ x₂) k₂ h₂) (pairT E₂ (pairT i j))
  let triBody : PTm 3 :=
    multiply (cell (entry (fstT (sndT (var 2))) (var 0))
        (fstT (sndT (sndT (sndT (sndT (var 2)))))) (sndT (sndT (sndT (sndT (sndT (var 2)))))))
      (multiply (cell (fstT (var 2)) (var 1) zero)
        (cell (entry (fstT (sndT (var 2))) (var 1)) (var 0)
          (fstT (sndT (sndT (sndT (var 2)))))))
  have hL : Δ ⊢[PRAAx] termwiseEq regRepBody (rowSumBody triBody) h₂ xLeft (pairT h₂ data) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let h₃ := Syn.shift h₂; let x₃ := Syn.shift x₂
    let k₃ := Syn.shift k₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j; let data₁ := Syn.shift data
    let Δ' := lt r h₃ :: Δ.map Fm.shift
    have hr : Δ' ⊢[PRAAx] lt r h₃ := Prf.hyp0
    have hk₃ : Δ' ⊢[PRAAx] lt k₃ h₃ := (Order.shift_lt hk₂).wk
    have hsL : Syn.shift xLeft = pairT (colOfMat (regRep E₃ h₃ x₃) k₃ h₃) (pairT E₃ (pairT i₃ j₃)) := by
      simp only [xLeft, E₃, h₃, x₃, k₃, i₃, j₃, Syn.shift, subst_pairT, subst_colOfMat, subst_regRep]
    have hsP : Syn.shift (pairT h₂ data) = pairT h₃ data₁ := by
      simp only [h₃, data₁, Syn.shift, subst_pairT]
    rw [hsL, hsP, term, term]
    have htL := (inst2_regRepBody (Γ := Δ') (colOfMat (regRep E₃ h₃ x₃) k₃ h₃) E₃ i₃ j₃ r).eqTrans
      ((multiply_congr ((colOfMat_at (regRep E₃ h₃ x₃) k₃ h₃ r hr).eqTrans
        (regRep_at E₃ h₃ x₃ r k₃ hr hk₃)) (.eqRefl _)).eqTrans (multiply_commutative _ _))
    have htRow := row_sum_at (Γ := Δ') triBody r h₃ data₁
    have hInner : Δ' ⊢[PRAAx]
        scaledSum regRepBody h₃ (cell (entry E₃ r) i₃ j₃) (pairT x₃ (pairT E₃ (pairT r k₃))) ≐
        row triBody r h₃ data₁ := by
      refine sum_ext (scaledBody regRepBody) (rowBody triBody) h₃ _ _ (.allI (.impI ?_))
      let a : PTm (n + 4) := var 0
      let r₂ := Syn.shift r; let E₄ := Syn.shift E₃; let h₄ := Syn.shift h₃; let x₄ := Syn.shift x₃
      let k₄ := Syn.shift k₃; let i₄ := Syn.shift i₃; let j₄ := Syn.shift j₃; let data₂ := Syn.shift data₁
      let Δ'' := lt a h₄ :: Δ'.map Fm.shift
      have hs1 : Syn.shift (pairT (cell (entry E₃ r) i₃ j₃) (pairT x₃ (pairT E₃ (pairT r k₃)))) =
          pairT (cell (entry E₄ r₂) i₄ j₄) (pairT x₄ (pairT E₄ (pairT r₂ k₄))) := by
        simp only [E₄, r₂, i₄, j₄, x₄, k₄, Syn.shift, subst_pairT, subst_cell, subst_entry]
      have hs2 : Syn.shift (pairT r data₁) = pairT r₂ data₂ := by
        simp only [r₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT x₄ (pairT E₄ (pairT h₄ (pairT k₄ (pairT i₄ j₄)))) := by
        simp only [data₂, data₁, data, x₄, x₃, E₄, E₃, h₄, h₃, k₄, k₃, i₄, i₃, j₄, j₃,
          Syn.shift, subst_pairT]
      rw [hs1, hs2, term, term]
      have hS1 := (scaled_term (Γ := Δ'') regRepBody a (cell (entry E₄ r₂) i₄ j₄)
        (pairT x₄ (pairT E₄ (pairT r₂ k₄)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_regRepBody x₄ E₄ r₂ k₄ a))
      have hS2 : Δ'' ⊢[PRAAx] inst2 (rowBody triBody) a (pairT r₂ data₂) ≐
          multiply (cell (entry E₄ r₂) i₄ j₄) (multiply (cell x₄ a zero) (cell (entry E₄ a) r₂ k₄)) := by
        refine (row_entry (Γ := Δ'') triBody r₂ a data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
          PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have px := fst_pair (Γ := Δ'') x₄ (pairT E₄ (pairT h₄ (pairT k₄ (pairT i₄ j₄))))
        have p1 := snd_pair (Γ := Δ'') x₄ (pairT E₄ (pairT h₄ (pairT k₄ (pairT i₄ j₄))))
        have pE := (congrFst p1).eqTrans (fst_pair E₄ _); have p2 := (congrSnd p1).eqTrans (snd_pair E₄ _)
        have ph := (congrFst p2).eqTrans (fst_pair h₄ _); have p3 := (congrSnd p2).eqTrans (snd_pair h₄ _)
        have pk := (congrFst p3).eqTrans (fst_pair k₄ _); have p4 := (congrSnd p3).eqTrans (snd_pair k₄ _)
        have pi := (congrFst p4).eqTrans (fst_pair i₄ j₄); have pj := (congrSnd p4).eqTrans (snd_pair i₄ j₄)
        exact multiply_congr (cell_congr (entry_congr pE (.eqRefl r₂)) pi pj)
          (multiply_congr (cell_congr px (.eqRefl a) (.eqRefl zero))
            (cell_congr (entry_congr pE (.eqRefl a)) (.eqRefl r₂) pk))
      exact rationalEq_of_eq (hS1.eqTrans hS2.eqSymm)
    have hHomo := (sum_homogeneous (Γ := Δ') regRepBody h₃ (cell (entry E₃ r) i₃ j₃) (pairT x₃ (pairT E₃ (pairT r k₃)))).eqSymm
    exact rationalEq_of_eq (htL.eqTrans (hHomo.eqTrans (hInner.eqTrans htRow.eqSymm)))
  have hR' : Δ ⊢[PRAAx] termwiseEq (columnSumBody triBody) matMulRegRepRightBody h₂ (pairT h₂ data)
      (pairT x₂ (pairT (entry E₂ k₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) := by
    refine .allI (.impI ?_)
    let a : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let u₃ := Syn.shift u₂; let h₃ := Syn.shift h₂
    let x₃ := Syn.shift x₂; let k₃ := Syn.shift k₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let data₁ := Syn.shift data
    let Δ' := lt a h₃ :: Δ.map Fm.shift
    have ha : Δ' ⊢[PRAAx] lt a h₃ := Prf.hyp0
    have hk₃ : Δ' ⊢[PRAAx] lt k₃ h₃ := (Order.shift_lt hk₂).wk
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ h₃ := (Order.shift_lt hj).wk
    have hAlg₃ : Δ' ⊢[PRAAx] isRatAlg E₃ u₃ h₃ := by
      simpa only [Δ', E₃, u₃, h₃, Fm.shift, subst_isRatAlg, Syn.shift] using hAlg₂.shift.wk
    have hsP : Syn.shift (pairT h₂ data) = pairT h₃ data₁ := by
      simp only [h₃, data₁, Syn.shift, subst_pairT]
    have hsR : Syn.shift (pairT x₂ (pairT (entry E₂ k₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) =
        pairT x₃ (pairT (entry E₃ k₃) (pairT E₃ (pairT h₃ (pairT h₃ (pairT i₃ j₃))))) := by
      simp only [x₃, E₃, k₃, h₃, i₃, j₃, Syn.shift, subst_pairT, subst_entry]
    rw [hsP, hsR, term, term]
    have htCol := column_sum_at (Γ := Δ') triBody a h₃ data₁
    have hInner : Δ' ⊢[PRAAx] column triBody a h₃ data₁ ≐
        scaledSum regRepBody h₃ (cell x₃ a zero) (pairT (colOfMat (entry E₃ a) k₃ h₃) (pairT E₃ (pairT i₃ j₃))) := by
      refine sum_ext (columnBody triBody) (scaledBody regRepBody) h₃ _ _ (.allI (.impI ?_))
      let r : PTm (n + 4) := var 0
      let a₂ := Syn.shift a; let E₄ := Syn.shift E₃; let h₄ := Syn.shift h₃; let x₄ := Syn.shift x₃
      let k₄ := Syn.shift k₃; let i₄ := Syn.shift i₃; let j₄ := Syn.shift j₃; let data₂ := Syn.shift data₁
      let Δ'' := lt r h₄ :: Δ'.map Fm.shift
      have hr : Δ'' ⊢[PRAAx] lt r h₄ := Prf.hyp0
      have hs1 : Syn.shift (pairT a data₁) = pairT a₂ data₂ := by
        simp only [a₂, data₂, Syn.shift, subst_pairT]
      have hd2 : data₂ = pairT x₄ (pairT E₄ (pairT h₄ (pairT k₄ (pairT i₄ j₄)))) := by
        simp only [data₂, data₁, data, x₄, x₃, E₄, E₃, h₄, h₃, k₄, k₃, i₄, i₃, j₄, j₃,
          Syn.shift, subst_pairT]
      have hs2 : Syn.shift (pairT (cell x₃ a zero) (pairT (colOfMat (entry E₃ a) k₃ h₃) (pairT E₃ (pairT i₃ j₃)))) =
          pairT (cell x₄ a₂ zero) (pairT (colOfMat (entry E₄ a₂) k₄ h₄) (pairT E₄ (pairT i₄ j₄))) := by
        simp only [x₄, a₂, E₄, k₄, h₄, i₄, j₄, Syn.shift, subst_pairT, subst_cell, subst_colOfMat, subst_entry, PTm.subst_zero]
      rw [hs1, hs2, term, term]
      have hS1 : Δ'' ⊢[PRAAx] inst2 (columnBody triBody) r (pairT a₂ data₂) ≐
          multiply (cell (entry E₄ r) i₄ j₄) (multiply (cell x₄ a₂ zero) (cell (entry E₄ a₂) r k₄)) := by
        refine (column_entry (Γ := Δ'') triBody r a₂ data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_entry, subst_fstT, subst_sndT,
          PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have px := fst_pair (Γ := Δ'') x₄ (pairT E₄ (pairT h₄ (pairT k₄ (pairT i₄ j₄))))
        have p1 := snd_pair (Γ := Δ'') x₄ (pairT E₄ (pairT h₄ (pairT k₄ (pairT i₄ j₄))))
        have pE := (congrFst p1).eqTrans (fst_pair E₄ _); have p2 := (congrSnd p1).eqTrans (snd_pair E₄ _)
        have ph := (congrFst p2).eqTrans (fst_pair h₄ _); have p3 := (congrSnd p2).eqTrans (snd_pair h₄ _)
        have pk := (congrFst p3).eqTrans (fst_pair k₄ _); have p4 := (congrSnd p3).eqTrans (snd_pair k₄ _)
        have pi := (congrFst p4).eqTrans (fst_pair i₄ j₄); have pj := (congrSnd p4).eqTrans (snd_pair i₄ j₄)
        exact multiply_congr (cell_congr (entry_congr pE (.eqRefl r)) pi pj)
          (multiply_congr (cell_congr px (.eqRefl a₂) (.eqRefl zero))
            (cell_congr (entry_congr pE (.eqRefl a₂)) (.eqRefl r) pk))
      have hSwap := mul_middle_swap (Γ := Δ'') (cell (entry E₄ r) i₄ j₄) (cell x₄ a₂ zero) (cell (entry E₄ a₂) r k₄)
      have hComm := multiply_congr (.eqRefl (cell x₄ a₂ zero))
        (multiply_commutative (Γ := Δ'') (cell (entry E₄ r) i₄ j₄) (cell (entry E₄ a₂) r k₄))
      have hColAt := (colOfMat_at (Γ := Δ'') (entry E₄ a₂) k₄ h₄ r hr).eqSymm
      have hS2 := (scaled_term (Γ := Δ'') regRepBody r (cell x₄ a₂ zero)
        (pairT (colOfMat (entry E₄ a₂) k₄ h₄) (pairT E₄ (pairT i₄ j₄)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_regRepBody (colOfMat (entry E₄ a₂) k₄ h₄) E₄ i₄ j₄ r))
      exact rationalEq_trans (rationalEq_of_eq hS1)
        (rationalEq_trans hSwap (rationalEq_of_eq (hComm.eqTrans
          ((multiply_congr (.eqRefl _) (multiply_congr hColAt (.eqRefl _))).eqTrans hS2.eqSymm))))
    have hHomo := sum_homogeneous (Γ := Δ') regRepBody h₃ (cell x₃ a zero)
      (pairT (colOfMat (entry E₃ a) k₃ h₃) (pairT E₃ (pairT i₃ j₃)))
    have hReg := (regRep_at (Γ := Δ') E₃ h₃ (colOfMat (entry E₃ a) k₃ h₃) i₃ j₃ hi₃ hj₃).eqSymm
    have hAssoc := rationalEq_symm (matEq_at (isRatAlg_assoc_at hAlg₃ ha hk₃) hi₃ hj₃)
    have hEqR := inst2_matMulRegRepRightBody (Γ := Δ') x₃ (entry E₃ k₃) E₃ h₃ h₃ i₃ j₃ a
    exact rationalEq_trans (rationalEq_of_eq (htCol.eqTrans (hInner.eqTrans (hHomo.eqTrans
      (multiply_congr (.eqRefl _) hReg)))))
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hAssoc) (rationalEq_of_eq hEqR.eqSymm))
  have hMain := rationalEq_trans h1
    (rationalEq_trans (rationalEq_of_eq ((sum_ext regRepBody (rowSumBody triBody) h₂ xLeft (pairT h₂ data) hL).eqTrans
      ((RationalFiniteFubini.fubini triBody h₂ h₂ data).eqTrans
        (sum_ext (columnSumBody triBody) matMulRegRepRightBody h₂ (pairT h₂ data)
          (pairT x₂ (pairT (entry E₂ k₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) hR'))))
      (rationalEq_symm hR))
  simpa only [Δ, E₂, h₂, x₂, k₂, i, j, Syn.shift, subst_regRep, subst_colOfMat, subst_matMul,
    subst_entry] using hMain

theorem regRep_algMul (E u h x y : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] matEq (regRep E h (algMul E h x y))
      (matMul (regRep E h x) (regRep E h y) h h h) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift u)
  let h₂ := Syn.shift (Syn.shift h); let x₂ := Syn.shift (Syn.shift x); let y₂ := Syn.shift (Syn.shift y)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hAlg₂ : Δ ⊢[PRAAx] isRatAlg E₂ u₂ h₂ := by
    simpa only [Δ, E₂, u₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isRatAlg, Syn.shift] using
      hAlg.shift.shift.wk.wk
  have hL := regRep_matMul_col_at (Γ := Δ) (regRep E₂ h₂ x₂) E₂ h₂ y₂ i j hi hj
  have hR := matMul_regRep_left_at (Γ := Δ) (regRep E₂ h₂ x₂) E₂ h₂ h₂ y₂ i j hi hj
  have hExt : Δ ⊢[PRAAx] termwiseEq regRepMatMulColBody matMulRegRepLeftBody h₂
      (pairT y₂ (pairT (regRep E₂ h₂ x₂) (pairT E₂ (pairT h₂ (pairT i j)))))
      (pairT y₂ (pairT (regRep E₂ h₂ x₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) := by
    refine .allI (.impI ?_)
    let k : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let u₃ := Syn.shift u₂; let h₃ := Syn.shift h₂
    let x₃ := Syn.shift x₂; let y₃ := Syn.shift y₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let Δ' := lt k h₃ :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt k h₃ := Prf.hyp0
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ h₃ := (Order.shift_lt hj).wk
    have hAlg₃ : Δ' ⊢[PRAAx] isRatAlg E₃ u₃ h₃ := by
      simpa only [Δ', E₃, u₃, h₃, Fm.shift, subst_isRatAlg, Syn.shift] using hAlg₂.shift.wk
    have hCol := matEq_at (regRep_col_regRep E₃ u₃ h₃ x₃ k hAlg₃ hk) hi₃ hj₃
    have hs1 : Syn.shift (pairT y₂ (pairT (regRep E₂ h₂ x₂) (pairT E₂ (pairT h₂ (pairT i j))))) =
        pairT y₃ (pairT (regRep E₃ h₃ x₃) (pairT E₃ (pairT h₃ (pairT i₃ j₃)))) := by
      simp only [y₃, E₃, h₃, x₃, i₃, j₃, Syn.shift, subst_pairT, subst_regRep]
    have hs2 : Syn.shift (pairT y₂ (pairT (regRep E₂ h₂ x₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) =
        pairT y₃ (pairT (regRep E₃ h₃ x₃) (pairT E₃ (pairT h₃ (pairT h₃ (pairT i₃ j₃))))) := by
      simp only [y₃, E₃, h₃, x₃, i₃, j₃, Syn.shift, subst_pairT, subst_regRep]
    rw [hs1, hs2, term, term]
    have hS1 := inst2_regRepMatMulColBody (Γ := Δ') y₃ (regRep E₃ h₃ x₃) E₃ h₃ i₃ j₃ k
    have hS2 := inst2_matMulRegRepLeftBody (Γ := Δ') y₃ (regRep E₃ h₃ x₃) E₃ h₃ h₃ i₃ j₃ k
    exact rationalEq_trans (rationalEq_of_eq hS1)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hCol) (rationalEq_of_eq hS2.eqSymm))
  have hMain : Δ ⊢[PRAAx] rationalEq (cell (regRep E₂ h₂ (algMul E₂ h₂ x₂ y₂)) i j)
      (cell (matMul (regRep E₂ h₂ x₂) (regRep E₂ h₂ y₂) h₂ h₂ h₂) i j) := by
    unfold algMul
    exact rationalEq_trans hL (rationalEq_trans (rationalEq_of_eq (sum_ext regRepMatMulColBody matMulRegRepLeftBody h₂
      (pairT y₂ (pairT (regRep E₂ h₂ x₂) (pairT E₂ (pairT h₂ (pairT i j)))))
      (pairT y₂ (pairT (regRep E₂ h₂ x₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) hExt)) (rationalEq_symm hR))
  simpa only [Δ, E₂, h₂, x₂, y₂, i, j, Syn.shift, subst_regRep, subst_algMul, subst_matMul] using hMain

private theorem basis_mul_regRep_comm (E u h k y : PTm n) (hC : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (matMul (entry E k) (regRep E h y) h h h)
      (matMul (regRep E h y) (entry E k) h h h) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift u)
  let h₂ := Syn.shift (Syn.shift h); let k₂ := Syn.shift (Syn.shift k); let y₂ := Syn.shift (Syn.shift y)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hk₂ : Δ ⊢[PRAAx] lt k₂ h₂ := by
    simpa only [Δ, k₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hk.shift.shift.wk.wk
  have hC₂ : Δ ⊢[PRAAx] isCommRatAlg E₂ u₂ h₂ := by
    simpa only [Δ, E₂, u₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isCommRatAlg, Syn.shift] using
      hC.shift.shift.wk.wk
  have hL := matMul_regRep_left_at (Γ := Δ) (entry E₂ k₂) E₂ h₂ h₂ y₂ i j hi hj
  have hR := matMul_regRep_right_at (Γ := Δ) (entry E₂ k₂) E₂ h₂ h₂ y₂ i j hi hj
  have hExt : Δ ⊢[PRAAx] termwiseEq matMulRegRepLeftBody matMulRegRepRightBody h₂
      (pairT y₂ (pairT (entry E₂ k₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j))))))
      (pairT y₂ (pairT (entry E₂ k₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let u₃ := Syn.shift u₂; let h₃ := Syn.shift h₂
    let k₃ := Syn.shift k₂; let y₃ := Syn.shift y₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let Δ' := lt r h₃ :: Δ.map Fm.shift
    have hr : Δ' ⊢[PRAAx] lt r h₃ := Prf.hyp0
    have hk₃ : Δ' ⊢[PRAAx] lt k₃ h₃ := (Order.shift_lt hk₂).wk
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ h₃ := (Order.shift_lt hj).wk
    have hC₃ : Δ' ⊢[PRAAx] isCommRatAlg E₃ u₃ h₃ := by
      simpa only [Δ', E₃, u₃, h₃, Fm.shift, subst_isCommRatAlg, Syn.shift] using hC₂.shift.wk
    have hComm := matEq_at (isCommRatAlg_comm_at hC₃ hk₃ hr) hi₃ hj₃
    have hs : Syn.shift (pairT y₂ (pairT (entry E₂ k₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) =
        pairT y₃ (pairT (entry E₃ k₃) (pairT E₃ (pairT h₃ (pairT h₃ (pairT i₃ j₃))))) := by
      simp only [y₃, E₃, k₃, h₃, i₃, j₃, Syn.shift, subst_pairT, subst_entry]
    rw [hs, term, term]
    have hS1 := inst2_matMulRegRepLeftBody (Γ := Δ') y₃ (entry E₃ k₃) E₃ h₃ h₃ i₃ j₃ r
    have hS2 := inst2_matMulRegRepRightBody (Γ := Δ') y₃ (entry E₃ k₃) E₃ h₃ h₃ i₃ j₃ r
    exact rationalEq_trans (rationalEq_of_eq hS1)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hComm) (rationalEq_of_eq hS2.eqSymm))
  simpa only [Δ, E₂, h₂, k₂, y₂, i, j, Syn.shift, subst_matMul, subst_entry, subst_regRep] using
    rationalEq_trans hL (rationalEq_trans (rationalEq_of_eq (sum_ext matMulRegRepLeftBody matMulRegRepRightBody h₂
      (pairT y₂ (pairT (entry E₂ k₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j))))))
      (pairT y₂ (pairT (entry E₂ k₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) hExt)) (rationalEq_symm hR))

theorem regRep_comm (E u h x y : PTm n) (hC : Γ ⊢[PRAAx] isCommRatAlg E u h) :
    Γ ⊢[PRAAx] matEq (matMul (regRep E h x) (regRep E h y) h h h)
      (matMul (regRep E h y) (regRep E h x) h h h) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift u)
  let h₂ := Syn.shift (Syn.shift h); let x₂ := Syn.shift (Syn.shift x); let y₂ := Syn.shift (Syn.shift y)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hC₂ : Δ ⊢[PRAAx] isCommRatAlg E₂ u₂ h₂ := by
    simpa only [Δ, E₂, u₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isCommRatAlg, Syn.shift] using
      hC.shift.shift.wk.wk
  have hL := matMul_regRep_right_at (Γ := Δ) (regRep E₂ h₂ y₂) E₂ h₂ h₂ x₂ i j hi hj
  have hR := matMul_regRep_left_at (Γ := Δ) (regRep E₂ h₂ y₂) E₂ h₂ h₂ x₂ i j hi hj
  have hExt : Δ ⊢[PRAAx] termwiseEq matMulRegRepRightBody matMulRegRepLeftBody h₂
      (pairT x₂ (pairT (regRep E₂ h₂ y₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j))))))
      (pairT x₂ (pairT (regRep E₂ h₂ y₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) := by
    refine .allI (.impI ?_)
    let k : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let u₃ := Syn.shift u₂; let h₃ := Syn.shift h₂
    let x₃ := Syn.shift x₂; let y₃ := Syn.shift y₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let Δ' := lt k h₃ :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt k h₃ := Prf.hyp0
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ h₃ := (Order.shift_lt hj).wk
    have hC₃ : Δ' ⊢[PRAAx] isCommRatAlg E₃ u₃ h₃ := by
      simpa only [Δ', E₃, u₃, h₃, Fm.shift, subst_isCommRatAlg, Syn.shift] using hC₂.shift.wk
    have hComm := matEq_at (basis_mul_regRep_comm E₃ u₃ h₃ k y₃ hC₃ hk) hi₃ hj₃
    have hs : Syn.shift (pairT x₂ (pairT (regRep E₂ h₂ y₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) =
        pairT x₃ (pairT (regRep E₃ h₃ y₃) (pairT E₃ (pairT h₃ (pairT h₃ (pairT i₃ j₃))))) := by
      simp only [x₃, E₃, h₃, y₃, i₃, j₃, Syn.shift, subst_pairT, subst_regRep]
    rw [hs, term, term]
    have hS1 := inst2_matMulRegRepRightBody (Γ := Δ') x₃ (regRep E₃ h₃ y₃) E₃ h₃ h₃ i₃ j₃ k
    have hS2 := inst2_matMulRegRepLeftBody (Γ := Δ') x₃ (regRep E₃ h₃ y₃) E₃ h₃ h₃ i₃ j₃ k
    exact rationalEq_trans (rationalEq_of_eq hS1)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hComm) (rationalEq_of_eq hS2.eqSymm))
  simpa only [Δ, E₂, h₂, x₂, y₂, i, j, Syn.shift, subst_matMul, subst_regRep] using
    rationalEq_trans hL (rationalEq_trans (rationalEq_of_eq (sum_ext matMulRegRepRightBody matMulRegRepLeftBody h₂
      (pairT x₂ (pairT (regRep E₂ h₂ y₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j))))))
      (pairT x₂ (pairT (regRep E₂ h₂ y₂) (pairT E₂ (pairT h₂ (pairT h₂ (pairT i j)))))) hExt)) (rationalEq_symm hR))

theorem inRegAlg_congr_matEq {E u h X Y : PTm n}
    (hXY : Γ ⊢[PRAAx] matEq X Y h h) (hX : Γ ⊢[PRAAx] inRegAlg E u h X) :
    Γ ⊢[PRAAx] inRegAlg E u h Y := by
  have hC : Γ ⊢[PRAAx] matEq (algCoords X u h) (algCoords Y u h) h one :=
    matMul_congr_left u h h one hXY
  exact matEq_trans (matEq_symm hXY) (matEq_trans hX (regRep_congr_matEq hC))

theorem inRegAlg_regRep (E u h x : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] inRegAlg E u h (regRep E h x) :=
  matEq_symm (regRep_congr_matEq (algCoords_regRep E u h x hAlg))

theorem inRegAlg_zero (E u h : PTm n) :
    Γ ⊢[PRAAx] inRegAlg E u h (zeroMat h h) := by
  have hZ : Γ ⊢[PRAAx] matEq (algCoords (zeroMat h h) u h) (zeroMat h one) h one :=
    matMul_zero_left h h one u
  exact matEq_symm (matEq_trans (regRep_congr_matEq hZ) (regRep_zero E h))

theorem inRegAlg_id (E u h : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] inRegAlg E u h (identityMat h) := by
  have hC : Γ ⊢[PRAAx] matEq (algCoords (identityMat h) u h) u h one :=
    matMul_id_left u h one
  exact matEq_symm (matEq_trans (regRep_congr_matEq hC) (isRatAlg_leftUnit hAlg))

theorem inRegAlg_add {E u h X Y : PTm n}
    (hX : Γ ⊢[PRAAx] inRegAlg E u h X) (hY : Γ ⊢[PRAAx] inRegAlg E u h Y) :
    Γ ⊢[PRAAx] inRegAlg E u h (matAdd X Y h h) := by
  have hC : Γ ⊢[PRAAx] matEq (algCoords (matAdd X Y h h) u h)
      (matAdd (algCoords X u h) (algCoords Y u h) h one) h one :=
    matMul_add_left X Y u h h one
  exact matEq_trans (matAdd_congr_matEq hX hY)
    (matEq_symm (matEq_trans (regRep_congr_matEq hC) (regRep_add E h _ _)))

theorem inRegAlg_scale (s : PTm n) {E u h X : PTm n}
    (hX : Γ ⊢[PRAAx] inRegAlg E u h X) :
    Γ ⊢[PRAAx] inRegAlg E u h (scaleMat s X h h) := by
  have hC : Γ ⊢[PRAAx] matEq (algCoords (scaleMat s X h h) u h)
      (scaleMat s (algCoords X u h) h one) h one :=
    scaleMat_mul_right s X u h h one
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) hX)
    (matEq_symm (matEq_trans (regRep_congr_matEq hC) (regRep_scale s E h _)))

theorem inRegAlg_neg {E u h X : PTm n} (hX : Γ ⊢[PRAAx] inRegAlg E u h X) :
    Γ ⊢[PRAAx] inRegAlg E u h (matNeg X h h) :=
  inRegAlg_congr_matEq (matEq_symm (matNeg_eq_scaleMat X h h)) (inRegAlg_scale (negative scalarOne) hX)

theorem inRegAlg_sub {E u h X Y : PTm n}
    (hX : Γ ⊢[PRAAx] inRegAlg E u h X) (hY : Γ ⊢[PRAAx] inRegAlg E u h Y) :
    Γ ⊢[PRAAx] inRegAlg E u h (matSub X Y h h) := by
  unfold matSub
  exact inRegAlg_add hX (inRegAlg_neg hY)

theorem inRegAlg_mul {E u h X Y : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg E u h)
    (hX : Γ ⊢[PRAAx] inRegAlg E u h X) (hY : Γ ⊢[PRAAx] inRegAlg E u h Y) :
    Γ ⊢[PRAAx] inRegAlg E u h (matMul X Y h h h) := by
  have hMul := matEq_trans (matMul_congr_matEq hX hY)
    (matEq_symm (regRep_algMul E u h (algCoords X u h) (algCoords Y u h) hAlg))
  have hC1 := matEq_trans (matMul_congr_left u h h one hMul)
    (algCoords_regRep E u h (algMul E h (algCoords X u h) (algCoords Y u h)) hAlg)
  exact matEq_trans hMul (regRep_congr_matEq (matEq_symm hC1))

/-- **Inverse closure in a finite-dimensional rational associative algebra**:
if `X` is in `regRep E h` and `det(X) ≠ 0`, then `X⁻¹ = ratInv X h` is also in `regRep E h`. -/
theorem inRegAlg_ratInv {E u h X : PTm n} (hAlg : Γ ⊢[PRAAx] isRatAlg E u h)
    (hX : Γ ⊢[PRAAx] inRegAlg E u h X) (hDet : Γ ⊢[PRAAx] nonzero (determinant X h)) :
    Γ ⊢[PRAAx] inRegAlg E u h (ratInv X h) := by
  let Xinv := ratInv X h
  let y := algCoords Xinv u h
  let Y := regRep E h y
  have hRight := ratInv_mul_right X h hDet
  have hLeft := ratInv_mul_left X h hDet
  have hYu : Γ ⊢[PRAAx] matEq (matMul Y u h h one) y h one :=
    algCoords_regRep E u h y hAlg
  have hXYu : Γ ⊢[PRAAx] matEq (algCoords (matMul X Y h h h) u h) u h one :=
    matEq_trans (matMul_assoc X Y u h h h one)
      (matEq_trans (matMul_congr_right X h h one hYu)
        (matEq_trans (matEq_symm (matMul_assoc X Xinv u h h h one))
          (matEq_trans (matMul_congr_left u h h one hRight) (matMul_id_left u h one))))
  have hXYIn : Γ ⊢[PRAAx] inRegAlg E u h (matMul X Y h h h) :=
    inRegAlg_mul hAlg hX (inRegAlg_regRep E u h y hAlg)
  have hXYId : Γ ⊢[PRAAx] matEq (matMul X Y h h h) (identityMat h) h h :=
    matEq_trans hXYIn (matEq_trans (regRep_congr_matEq hXYu) (isRatAlg_leftUnit hAlg))
  exact matInv_unique X Xinv Y h hLeft hXYId

/-! ### Algebra Norm & Trace Laws -/

theorem algNorm_unit (E u h : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] rationalEq (algNorm E h u) scalarOne :=
  rationalEq_trans (determinant_congr_matEq _ _ h (isRatAlg_leftUnit hAlg)) (determinant_identityMat h)

theorem algNorm_zero (E h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rationalEq (algNorm E h (zeroMat h one)) scalarZero :=
  rationalEq_trans (determinant_congr_matEq _ _ h (regRep_zero E h)) (determinant_zeroMat h hh)

theorem algNorm_mul (E u h x y : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] rationalEq (algNorm E h (algMul E h x y)) (multiply (algNorm E h x) (algNorm E h y)) :=
  rationalEq_trans (determinant_congr_matEq _ _ h (regRep_algMul E u h x y hAlg))
    (determinant_matMul (regRep E h x) (regRep E h y) h)

theorem algNorm_scale (s E h x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (algNorm E h (scaleMat s x h one)) (multiply (power s h) (algNorm E h x)) :=
  rationalEq_trans (determinant_congr_matEq _ _ h (regRep_scale s E h x))
    (determinant_scaleMat s (regRep E h x) h)

theorem algNorm_neg (E h x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (algNorm E h (matNeg x h one))
      (multiply (power (negative scalarOne) h) (algNorm E h x)) :=
  rationalEq_trans (determinant_congr_matEq _ _ h (regRep_neg E h x))
    (rationalEq_trans (determinant_congr_matEq _ _ h (matNeg_eq_scaleMat (regRep E h x) h h))
      (determinant_scaleMat (negative scalarOne) (regRep E h x) h))

theorem algTrace_zero (E h : PTm n) :
    Γ ⊢[PRAAx] algTrace E h (zeroMat h one) ≐ scalarZero :=
  (matTrace_congr_matEq (regRep_zero E h)).eqTrans (matTrace_zero h)

theorem algTrace_unit (E u h : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] algTrace E h u ≐ GaussianRationalSyntheticBounds.natCode h :=
  (matTrace_congr_matEq (isRatAlg_leftUnit hAlg)).eqTrans (matTrace_id h)

theorem algTrace_add (E h x y : PTm n) :
    Γ ⊢[PRAAx] algTrace E h (matAdd x y h one) ≐ add (algTrace E h x) (algTrace E h y) :=
  (matTrace_congr_matEq (regRep_add E h x y)).eqTrans (matTrace_add (regRep E h x) (regRep E h y) h)

theorem algTrace_scale (s E h x : PTm n) :
    Γ ⊢[PRAAx] algTrace E h (scaleMat s x h one) ≐ multiply s (algTrace E h x) :=
  (matTrace_congr_matEq (regRep_scale s E h x)).eqTrans (matTrace_scale s (regRep E h x) h)

theorem algTrace_neg (E h x : PTm n) :
    Γ ⊢[PRAAx] algTrace E h (matNeg x h one) ≐ negative (algTrace E h x) :=
  (matTrace_congr_matEq (regRep_neg E h x)).eqTrans (matTrace_neg (regRep E h x) h)

theorem algTrace_mul_comm (E u h x y : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E u h) :
    Γ ⊢[PRAAx] algTrace E h (algMul E h x y) ≐ algTrace E h (algMul E h y x) :=
  (matTrace_congr_matEq (regRep_algMul E u h x y hAlg)).eqTrans
    ((matTrace_mul_cyclic (regRep E h x) (regRep E h y) h h).eqTrans
      (matTrace_congr_matEq (regRep_algMul E u h y x hAlg)).eqSymm)

/-! ## Section 2: Commutative `∗`-Algebras and the Basis Trace Gram Matrix `T` -/

/-- Involution `x* = C · x` on coordinate column vectors. -/
def algStar (C h x : PTm n) : PTm n := matMul C x h h one
ipra_subst algStar [subst_matMul, subst_one]

theorem algStar_congr {C C' h h' x x' : PTm n}
    (hC : Γ ⊢[PRAAx] C ≐ C') (hh : Γ ⊢[PRAAx] h ≐ h') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] algStar C h x ≐ algStar C' h' x' := by
  ipra_congr (algStar (var 0) (var 1) (var 2) : PTm 3) with [hC, hh, hx] using [subst_algStar]

/-- Basis involution axiom: `C · E_k · C = L(col_k C)` for every `k < h`. -/
def isStarAlgBasis (E C h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶
    matEq (matMul (Syn.shift C)
        (matMul (entry (Syn.shift E) (var 0)) (Syn.shift C) (Syn.shift h) (Syn.shift h) (Syn.shift h))
        (Syn.shift h) (Syn.shift h) (Syn.shift h))
      (regRep (Syn.shift E) (Syn.shift h) (colOfMat (Syn.shift C) (var 0) (Syn.shift h)))
      (Syn.shift h) (Syn.shift h))

@[simp] theorem subst_isStarAlgBasis {l : ℕ} (σ : Fin n → PTm l) (E C h : PTm n) :
    Fm.subst (isStarAlgBasis E C h) σ =
      isStarAlgBasis (Syn.subst σ E) (Syn.subst σ C) (Syn.subst σ h) := by
  simp only [isStarAlgBasis, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
    subst_entry, subst_regRep, subst_colOfMat, Syn.subst_var, up_var_zero, subst_up_shift]

/-- Commutative unital rational `∗`-algebra predicate with involution matrix `C`. -/
def isStarAlg (E u C h : PTm n) : Fm PTm n :=
  isCommRatAlg E u h ⋏ matEq (matMul C C h h h) (identityMat h) h h ⋏ isStarAlgBasis E C h

@[simp] theorem subst_isStarAlg {l : ℕ} (σ : Fin n → PTm l) (E u C h : PTm n) :
    Fm.subst (isStarAlg E u C h) σ =
      isStarAlg (Syn.subst σ E) (Syn.subst σ u) (Syn.subst σ C) (Syn.subst σ h) := by
  simp only [isStarAlg, Fm.subst_and, subst_isCommRatAlg, subst_matEq, subst_matMul,
    subst_identityMat, subst_isStarAlgBasis]

theorem isStarAlg_invol_C {E u C h : PTm n} (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h :=
  hS.andE₂.andE₁

theorem isStarAlg_conj_at {E u C h k : PTm n} (hS : Γ ⊢[PRAAx] isStarAlg E u C h)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (matMul C (matMul (entry E k) C h h h) h h h)
      (regRep E h (colOfMat C k h)) h h := by
  have hi := hS.andE₂.andE₂.allE k
  simp only [isStarAlgBasis, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_entry,
    subst_regRep, subst_colOfMat, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hi
  exact hi.impE hk

theorem algStar_invol (E u C h x : PTm n) (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] matEq (algStar C h (algStar C h x)) x h one :=
  matEq_trans (matEq_symm (matMul_assoc C C x h h h one))
    (matEq_trans (matMul_congr_left x h h one (isStarAlg_invol_C hS)) (matMul_id_left x h one))

/-- `(L(x* )) = C · L(x) · C`. -/
theorem regRep_algStar (E u C h x : PTm n) (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] matEq (regRep E h (algStar C h x))
      (matMul C (matMul (regRep E h x) C h h h) h h h) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift u)
  let C₂ := Syn.shift (Syn.shift C); let h₂ := Syn.shift (Syn.shift h)
  let x₂ := Syn.shift (Syn.shift x)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hS₂ : Δ ⊢[PRAAx] isStarAlg E₂ u₂ C₂ h₂ := by
    simpa only [Δ, E₂, u₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isStarAlg, Syn.shift] using
      hS.shift.shift.wk.wk
  have hL := regRep_matMul_col_at (Γ := Δ) C₂ E₂ h₂ x₂ i j hi hj
  have hMul := matMul_cell_eq_ratSum (Γ := Δ) C₂ (matMul (regRep E₂ h₂ x₂) C₂ h₂ h₂ h₂) h₂ h₂ h₂ i j hi hj
  let data := pairT C₂ (pairT x₂ (pairT E₂ (pairT h₂ (pairT i j))))
  let xMat := pairT C₂ (pairT (matMul (regRep E₂ h₂ x₂) C₂ h₂ h₂ h₂) (pairT i j))
  let triBody : PTm 3 :=
    multiply (cell (fstT (var 2)) (fstT (sndT (sndT (sndT (sndT (var 2)))))) (var 0))
      (multiply (cell (fstT (sndT (var 2))) (var 1) zero)
        (cell (matMul (entry (fstT (sndT (sndT (var 2)))) (var 1)) (fstT (var 2))
            (fstT (sndT (sndT (sndT (var 2))))) (fstT (sndT (sndT (sndT (var 2)))))
            (fstT (sndT (sndT (sndT (var 2))))))
          (var 0) (sndT (sndT (sndT (sndT (sndT (var 2))))))))
  have hFubL : Δ ⊢[PRAAx] termwiseEq matMulSumBody (rowSumBody triBody) h₂ xMat (pairT h₂ data) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 3) := var 0
    let C₃ := Syn.shift C₂; let x₃ := Syn.shift x₂; let E₃ := Syn.shift E₂
    let h₃ := Syn.shift h₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j; let data₁ := Syn.shift data
    let Δ' := lt r h₃ :: Δ.map Fm.shift
    have hr : Δ' ⊢[PRAAx] lt r h₃ := Prf.hyp0
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ h₃ := (Order.shift_lt hj).wk
    have hs1 : Syn.shift xMat = pairT C₃ (pairT (matMul (regRep E₃ h₃ x₃) C₃ h₃ h₃ h₃) (pairT i₃ j₃)) := by
      simp only [xMat, C₃, E₃, h₃, x₃, i₃, j₃, Syn.shift, subst_pairT, subst_matMul, subst_regRep]
    have hsP : Syn.shift (pairT h₂ data) = pairT h₃ data₁ := by
      simp only [h₃, data₁, Syn.shift, subst_pairT]
    rw [hs1, hsP, term, term]
    have ht1 := inst2_matMulSumBody (Γ := Δ') C₃ (matMul (regRep E₃ h₃ x₃) C₃ h₃ h₃ h₃) i₃ j₃ r
    have hMatR := matMul_regRep_right_at (Γ := Δ') C₃ E₃ h₃ h₃ x₃ r j₃ hr hj₃
    have hInner : Δ' ⊢[PRAAx] scaledSum matMulRegRepRightBody h₃ (cell C₃ i₃ r)
        (pairT x₃ (pairT C₃ (pairT E₃ (pairT h₃ (pairT h₃ (pairT r j₃)))))) ≐ row triBody r h₃ data₁ := by
      refine sum_ext (scaledBody matMulRegRepRightBody) (rowBody triBody) h₃ _ _ (.allI (.impI ?_))
      let k : PTm (n + 4) := var 0
      let r₂ := Syn.shift r; let C₄ := Syn.shift C₃; let x₄ := Syn.shift x₃; let E₄ := Syn.shift E₃
      let h₄ := Syn.shift h₃; let i₄ := Syn.shift i₃; let j₄ := Syn.shift j₃; let data₂ := Syn.shift data₁
      let Δ'' := lt k h₄ :: Δ'.map Fm.shift
      have hd2 : data₂ = pairT C₄ (pairT x₄ (pairT E₄ (pairT h₄ (pairT i₄ j₄)))) := by
        simp only [data₂, data₁, data, C₄, C₃, x₄, x₃, E₄, E₃, h₄, h₃, i₄, i₃, j₄, j₃,
          Syn.shift, subst_pairT]
      have hsS : Syn.shift (pairT (cell C₃ i₃ r) (pairT x₃ (pairT C₃ (pairT E₃ (pairT h₃ (pairT h₃ (pairT r j₃))))))) =
          pairT (cell C₄ i₄ r₂) (pairT x₄ (pairT C₄ (pairT E₄ (pairT h₄ (pairT h₄ (pairT r₂ j₄)))))) := by
        simp only [C₄, i₄, r₂, x₄, E₄, h₄, j₄, Syn.shift, subst_pairT, subst_cell]
      have hsR : Syn.shift (pairT r data₁) = pairT r₂ data₂ := by
        simp only [r₂, data₂, Syn.shift, subst_pairT]
      rw [hsS, hsR, term, term]
      have hS1 := (scaled_term (Γ := Δ'') matMulRegRepRightBody k (cell C₄ i₄ r₂)
          (pairT x₄ (pairT C₄ (pairT E₄ (pairT h₄ (pairT h₄ (pairT r₂ j₄))))))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_matMulRegRepRightBody x₄ C₄ E₄ h₄ h₄ r₂ j₄ k))
      have hS2 : Δ'' ⊢[PRAAx] inst2 (rowBody triBody) k (pairT r₂ data₂) ≐
          multiply (cell C₄ i₄ r₂) (multiply (cell x₄ k zero) (cell (matMul (entry E₄ k) C₄ h₄ h₄ h₄) r₂ j₄)) := by
        refine (row_entry (Γ := Δ'') triBody r₂ k data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_matMul, subst_entry,
          subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have pC := fst_pair (Γ := Δ'') C₄ (pairT x₄ (pairT E₄ (pairT h₄ (pairT i₄ j₄))))
        have p1 := snd_pair (Γ := Δ'') C₄ (pairT x₄ (pairT E₄ (pairT h₄ (pairT i₄ j₄))))
        have px := (congrFst p1).eqTrans (fst_pair x₄ _); have p2 := (congrSnd p1).eqTrans (snd_pair x₄ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₄ _); have p3 := (congrSnd p2).eqTrans (snd_pair E₄ _)
        have ph := (congrFst p3).eqTrans (fst_pair h₄ _); have p4 := (congrSnd p3).eqTrans (snd_pair h₄ _)
        have pi := (congrFst p4).eqTrans (fst_pair i₄ j₄); have pj := (congrSnd p4).eqTrans (snd_pair i₄ j₄)
        exact multiply_congr (cell_congr pC pi (.eqRefl r₂))
          (multiply_congr (cell_congr px (.eqRefl k) (.eqRefl zero))
            (cell_congr (matMul_congr (entry_congr pE (.eqRefl k)) pC ph ph ph) (.eqRefl r₂) pj))
      exact rationalEq_of_eq (hS1.eqTrans hS2.eqSymm)
    have hHomo := (sum_homogeneous (Γ := Δ') matMulRegRepRightBody h₃ (cell C₃ i₃ r)
      (pairT x₃ (pairT C₃ (pairT E₃ (pairT h₃ (pairT h₃ (pairT r j₃))))))).eqSymm
    exact rationalEq_trans (rationalEq_of_eq ht1)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hMatR)
        (rationalEq_of_eq (hHomo.eqTrans (hInner.eqTrans (row_sum_at triBody r h₃ data₁).eqSymm))))
  have hFubR : Δ ⊢[PRAAx] termwiseEq (columnSumBody triBody) regRepMatMulColBody h₂ (pairT h₂ data)
      (pairT x₂ (pairT C₂ (pairT E₂ (pairT h₂ (pairT i j))))) := by
    refine .allI (.impI ?_)
    let k : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let u₃ := Syn.shift u₂; let C₃ := Syn.shift C₂
    let h₃ := Syn.shift h₂; let x₃ := Syn.shift x₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let data₁ := Syn.shift data
    let Δ' := lt k h₃ :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt k h₃ := Prf.hyp0
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ h₃ := (Order.shift_lt hj).wk
    have hS₃ : Δ' ⊢[PRAAx] isStarAlg E₃ u₃ C₃ h₃ := by
      simpa only [Δ', E₃, u₃, C₃, h₃, Fm.shift, subst_isStarAlg, Syn.shift] using hS₂.shift.wk
    have hsP : Syn.shift (pairT h₂ data) = pairT h₃ data₁ := by
      simp only [h₃, data₁, Syn.shift, subst_pairT]
    have hsR : Syn.shift (pairT x₂ (pairT C₂ (pairT E₂ (pairT h₂ (pairT i j))))) =
        pairT x₃ (pairT C₃ (pairT E₃ (pairT h₃ (pairT i₃ j₃)))) := by
      simp only [x₃, C₃, E₃, h₃, i₃, j₃, Syn.shift, subst_pairT]
    rw [hsP, hsR, term, term]
    have htCol := column_sum_at (Γ := Δ') triBody k h₃ data₁
    have hInner : Δ' ⊢[PRAAx] column triBody k h₃ data₁ ≐
        scaledSum matMulSumBody h₃ (cell x₃ k zero)
          (pairT C₃ (pairT (matMul (entry E₃ k) C₃ h₃ h₃ h₃) (pairT i₃ j₃))) := by
      refine sum_ext (columnBody triBody) (scaledBody matMulSumBody) h₃ _ _ (.allI (.impI ?_))
      let r : PTm (n + 4) := var 0
      let k₂ := Syn.shift k; let C₄ := Syn.shift C₃; let x₄ := Syn.shift x₃; let E₄ := Syn.shift E₃
      let h₄ := Syn.shift h₃; let i₄ := Syn.shift i₃; let j₄ := Syn.shift j₃; let data₂ := Syn.shift data₁
      let Δ'' := lt r h₄ :: Δ'.map Fm.shift
      have hd2 : data₂ = pairT C₄ (pairT x₄ (pairT E₄ (pairT h₄ (pairT i₄ j₄)))) := by
        simp only [data₂, data₁, data, C₄, C₃, x₄, x₃, E₄, E₃, h₄, h₃, i₄, i₃, j₄, j₃,
          Syn.shift, subst_pairT]
      have hs1 : Syn.shift (pairT k data₁) = pairT k₂ data₂ := by
        simp only [k₂, data₂, Syn.shift, subst_pairT]
      have hs2 : Syn.shift (pairT (cell x₃ k zero) (pairT C₃ (pairT (matMul (entry E₃ k) C₃ h₃ h₃ h₃) (pairT i₃ j₃)))) =
          pairT (cell x₄ k₂ zero) (pairT C₄ (pairT (matMul (entry E₄ k₂) C₄ h₄ h₄ h₄) (pairT i₄ j₄))) := by
        simp only [x₄, k₂, C₄, E₄, h₄, i₄, j₄, Syn.shift, subst_pairT, subst_cell, subst_matMul,
          subst_entry, PTm.subst_zero]
      rw [hs1, hs2, term, term]
      have hS1 : Δ'' ⊢[PRAAx] inst2 (columnBody triBody) r (pairT k₂ data₂) ≐
          multiply (cell C₄ i₄ r) (multiply (cell x₄ k₂ zero) (cell (matMul (entry E₄ k₂) C₄ h₄ h₄ h₄) r j₄)) := by
        refine (column_entry (Γ := Δ'') triBody r k₂ data₂).eqTrans ?_
        rw [hd2]
        simp only [triBody, inst3, subst_multiply, subst_cell, subst_matMul, subst_entry,
          subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have pC := fst_pair (Γ := Δ'') C₄ (pairT x₄ (pairT E₄ (pairT h₄ (pairT i₄ j₄))))
        have p1 := snd_pair (Γ := Δ'') C₄ (pairT x₄ (pairT E₄ (pairT h₄ (pairT i₄ j₄))))
        have px := (congrFst p1).eqTrans (fst_pair x₄ _); have p2 := (congrSnd p1).eqTrans (snd_pair x₄ _)
        have pE := (congrFst p2).eqTrans (fst_pair E₄ _); have p3 := (congrSnd p2).eqTrans (snd_pair E₄ _)
        have ph := (congrFst p3).eqTrans (fst_pair h₄ _); have p4 := (congrSnd p3).eqTrans (snd_pair h₄ _)
        have pi := (congrFst p4).eqTrans (fst_pair i₄ j₄); have pj := (congrSnd p4).eqTrans (snd_pair i₄ j₄)
        exact multiply_congr (cell_congr pC pi (.eqRefl r))
          (multiply_congr (cell_congr px (.eqRefl k₂) (.eqRefl zero))
            (cell_congr (matMul_congr (entry_congr pE (.eqRefl k₂)) pC ph ph ph) (.eqRefl r) pj))
      have hSwap := mul_middle_swap (Γ := Δ'') (cell C₄ i₄ r) (cell x₄ k₂ zero)
        (cell (matMul (entry E₄ k₂) C₄ h₄ h₄ h₄) r j₄)
      have hS2 := (scaled_term (Γ := Δ'') matMulSumBody r (cell x₄ k₂ zero)
        (pairT C₄ (pairT (matMul (entry E₄ k₂) C₄ h₄ h₄ h₄) (pairT i₄ j₄)))).eqTrans
        (multiply_congr (.eqRefl _) (inst2_matMulSumBody C₄ (matMul (entry E₄ k₂) C₄ h₄ h₄ h₄) i₄ j₄ r))
      exact rationalEq_trans (rationalEq_of_eq hS1) (rationalEq_trans hSwap (rationalEq_of_eq hS2.eqSymm))
    have hHomo := sum_homogeneous (Γ := Δ') matMulSumBody h₃ (cell x₃ k zero)
      (pairT C₃ (pairT (matMul (entry E₃ k) C₃ h₃ h₃ h₃) (pairT i₃ j₃)))
    have hMatC := rationalEq_symm (matMul_cell_eq_ratSum C₃ (matMul (entry E₃ k) C₃ h₃ h₃ h₃) h₃ h₃ h₃ i₃ j₃ hi₃ hj₃)
    have hConj := matEq_at (isStarAlg_conj_at hS₃ hk) hi₃ hj₃
    have hEqR := inst2_regRepMatMulColBody (Γ := Δ') x₃ C₃ E₃ h₃ i₃ j₃ k
    exact rationalEq_trans (rationalEq_of_eq (htCol.eqTrans (hInner.eqTrans hHomo)))
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_trans hMatC hConj))
        (rationalEq_of_eq hEqR.eqSymm))
  have hMain : Δ ⊢[PRAAx] rationalEq (cell (regRep E₂ h₂ (algStar C₂ h₂ x₂)) i j)
      (cell (matMul C₂ (matMul (regRep E₂ h₂ x₂) C₂ h₂ h₂ h₂) h₂ h₂ h₂) i j) := by
    unfold algStar
    exact rationalEq_trans hL
      (rationalEq_symm (rationalEq_trans hMul
        (rationalEq_of_eq ((sum_ext matMulSumBody (rowSumBody triBody) h₂ xMat (pairT h₂ data) hFubL).eqTrans
          ((RationalFiniteFubini.fubini triBody h₂ h₂ data).eqTrans
            (sum_ext (columnSumBody triBody) regRepMatMulColBody h₂ (pairT h₂ data)
              (pairT x₂ (pairT C₂ (pairT E₂ (pairT h₂ (pairT i j))))) hFubR))))))
  simpa only [Δ, E₂, C₂, h₂, x₂, i, j, Syn.shift, subst_regRep, subst_algStar, subst_matMul] using hMain

theorem algTrace_star (E u C h x : PTm n) (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] algTrace E h (algStar C h x) ≐ algTrace E h x :=
  (matTrace_congr_matEq (regRep_algStar E u C h x hS)).eqTrans
    (matTrace_conj_invol C (regRep E h x) h (isStarAlg_invol_C hS))

theorem algNorm_star (E u C h x : PTm n) (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] rationalEq (algNorm E h (algStar C h x)) (algNorm E h x) := by
  have hDet1 := rationalEq_trans (determinant_congr_matEq _ _ h (regRep_algStar E u C h x hS))
    (rationalEq_trans (determinant_matMul C (matMul (regRep E h x) C h h h) h)
      (rationalEq_multiply_congr (rationalEq_refl _) (determinant_matMul (regRep E h x) C h)))
  have hSwap := rationalEq_trans hDet1
    (rationalEq_trans (rationalEq_of_eq ((multiply_associative _ _ _).eqSymm.eqTrans
      (multiply_congr (multiply_commutative (determinant C h) (determinant (regRep E h x) h)) (.eqRefl _)) |>.eqTrans
      (multiply_associative _ _ _)))
      (rationalEq_multiply_congr (rationalEq_refl _)
        (rationalEq_trans (rationalEq_symm (determinant_matMul C C h))
          (rationalEq_trans (determinant_congr_matEq _ _ h (isStarAlg_invol_C hS))
            (determinant_identityMat h)))))
  exact rationalEq_trans hSwap (ratEq_mul_one_right (algNorm E h x))

/-- Table body for `basisTraceGram E C h`: `(i, j, (E, C, h)) ↦ tr(L(col_i C) · E_j)`. -/
def basisTraceGramBody : PTm 3 :=
  matTrace
    (matMul
      (regRep (fstT (var 2)) (sndT (sndT (var 2)))
        (colOfMat (fstT (sndT (var 2))) (var 0) (sndT (sndT (var 2)))))
      (entry (fstT (var 2)) (var 1))
      (sndT (sndT (var 2))) (sndT (sndT (var 2))) (sndT (sndT (var 2))))
    (sndT (sndT (var 2)))

/-- Basis trace Gram matrix `T` with `T_{i,j} = tr(e_i* e_j) = tr(L(C_i) · E_j)`. -/
def basisTraceGram (E C h : PTm n) : PTm n :=
  table basisTraceGramBody h h (pairT E (pairT C h))

ipra_subst basisTraceGram [subst_table, subst_pairT]

theorem basisTraceGram_at (E C h i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (basisTraceGram E C h) i j ≐
      matTrace (matMul (regRep E h (colOfMat C i h)) (entry E j) h h h) h := by
  have ht := table_lookup (Γ := Γ) basisTraceGramBody h h (pairT E (pairT C h)) i j hi hj
  have h1 := fst_pair (Γ := Γ) E (pairT C h)
  have h2 := snd_pair (Γ := Γ) E (pairT C h)
  have hC := (congrFst h2).eqTrans (fst_pair C h)
  have hh := (congrSnd h2).eqTrans (snd_pair C h)
  simp only [basisTraceGramBody, subst_matTrace, subst_matMul, subst_regRep, subst_colOfMat,
    subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at ht
  exact ht.eqTrans (matTrace_congr
    (matMul_congr (regRep_congr h1 hh (colOfMat_congr hC (.eqRefl i) hh))
      (entry_congr h1 (.eqRefl j)) hh hh hh) hh)

/-- The basis trace Gram matrix `T_{i,j} = tr(e_i* e_j)` is symmetric: `T_{i,j} = T_{j,i}`. -/
theorem basisTraceGram_symmetric (E u C h : PTm n) (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] symmetric (basisTraceGram E C h) h := by
  refine symmetric_of_matEq_transpose (matEq_intro _ _ h h ?_)
  let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift u)
  let C₂ := Syn.shift (Syn.shift C); let h₂ := Syn.shift (Syn.shift h)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hS₂ : Δ ⊢[PRAAx] isStarAlg E₂ u₂ C₂ h₂ := by
    simpa only [Δ, E₂, u₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isStarAlg, Syn.shift] using
      hS.shift.shift.wk.wk
  have hT := (transpose_lookup (Γ := Δ) (basisTraceGram E₂ C₂ h₂) h₂ h₂ i j hi hj).eqTrans
    (basisTraceGram_at E₂ C₂ h₂ j i hj hi)
  have hR := basisTraceGram_at (Γ := Δ) E₂ C₂ h₂ i j hi hj
  have hCi := isStarAlg_conj_at hS₂ hi
  have hCj := isStarAlg_conj_at hS₂ hj
  have hC2 := isStarAlg_invol_C hS₂
  have hMid : Δ ⊢[PRAAx] matTrace (matMul (regRep E₂ h₂ (colOfMat C₂ j h₂)) (entry E₂ i) h₂ h₂ h₂) h₂ ≐
      matTrace (matMul (regRep E₂ h₂ (colOfMat C₂ i h₂)) (entry E₂ j) h₂ h₂ h₂) h₂ := by
    have p1 := (matTrace_conj_invol C₂
      (matMul (regRep E₂ h₂ (colOfMat C₂ j h₂)) (entry E₂ i) h₂ h₂ h₂) h₂ hC2).eqSymm
    have p2 : Δ ⊢[PRAAx] matEq
        (matMul C₂ (matMul (matMul (regRep E₂ h₂ (colOfMat C₂ j h₂)) (entry E₂ i) h₂ h₂ h₂) C₂ h₂ h₂ h₂) h₂ h₂ h₂)
        (matMul (entry E₂ j) (regRep E₂ h₂ (colOfMat C₂ i h₂)) h₂ h₂ h₂) h₂ h₂ := by
      have a1 := matMul_assoc (Γ := Δ) (regRep E₂ h₂ (colOfMat C₂ j h₂)) (entry E₂ i) C₂ h₂ h₂ h₂ h₂
      have a2 := matMul_congr_left (matMul (entry E₂ i) C₂ h₂ h₂ h₂) h₂ h₂ h₂ (matEq_symm hCj)
      have a3 := matMul_assoc (Γ := Δ) C₂ (matMul (entry E₂ j) C₂ h₂ h₂ h₂) (matMul (entry E₂ i) C₂ h₂ h₂ h₂) h₂ h₂ h₂ h₂
      have b0 := matMul_assoc (Γ := Δ) (entry E₂ j) C₂ (matMul (entry E₂ i) C₂ h₂ h₂ h₂) h₂ h₂ h₂ h₂
      exact matEq_trans (matMul_congr_right C₂ h₂ h₂ h₂ (matEq_trans a1 (matEq_trans a2 a3)))
        (matEq_trans (matEq_symm (matMul_assoc C₂ C₂ _ h₂ h₂ h₂ h₂))
          (matEq_trans (matMul_congr_left _ h₂ h₂ h₂ hC2)
            (matEq_trans (matMul_id_left _ h₂ h₂)
              (matEq_trans b0 (matMul_congr_right (entry E₂ j) h₂ h₂ h₂ hCi)))))
    exact p1.eqTrans ((matTrace_congr_matEq p2).eqTrans
      (matTrace_mul_cyclic (entry E₂ j) (regRep E₂ h₂ (colOfMat C₂ i h₂)) h₂ h₂))
  simpa only [Δ, E₂, C₂, h₂, i, j, Syn.shift, subst_transpose, subst_basisTraceGram] using
    rationalEq_of_eq (hT.eqTrans (hMid.eqTrans hR.eqSymm))

private theorem basisTraceGram_mul_basis_at (E u C h r i j : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E u C h)
    (hr : Γ ⊢[PRAAx] lt r h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (basisTraceGram E C h) (entry E r) h h h) i j)
      (matTrace (matMul (regRep E h (colOfMat C i h))
        (matMul (entry E r) (entry E j) h h h) h h h) h) := by
  have hL := matMul_cell_eq_ratSum (basisTraceGram E C h) (entry E r) h h h i j hi hj
  have hAssoc := isRatAlg_assoc_at hS.andE₁.andE₁ hr hj
  have hTr1 := matTrace_congr_matEq (matMul_congr_right (regRep E h (colOfMat C i h)) h h h hAssoc)
  have hTr2 := hTr1.eqTrans (matTrace_mul_regRep (regRep E h (colOfMat C i h)) E h (colOfMat (entry E r) j h))
  have hExt : Γ ⊢[PRAAx] termwiseEq matMulSumBody matTraceMulRegRepBody h
      (pairT (basisTraceGram E C h) (pairT (entry E r) (pairT i j)))
      (pairT (colOfMat (entry E r) j h) (pairT (regRep E h (colOfMat C i h)) (pairT E h))) := by
    refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let E₁ := Syn.shift E; let C₁ := Syn.shift C; let h₁ := Syn.shift h
    let r₁ := Syn.shift r; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let Δ := lt k h₁ :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] lt k h₁ := Prf.hyp0
    have hi₁ : Δ ⊢[PRAAx] lt i₁ h₁ := (Order.shift_lt hi).wk
    have hsL : Syn.shift (pairT (basisTraceGram E C h) (pairT (entry E r) (pairT i j))) =
        pairT (basisTraceGram E₁ C₁ h₁) (pairT (entry E₁ r₁) (pairT i₁ j₁)) := by
      simp only [E₁, C₁, h₁, r₁, i₁, j₁, Syn.shift, subst_pairT, subst_basisTraceGram, subst_entry]
    have hsR : Syn.shift (pairT (colOfMat (entry E r) j h) (pairT (regRep E h (colOfMat C i h)) (pairT E h))) =
        pairT (colOfMat (entry E₁ r₁) j₁ h₁) (pairT (regRep E₁ h₁ (colOfMat C₁ i₁ h₁)) (pairT E₁ h₁)) := by
      simp only [E₁, r₁, j₁, h₁, C₁, i₁, Syn.shift, subst_pairT, subst_colOfMat, subst_entry, subst_regRep]
    rw [hsL, hsR, term, term]
    have ht1 := (inst2_matMulSumBody (Γ := Δ) (basisTraceGram E₁ C₁ h₁) (entry E₁ r₁) i₁ j₁ k).eqTrans
      (multiply_congr (basisTraceGram_at E₁ C₁ h₁ i₁ k hi₁ hk) (.eqRefl _))
    have ht2 := multiply_commutative (Γ := Δ)
      (matTrace (matMul (regRep E₁ h₁ (colOfMat C₁ i₁ h₁)) (entry E₁ k) h₁ h₁ h₁) h₁)
      (cell (entry E₁ r₁) k j₁)
    have ht3 := multiply_congr (colOfMat_at (Γ := Δ) (entry E₁ r₁) j₁ h₁ k hk).eqSymm
      (.eqRefl (matTrace (matMul (regRep E₁ h₁ (colOfMat C₁ i₁ h₁)) (entry E₁ k) h₁ h₁ h₁) h₁))
    have ht4 := inst2_matTraceMulRegRepBody (Γ := Δ) (colOfMat (entry E₁ r₁) j₁ h₁)
      (regRep E₁ h₁ (colOfMat C₁ i₁ h₁)) E₁ h₁ k
    exact rationalEq_of_eq (ht1.eqTrans (ht2.eqTrans (ht3.eqTrans ht4.eqSymm)))
  exact rationalEq_trans hL (rationalEq_of_eq ((sum_ext matMulSumBody matTraceMulRegRepBody h
    (pairT (basisTraceGram E C h) (pairT (entry E r) (pairT i j)))
    (pairT (colOfMat (entry E r) j h) (pairT (regRep E h (colOfMat C i h)) (pairT E h))) hExt).eqTrans
    hTr2.eqSymm))

/-- Matrix trace reading: `(T · L(x))_{i, j} = tr(L(C_i) · L(x) · E_j)`. -/
theorem basisTraceGram_mul_regRep_at (E u C h x i j : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E u C h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (basisTraceGram E C h) (regRep E h x) h h h) i j)
      (matTrace (matMul (regRep E h (colOfMat C i h))
        (matMul (regRep E h x) (entry E j) h h h) h h h) h) := by
  have hL := matMul_regRep_left_at (basisTraceGram E C h) E h h x i j hi hj
  let M := matMul (entry E j) (regRep E h (colOfMat C i h)) h h h
  have hCyc1 := matTrace_mul_cyclic (Γ := Γ) (regRep E h (colOfMat C i h)) (matMul (regRep E h x) (entry E j) h h h) h h
  have hAssoc1 := matTrace_congr_matEq (Γ := Γ) (matMul_assoc (Γ := Γ) (regRep E h x) (entry E j)
    (regRep E h (colOfMat C i h)) h h h h)
  have hCyc2 := matTrace_mul_cyclic (Γ := Γ) (regRep E h x) M h h
  have hSumR := hCyc1.eqTrans (hAssoc1.eqTrans (hCyc2.eqTrans (matTrace_mul_regRep M E h x)))
  have hExt : Γ ⊢[PRAAx] termwiseEq matMulRegRepLeftBody matTraceMulRegRepBody h
      (pairT x (pairT (basisTraceGram E C h) (pairT E (pairT h (pairT h (pairT i j))))))
      (pairT x (pairT M (pairT E h))) := by
    refine .allI (.impI ?_)
    let r : PTm (n + 1) := var 0
    let E₁ := Syn.shift E; let u₁ := Syn.shift u; let C₁ := Syn.shift C; let h₁ := Syn.shift h
    let x₁ := Syn.shift x; let i₁ := Syn.shift i; let j₁ := Syn.shift j; let M₁ := Syn.shift M
    let Δ := lt r h₁ :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] lt r h₁ := Prf.hyp0
    have hi₁ : Δ ⊢[PRAAx] lt i₁ h₁ := (Order.shift_lt hi).wk
    have hj₁ : Δ ⊢[PRAAx] lt j₁ h₁ := (Order.shift_lt hj).wk
    have hS₁ : Δ ⊢[PRAAx] isStarAlg E₁ u₁ C₁ h₁ := by
      simpa only [Δ, E₁, u₁, C₁, h₁, Fm.shift, subst_isStarAlg, Syn.shift] using hS.shift.wk
    have hM1 : M₁ = matMul (entry E₁ j₁) (regRep E₁ h₁ (colOfMat C₁ i₁ h₁)) h₁ h₁ h₁ := by
      simp only [M₁, M, E₁, j₁, C₁, i₁, h₁, Syn.shift, subst_matMul, subst_entry, subst_regRep, subst_colOfMat]
    have hs1 : Syn.shift (pairT x (pairT (basisTraceGram E C h) (pairT E (pairT h (pairT h (pairT i j)))))) =
        pairT x₁ (pairT (basisTraceGram E₁ C₁ h₁) (pairT E₁ (pairT h₁ (pairT h₁ (pairT i₁ j₁))))) := by
      simp only [x₁, E₁, C₁, h₁, i₁, j₁, Syn.shift, subst_pairT, subst_basisTraceGram]
    have hs2 : Syn.shift (pairT x (pairT M (pairT E h))) = pairT x₁ (pairT M₁ (pairT E₁ h₁)) := by
      simp only [x₁, M₁, E₁, h₁, Syn.shift, subst_pairT]
    rw [hs1, hs2, term, term]
    have hBasis := basisTraceGram_mul_basis_at E₁ u₁ C₁ h₁ r i₁ j₁ hS₁ hr hi₁ hj₁
    have hTrShift : Δ ⊢[PRAAx] matTrace (matMul (regRep E₁ h₁ (colOfMat C₁ i₁ h₁))
          (matMul (entry E₁ r) (entry E₁ j₁) h₁ h₁ h₁) h₁ h₁ h₁) h₁ ≐
        matTrace (matMul M₁ (entry E₁ r) h₁ h₁ h₁) h₁ := by
      have c1 := matTrace_mul_cyclic (Γ := Δ) (regRep E₁ h₁ (colOfMat C₁ i₁ h₁))
        (matMul (entry E₁ r) (entry E₁ j₁) h₁ h₁ h₁) h₁ h₁
      have c2 := matTrace_congr_matEq (Γ := Δ) (matMul_assoc (Γ := Δ) (entry E₁ r) (entry E₁ j₁)
        (regRep E₁ h₁ (colOfMat C₁ i₁ h₁)) h₁ h₁ h₁ h₁)
      have c3 := matTrace_mul_cyclic (Γ := Δ) (entry E₁ r) M₁ h₁ h₁
      rw [hM1] at c3 ⊢
      exact c1.eqTrans (c2.eqTrans c3)
    have hT1 := inst2_matMulRegRepLeftBody (Γ := Δ) x₁ (basisTraceGram E₁ C₁ h₁) E₁ h₁ h₁ i₁ j₁ r
    have hT2 := inst2_matTraceMulRegRepBody (Γ := Δ) x₁ M₁ E₁ h₁ r
    exact rationalEq_trans (rationalEq_of_eq hT1)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_trans hBasis (rationalEq_of_eq hTrShift)))
        (rationalEq_of_eq hT2.eqSymm))
  exact rationalEq_trans hL (rationalEq_of_eq ((sum_ext matMulRegRepLeftBody matTraceMulRegRepBody h
      (pairT x (pairT (basisTraceGram E C h) (pairT E (pairT h (pairT h (pairT i j))))))
      (pairT x (pairT M (pairT E h))) hExt).eqTrans hSumR.eqSymm))

/-- Fundamental `T`-adjoint compatibility: `L(x)ᵀ · T = T · L(x* )` in a commutative `∗`-algebra. -/
theorem basisTraceGram_adjoint_regRep (E u C h x : PTm n) (hS : Γ ⊢[PRAAx] isStarAlg E u C h) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (regRep E h x) h h) (basisTraceGram E C h) h h h)
      (matMul (basisTraceGram E C h) (regRep E h (algStar C h x)) h h h) h h := by
  refine matEq_intro _ _ h h ?_
  let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift u)
  let C₂ := Syn.shift (Syn.shift C); let h₂ := Syn.shift (Syn.shift h); let x₂ := Syn.shift (Syn.shift x)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hS₂ : Δ ⊢[PRAAx] isStarAlg E₂ u₂ C₂ h₂ := by
    simpa only [Δ, E₂, u₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isStarAlg, Syn.shift] using
      hS.shift.shift.wk.wk
  let T₂ := basisTraceGram E₂ C₂ h₂
  have hSym := symmetric_to_matEq_transpose (basisTraceGram_symmetric E₂ u₂ C₂ h₂ hS₂)
  have hTrEq : Δ ⊢[PRAAx] matEq (matMul (transpose (regRep E₂ h₂ x₂) h₂ h₂) T₂ h₂ h₂ h₂)
      (transpose (matMul T₂ (regRep E₂ h₂ x₂) h₂ h₂ h₂) h₂ h₂) h₂ h₂ :=
    matEq_trans (matMul_congr_right (transpose (regRep E₂ h₂ x₂) h₂ h₂) h₂ h₂ h₂ (matEq_symm hSym))
      (matEq_symm (transpose_matMul T₂ (regRep E₂ h₂ x₂) h₂ h₂ h₂))
  have hL1 := rationalEq_trans (matEq_at hTrEq hi hj)
    (rationalEq_of_eq (transpose_lookup (matMul T₂ (regRep E₂ h₂ x₂) h₂ h₂ h₂) h₂ h₂ i j hi hj))
  have hL2 := basisTraceGram_mul_regRep_at E₂ u₂ C₂ h₂ x₂ j i hS₂ hj hi
  have hR := basisTraceGram_mul_regRep_at E₂ u₂ C₂ h₂ (algStar C₂ h₂ x₂) i j hS₂ hi hj
  have hCi := isStarAlg_conj_at hS₂ hi
  have hCj := isStarAlg_conj_at hS₂ hj
  have hC2 := isStarAlg_invol_C hS₂
  have hStar := regRep_algStar E₂ u₂ C₂ h₂ x₂ hS₂
  have hComm : Δ ⊢[PRAAx] matEq (matMul (entry E₂ j) (regRep E₂ h₂ (algStar C₂ h₂ x₂)) h₂ h₂ h₂)
      (matMul (regRep E₂ h₂ (algStar C₂ h₂ x₂)) (entry E₂ j) h₂ h₂ h₂) h₂ h₂ := by
    have hStd := regRep_stdCol E₂ h₂ j hj
    exact matEq_trans (matMul_congr_left (regRep E₂ h₂ (algStar C₂ h₂ x₂)) h₂ h₂ h₂ (matEq_symm hStd))
      (matEq_trans (regRep_comm E₂ u₂ h₂ (stdCol h₂ j) (algStar C₂ h₂ x₂) hS₂.andE₁)
        (matMul_congr_right (regRep E₂ h₂ (algStar C₂ h₂ x₂)) h₂ h₂ h₂ hStd))
  have hTrace : Δ ⊢[PRAAx]
      matTrace (matMul (regRep E₂ h₂ (colOfMat C₂ j h₂)) (matMul (regRep E₂ h₂ x₂) (entry E₂ i) h₂ h₂ h₂) h₂ h₂ h₂) h₂ ≐
      matTrace (matMul (regRep E₂ h₂ (colOfMat C₂ i h₂)) (matMul (regRep E₂ h₂ (algStar C₂ h₂ x₂)) (entry E₂ j) h₂ h₂ h₂) h₂ h₂ h₂) h₂ := by
    let Lx := regRep E₂ h₂ x₂; let Lxs := regRep E₂ h₂ (algStar C₂ h₂ x₂)
    let LCi := regRep E₂ h₂ (colOfMat C₂ i h₂); let LCj := regRep E₂ h₂ (colOfMat C₂ j h₂)
    have p1 := (matTrace_conj_invol C₂ (matMul LCj (matMul Lx (entry E₂ i) h₂ h₂ h₂) h₂ h₂ h₂) h₂ hC2).eqSymm
    have step1 : Δ ⊢[PRAAx] matEq
        (matMul C₂ (matMul (matMul LCj (matMul Lx (entry E₂ i) h₂ h₂ h₂) h₂ h₂ h₂) C₂ h₂ h₂ h₂) h₂ h₂ h₂)
        (matMul (entry E₂ j) (matMul Lxs LCi h₂ h₂ h₂) h₂ h₂ h₂) h₂ h₂ := by
      let X := matMul (matMul Lx (entry E₂ i) h₂ h₂ h₂) C₂ h₂ h₂ h₂
      let EiC := matMul (entry E₂ i) C₂ h₂ h₂ h₂
      let EjC := matMul (entry E₂ j) C₂ h₂ h₂ h₂
      have s1 := matMul_congr_right (Γ := Δ) C₂ h₂ h₂ h₂
        (matMul_assoc LCj (matMul Lx (entry E₂ i) h₂ h₂ h₂) C₂ h₂ h₂ h₂ h₂)
      have s2 := matMul_congr_right (Γ := Δ) C₂ h₂ h₂ h₂ (matMul_congr_left X h₂ h₂ h₂ (matEq_symm hCj))
      have s3 := matMul_congr_right (Γ := Δ) C₂ h₂ h₂ h₂ (matMul_assoc C₂ EjC X h₂ h₂ h₂ h₂)
      have s4 := matEq_symm (matMul_assoc (Γ := Δ) C₂ C₂ (matMul EjC X h₂ h₂ h₂) h₂ h₂ h₂ h₂)
      have s5 := matMul_congr_left (Γ := Δ) (matMul EjC X h₂ h₂ h₂) h₂ h₂ h₂ hC2
      have s6 := matMul_id_left (Γ := Δ) (matMul EjC X h₂ h₂ h₂) h₂ h₂
      have s7 := matMul_assoc (Γ := Δ) (entry E₂ j) C₂ X h₂ h₂ h₂ h₂
      have t1 : Δ ⊢[PRAAx] matEq (matMul C₂ X h₂ h₂ h₂) (matMul Lxs LCi h₂ h₂ h₂) h₂ h₂ := by
        have m1 := matMul_assoc (Γ := Δ) Lx (entry E₂ i) C₂ h₂ h₂ h₂ h₂
        have m2 := matMul_congr_right (Γ := Δ) Lx h₂ h₂ h₂ (matEq_symm (matMul_id_left EiC h₂ h₂))
        have m3 := matMul_congr_right (Γ := Δ) Lx h₂ h₂ h₂ (matMul_congr_left EiC h₂ h₂ h₂ (matEq_symm hC2))
        have m4 := matMul_congr_right (Γ := Δ) Lx h₂ h₂ h₂ (matMul_assoc C₂ C₂ EiC h₂ h₂ h₂ h₂)
        have m5 := matEq_symm (matMul_assoc (Γ := Δ) Lx C₂ (matMul C₂ EiC h₂ h₂ h₂) h₂ h₂ h₂ h₂)
        have f1 := matMul_congr_right C₂ h₂ h₂ h₂
          (matEq_trans m1 (matEq_trans m2 (matEq_trans m3 (matEq_trans m4 m5))))
        have f2 := matEq_symm (matMul_assoc (Γ := Δ) C₂ (matMul Lx C₂ h₂ h₂ h₂)
          (matMul C₂ EiC h₂ h₂ h₂) h₂ h₂ h₂ h₂)
        have f3 := matMul_congr_matEq (matEq_symm hStar) hCi
        exact matEq_trans f1 (matEq_trans f2 f3)
      have comb1 := matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 (matEq_trans s5 (matEq_trans s6 s7)))))
      exact matEq_trans comb1 (matMul_congr_right (entry E₂ j) h₂ h₂ h₂ t1)
    have step2 := (matTrace_congr_matEq step1).eqTrans
      ((matTrace_congr_matEq (matEq_symm (matMul_assoc (Γ := Δ) (entry E₂ j) Lxs LCi h₂ h₂ h₂ h₂))).eqTrans
        ((matTrace_mul_cyclic (Γ := Δ) (matMul (entry E₂ j) Lxs h₂ h₂ h₂) LCi h₂ h₂).eqTrans
          (matTrace_congr_matEq (matMul_congr_right LCi h₂ h₂ h₂ hComm))))
    exact p1.eqTrans step2
  simpa only [Δ, E₂, C₂, h₂, x₂, T₂, i, j, Syn.shift, subst_matMul, subst_transpose,
    subst_regRep, subst_basisTraceGram, subst_algStar] using
    rationalEq_trans hL1 (rationalEq_trans hL2 (rationalEq_trans (rationalEq_of_eq hTrace) (rationalEq_symm hR)))

/-! ## Section 3: Block Trace Form `H₀(G) = (I_v ⊗ T) G`, Block `∗`-Adjoints, Pullbacks, and Determinants -/

/-- Block scalar-extension metric `I_v ⊗ T : (v * h) × (v * h)`. -/
def blockMetric (T v h : PTm n) : PTm n := matKron (identityMat v) T v v h h
ipra_subst blockMetric [subst_matKron, subst_identityMat]

/-- Block trace bilinear form `H₀(G) = (I_v ⊗ T) · G : (v * h) × (v * h)`. -/
def traceForm (T G v h : PTm n) : PTm n := matMul (blockMetric T v h) G (v * h) (v * h) (v * h)
ipra_subst traceForm [subst_matMul, subst_blockMetric, PTm.subst_mul]

/-- Block `∗`-adjoint `(I_v ⊗ T⁻¹) · Bᵀ · (I_u ⊗ T)` of an `(u * h) × (v * h)` matrix `B`. -/
def starAdjoint (T B u v h : PTm n) : PTm n :=
  matMul (matKron (identityMat v) (ratInv T h) v v h h)
    (matMul (transpose B (u * h) (v * h)) (blockMetric T u h) (v * h) (u * h) (u * h))
    (v * h) (v * h) (u * h)
ipra_subst starAdjoint [subst_matMul, subst_matKron, subst_identityMat, subst_ratInv,
  subst_transpose, subst_blockMetric, PTm.subst_mul]

/-- Diagonal weighted trace metric `diagMat v w ⊗ T : (v * h) × (v * h)`. -/
def weightedTraceMetric (w T v h : PTm n) : PTm n := matKron (diagMat v w) T v v h h
ipra_subst weightedTraceMetric [subst_matKron, subst_diagMat]

theorem blk_blockMetric_diag (T v h r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r v) (hc : Γ ⊢[PRAAx] lt c v) (hrc : Γ ⊢[PRAAx] r ≐ c) :
    Γ ⊢[PRAAx] matEq (blk (blockMetric T v h) r c h) T h h :=
  matEq_trans (blk_matKron (identityMat v) T v v h r c hr hc)
    (matEq_trans (matEq_of_eq h h (scaleMat_congr
        (identityMat_diag v r c hr hc hrc) (.eqRefl T) (.eqRefl h) (.eqRefl h)))
      (scaleMat_one T h h))
  where
    scaleMat_congr {s s' A A' M M' N N' : PTm n}
        (hs : Γ ⊢[PRAAx] s ≐ s') (hA : Γ ⊢[PRAAx] A ≐ A')
        (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
        Γ ⊢[PRAAx] scaleMat s A M N ≐ scaleMat s' A' M' N' := by
      ipra_congr (scaleMat (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hs, hA, hM, hN]

theorem blk_blockMetric_off (T v h r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r v) (hc : Γ ⊢[PRAAx] lt c v) (hne : Γ ⊢[PRAAx] neg (r ≐ c)) :
    Γ ⊢[PRAAx] matEq (blk (blockMetric T v h) r c h) (zeroMat h h) h h := by
  refine matEq_trans (blk_matKron (identityMat v) T v v h r c hr hc) ?_
  have hZ : Γ ⊢[PRAAx] matEq (scaleMat (cell (identityMat v) r c) T h h)
      (scaleMat scalarZero T h h) h h :=
    scaleMat_congr_matEq (rationalEq_of_eq (identityMat_off v r c hr hc hne)) (matEq_refl T h h)
  refine matEq_trans hZ (matEq_intro _ _ h h ?_)
  let T₂ := Syn.shift (Syn.shift T); let h₂ := Syn.shift (Syn.shift h)
  let Δ := lt (var 0) h₂ :: lt (var 1) h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 := scaleMat_at (Γ := Δ) scalarZero T₂ h₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have h2 := zeroMat_at (Γ := Δ) h₂ h₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, T₂, h₂, Syn.shift, subst_scaleMat, subst_zeroMat, subst_scalarZero] using
    rationalEq_of_eq ((h1.eqTrans (multiply_zero_left _)).eqTrans h2.eqSymm)

/-- Left multiplication by `I_u ⊗ T` multiplies every `h × h` block on the left by `T`. -/
theorem blk_mul_blockMetric_left (T A u v h r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (matMul (blockMetric T u h) A (u * h) (u * h) (v * h)) r c h)
      (matMul T (blk A r c h) h h h) h h := by
  refine matEq_intro _ _ h h ?_
  let T₂ := Syn.shift (Syn.shift T); let A₂ := Syn.shift (Syn.shift A)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let r₂ := Syn.shift (Syn.shift r); let c₂ := Syn.shift (Syn.shift c)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  let B₂ := blockMetric T₂ u₂ h₂
  let data := blkMulData B₂ A₂ r₂ c₂ h₂ i j
  have hCell := blk_matMul_cell B₂ A₂ u₂ u₂ v₂ h₂ r₂ c₂ i j hr₂ hc₂ hi hj
  have hHit : Δ ⊢[PRAAx] inst2 blkMulBody r₂ data ≐ embed (cell (matMul T₂ (blk A₂ r₂ c₂ h₂) h₂ h₂ h₂) i j) := by
    have hb := blkMulBody_at (Γ := Δ) B₂ A₂ r₂ c₂ h₂ i j r₂
    have hBlk := blk_blockMetric_diag T₂ u₂ h₂ r₂ r₂ hr₂ hr₂ (.eqRefl r₂)
    have hEq := matMul_congr_left (blk A₂ r₂ c₂ h₂) h₂ h₂ h₂ hBlk
    exact hb.eqTrans (embed_equal _ _ (matEq_at hEq hi hj))
  have hZero : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u₂) ⟶ neg (var 0 ≐ Syn.shift r₂) ⟶
      inst2 blkMulBody (var 0) (Syn.shift data) ≐ qzero) := by
    refine .allI (.impI (.impI ?_))
    let k : PTm (n + 3) := var 0
    let T₃ := Syn.shift T₂; let A₃ := Syn.shift A₂; let u₃ := Syn.shift u₂; let h₃ := Syn.shift h₂
    let r₃ := Syn.shift r₂; let c₃ := Syn.shift c₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let B₃ := blockMetric T₃ u₃ h₃
    let Δ' := neg (k ≐ r₃) :: lt k u₃ :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt k u₃ := Prf.hyp1
    have hr₃ : Δ' ⊢[PRAAx] lt r₃ u₃ := (Order.shift_lt hr₂).wk.wk
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk.wk
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ h₃ := (Order.shift_lt hj).wk.wk
    have hsData : Syn.shift data = blkMulData B₃ A₃ r₃ c₃ h₃ i₃ j₃ := by
      simp only [data, B₃, B₂, T₃, A₃, u₃, r₃, c₃, h₃, i₃, j₃, Syn.shift, subst_blkMulData, subst_blockMetric]
    rw [hsData]
    have hb := blkMulBody_at (Γ := Δ') B₃ A₃ r₃ c₃ h₃ i₃ j₃ k
    have hOff := blk_blockMetric_off T₃ u₃ h₃ r₃ k hr₃ hk (ipra_ne_symm Prf.hyp0)
    have hZ := matEq_trans (matMul_congr_left (blk A₃ k c₃ h₃) h₃ h₃ h₃ hOff)
      (matMul_zero_left h₃ h₃ h₃ (blk A₃ k c₃ h₃))
    have hCZ := rationalEq_trans (matEq_at hZ hi₃ hj₃) (rationalEq_of_eq (zeroMat_at h₃ h₃ i₃ j₃ hi₃ hj₃))
    exact hb.eqTrans ((embed_equal _ _ hCZ).eqTrans embed_zero)
  have hSum := qsum_single_term blkMulBody u₂ r₂ data (embed (cell (matMul T₂ (blk A₂ r₂ c₂ h₂) h₂ h₂ h₂) i j))
    hr₂ (embed_canonical _) hHit hZero
  have req := (embed_eq_iff (Γ := Δ) _ _).iffMp (hCell.eqTrans hSum)
  simpa only [Δ, B₂, T₂, A₂, u₂, v₂, h₂, r₂, c₂, i, j, Syn.shift, subst_blk, subst_matMul,
    subst_blockMetric, PTm.subst_mul] using req

/-- Right multiplication by `I_v ⊗ T` multiplies every `h × h` block on the right by `T`. -/
theorem blk_mul_blockMetric_right (A T u v h r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (matMul A (blockMetric T v h) (u * h) (v * h) (v * h)) r c h)
      (matMul (blk A r c h) T h h h) h h := by
  refine matEq_intro _ _ h h ?_
  let A₂ := Syn.shift (Syn.shift A); let T₂ := Syn.shift (Syn.shift T)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let r₂ := Syn.shift (Syn.shift r); let c₂ := Syn.shift (Syn.shift c)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j h₂ :: lt i h₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i h₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j h₂ := Prf.hyp0
  have hr₂ : Δ ⊢[PRAAx] lt r₂ u₂ := by
    simpa only [Δ, r₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] lt c₂ v₂ := by
    simpa only [Δ, c₂, v₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hc.shift.shift.wk.wk
  let B₂ := blockMetric T₂ v₂ h₂
  let data := blkMulData A₂ B₂ r₂ c₂ h₂ i j
  have hCell := blk_matMul_cell A₂ B₂ u₂ v₂ v₂ h₂ r₂ c₂ i j hr₂ hc₂ hi hj
  have hHit : Δ ⊢[PRAAx] inst2 blkMulBody c₂ data ≐ embed (cell (matMul (blk A₂ r₂ c₂ h₂) T₂ h₂ h₂ h₂) i j) := by
    have hb := blkMulBody_at (Γ := Δ) A₂ B₂ r₂ c₂ h₂ i j c₂
    have hBlk := blk_blockMetric_diag T₂ v₂ h₂ c₂ c₂ hc₂ hc₂ (.eqRefl c₂)
    have hEq := matMul_congr_right (blk A₂ r₂ c₂ h₂) h₂ h₂ h₂ hBlk
    exact hb.eqTrans (embed_equal _ _ (matEq_at hEq hi hj))
  have hZero : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift v₂) ⟶ neg (var 0 ≐ Syn.shift c₂) ⟶
      inst2 blkMulBody (var 0) (Syn.shift data) ≐ qzero) := by
    refine .allI (.impI (.impI ?_))
    let k : PTm (n + 3) := var 0
    let A₃ := Syn.shift A₂; let T₃ := Syn.shift T₂; let v₃ := Syn.shift v₂; let h₃ := Syn.shift h₂
    let r₃ := Syn.shift r₂; let c₃ := Syn.shift c₂; let i₃ := Syn.shift i; let j₃ := Syn.shift j
    let B₃ := blockMetric T₃ v₃ h₃
    let Δ' := neg (k ≐ c₃) :: lt k v₃ :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt k v₃ := Prf.hyp1
    have hc₃ : Δ' ⊢[PRAAx] lt c₃ v₃ := (Order.shift_lt hc₂).wk.wk
    have hi₃ : Δ' ⊢[PRAAx] lt i₃ h₃ := (Order.shift_lt hi).wk.wk
    have hj₃ : Δ' ⊢[PRAAx] lt j₃ h₃ := (Order.shift_lt hj).wk.wk
    have hsData : Syn.shift data = blkMulData A₃ B₃ r₃ c₃ h₃ i₃ j₃ := by
      simp only [data, B₃, B₂, A₃, T₃, v₃, r₃, c₃, h₃, i₃, j₃, Syn.shift, subst_blkMulData, subst_blockMetric]
    rw [hsData]
    have hb := blkMulBody_at (Γ := Δ') A₃ B₃ r₃ c₃ h₃ i₃ j₃ k
    have hOff := blk_blockMetric_off T₃ v₃ h₃ k c₃ hk hc₃ Prf.hyp0
    have hZ := matEq_trans (matMul_congr_right (blk A₃ r₃ k h₃) h₃ h₃ h₃ hOff)
      (matMul_zero_right h₃ h₃ h₃ (blk A₃ r₃ k h₃))
    have hCZ := rationalEq_trans (matEq_at hZ hi₃ hj₃) (rationalEq_of_eq (zeroMat_at h₃ h₃ i₃ j₃ hi₃ hj₃))
    exact hb.eqTrans ((embed_equal _ _ hCZ).eqTrans embed_zero)
  have hSum := qsum_single_term blkMulBody v₂ c₂ data (embed (cell (matMul (blk A₂ r₂ c₂ h₂) T₂ h₂ h₂ h₂) i j))
    hc₂ (embed_canonical _) hHit hZero
  have req := (embed_eq_iff (Γ := Δ) _ _).iffMp (hCell.eqTrans hSum)
  simpa only [Δ, B₂, A₂, T₂, u₂, v₂, h₂, r₂, c₂, i, j, Syn.shift, subst_blk, subst_matMul,
    subst_blockMetric, PTm.subst_mul] using req

theorem blk_traceForm (T G v h r c : PTm n) (hr : Γ ⊢[PRAAx] lt r v) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] matEq (blk (traceForm T G v h) r c h) (matMul T (blk G r c h) h h h) h h :=
  blk_mul_blockMetric_left T G v v h r c hr hc

/-- `(a, i), (b, j)` entry of `H₀(G)` equals `tr(e_i* g_{a,b} e_j)` when `G_{a,b} = L(g_{a,b})`. -/
theorem traceForm_entry_eq_trace (E u C G v h a b i j g_ab : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E u C h)
    (ha : Γ ⊢[PRAAx] lt a v) (hb : Γ ⊢[PRAAx] lt b v)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (hGab : Γ ⊢[PRAAx] matEq (blk G a b h) (regRep E h g_ab) h h) :
    Γ ⊢[PRAAx] rationalEq (cell (traceForm (basisTraceGram E C h) G v h) (a * h + i) (b * h + j))
      (matTrace (matMul (regRep E h (colOfMat C i h))
        (matMul (regRep E h g_ab) (entry E j) h h h) h h h) h) := by
  have hAt := rationalEq_of_eq (blk_at (traceForm (basisTraceGram E C h) G v h) a b h i j hi hj).eqSymm
  have hBlk := matEq_at (blk_traceForm (basisTraceGram E C h) G v h a b ha hb) hi hj
  have hMul := matEq_at (matMul_congr_right (basisTraceGram E C h) h h h hGab) hi hj
  have hTr := basisTraceGram_mul_regRep_at E u C h g_ab i j hS hi hj
  exact rationalEq_trans hAt (rationalEq_trans hBlk (rationalEq_trans hMul hTr))

theorem starAdjoint_eq_rectMetricAdjoint (T B u v h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] matEq (starAdjoint T B u v h)
      (rectMetricAdjoint (blockMetric T u h) (blockMetric T v h) B (u * h) (v * h))
      (v * h) (u * h) := by
  have hIdNZ : Γ ⊢[PRAAx] nonzero (determinant (identityMat v) v) :=
    nonzero_of_rationalEq scalar_one_nonzero (determinant_identityMat v)
  have hInv : Γ ⊢[PRAAx] matEq (ratInv (blockMetric T v h) (v * h))
      (matKron (identityMat v) (ratInv T h) v v h h) (v * h) (v * h) :=
    matEq_trans (ratInv_matKron (identityMat v) T v h hIdNZ hT)
      (matKron_congr_matEq (ratInv_identityMat v) (matEq_refl (ratInv T h) h h))
  unfold starAdjoint rectMetricAdjoint
  have h1 := matMul_congr_left (Γ := Γ)
    (matMul (transpose B (u * h) (v * h)) (blockMetric T u h) (v * h) (u * h) (u * h))
    (v * h) (v * h) (u * h) (matEq_symm hInv)
  have h2 := matEq_symm (matMul_assoc (Γ := Γ)
    (ratInv (blockMetric T v h) (v * h)) (transpose B (u * h) (v * h)) (blockMetric T u h)
    (v * h) (v * h) (u * h) (u * h))
  exact matEq_trans h1 h2

theorem blockMetric_mul_starAdjoint (T B u v h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] matEq (matMul (blockMetric T v h) (starAdjoint T B u v h) (v * h) (v * h) (u * h))
      (matMul (transpose B (u * h) (v * h)) (blockMetric T u h) (v * h) (u * h) (u * h))
      (v * h) (u * h) := by
  have hIdNZ : Γ ⊢[PRAAx] nonzero (determinant (identityMat v) v) :=
    nonzero_of_rationalEq scalar_one_nonzero (determinant_identityMat v)
  have hKronId : Γ ⊢[PRAAx] matEq
      (matMul (blockMetric T v h) (matKron (identityMat v) (ratInv T h) v v h h) (v * h) (v * h) (v * h))
      (identityMat (v * h)) (v * h) (v * h) :=
    matEq_trans (matMul_matKron (identityMat v) T (identityMat v) (ratInv T h) v v v h h h)
      (matEq_trans (matKron_congr_matEq (matMul_id_left (identityMat v) v v) (ratInv_mul_right T h hT))
        (matKron_id v h))
  let M := matMul (transpose B (u * h) (v * h)) (blockMetric T u h) (v * h) (u * h) (u * h)
  unfold starAdjoint
  exact matEq_trans (matEq_symm (matMul_assoc (blockMetric T v h)
      (matKron (identityMat v) (ratInv T h) v v h h) M (v * h) (v * h) (v * h) (u * h)))
    (matEq_trans (matMul_congr_left M (v * h) (v * h) (u * h) hKronId) (matMul_id_left M (v * h) (u * h)))

theorem blk_starAdjoint (T B u v h r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r v) (hc : Γ ⊢[PRAAx] lt c u) :
    Γ ⊢[PRAAx] matEq (blk (starAdjoint T B u v h) r c h)
      (matMul (ratInv T h) (matMul (transpose (blk B c r h) h h) T h h h) h h h) h h := by
  let M := matMul (transpose B (u * h) (v * h)) (blockMetric T u h) (v * h) (u * h) (u * h)
  have hLeft : Γ ⊢[PRAAx] matEq
      (blk (matMul (matKron (identityMat v) (ratInv T h) v v h h) M (v * h) (v * h) (u * h)) r c h)
      (matMul (ratInv T h) (blk M r c h) h h h) h h :=
    blk_mul_blockMetric_left (ratInv T h) M v u h r c hr hc
  have hRight : Γ ⊢[PRAAx] matEq (blk M r c h)
      (matMul (transpose (blk B c r h) h h) T h h h) h h :=
    matEq_trans (blk_mul_blockMetric_right (transpose B (u * h) (v * h)) T v u h r c hr hc)
      (matMul_congr_left T h h h (blk_transpose B u v h r c hr hc))
  exact matEq_trans hLeft (matMul_congr_right (ratInv T h) h h h hRight)

/-- On an algebra-valued block matrix `B` (`B_{c, r} = L(x)`), `(B* )_{r, c} = L(x* )`. -/
theorem blk_starAdjoint_regRep (E u₀ C T B u v h r c x : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E u₀ C h)
    (hTeq : Γ ⊢[PRAAx] matEq T (basisTraceGram E C h) h h)
    (hTnz : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hr : Γ ⊢[PRAAx] lt r v) (hc : Γ ⊢[PRAAx] lt c u)
    (hB : Γ ⊢[PRAAx] matEq (blk B c r h) (regRep E h x) h h) :
    Γ ⊢[PRAAx] matEq (blk (starAdjoint T B u v h) r c h) (regRep E h (algStar C h x)) h h := by
  let T₀ := basisTraceGram E C h
  have hInv : Γ ⊢[PRAAx] matEq (ratInv T h) (ratInv T₀ h) h h :=
    ratInv_congr_matEq hTeq hTnz
  have hT₀nz : Γ ⊢[PRAAx] nonzero (determinant T₀ h) :=
    nonzero_of_rationalEq hTnz (rationalEq_symm (determinant_congr_matEq T T₀ h hTeq))
  have h1 := blk_starAdjoint T B u v h r c hr hc
  have h2 := matMul_congr_matEq hInv
    (matMul_congr_matEq (transpose_congr_matEq hB) hTeq)
  have hAdj := matMul_congr_right (ratInv T₀ h) h h h
    (basisTraceGram_adjoint_regRep E u₀ C h x hS)
  have hCancel := matEq_trans (matEq_symm (matMul_assoc (ratInv T₀ h) T₀ (regRep E h (algStar C h x)) h h h h))
    (matEq_trans (matMul_congr_left (regRep E h (algStar C h x)) h h h (ratInv_mul_left T₀ h hT₀nz))
      (matMul_id_left (regRep E h (algStar C h x)) h h))
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans hAdj hCancel))

/-- Symmetry of `H₀(G) = (I_v ⊗ T) · G` from `T = Tᵀ` and blockwise condition `T G_{r,c} = G_{c,r}ᵀ T`. -/
theorem traceForm_symmetric_of_hermitian (T G v h : PTm n)
    (hTsym : Γ ⊢[PRAAx] symmetric T h)
    (hHerm : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift v) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift v)) ⟶
      matEq (matMul (Syn.shift (Syn.shift T))
          (blk (Syn.shift (Syn.shift G)) (var 1) (var 0) (Syn.shift (Syn.shift h)))
          (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)))
        (matMul (transpose (blk (Syn.shift (Syn.shift G)) (var 0) (var 1) (Syn.shift (Syn.shift h)))
            (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)))
          (Syn.shift (Syn.shift T))
          (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h)))
        (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h))))) :
    Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v * h) := by
  refine symmetric_of_matEq_transpose (matEq_of_blk _ _ v v h (.allI (.impI (.allI (.impI ?_)))))
  let T₂ := Syn.shift (Syn.shift T); let G₂ := Syn.shift (Syn.shift G)
  let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r v₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r v₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hTsym₂ : Δ ⊢[PRAAx] matEq (transpose T₂ h₂ h₂) T₂ h₂ h₂ := by
    have hS : Δ ⊢[PRAAx] symmetric T₂ h₂ := by
      simpa only [Δ, T₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_symmetric, Syn.shift] using
        hTsym.shift.shift.wk.wk
    exact symmetric_to_matEq_transpose hS
  have hHerm₂ : Δ ⊢[PRAAx] matEq (matMul T₂ (blk G₂ r c h₂) h₂ h₂ h₂)
      (matMul (transpose (blk G₂ c r h₂) h₂ h₂) T₂ h₂ h₂ h₂) h₂ h₂ := by
    have h1 := hHerm.shift.shift
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
      subst_transpose, subst_blk, Syn.subst_var, up_var_zero, up2_var_one,
      subst_up_shift, subst_up2_shift2] at h1
    have h2 : Δ ⊢[PRAAx] lt r v₂ ⟶ .all (lt (var 0) (Syn.shift v₂) ⟶
        matEq (matMul (Syn.shift T₂) (blk (Syn.shift G₂) (Syn.shift r) (var 0) (Syn.shift h₂))
            (Syn.shift h₂) (Syn.shift h₂) (Syn.shift h₂))
          (matMul (transpose (blk (Syn.shift G₂) (var 0) (Syn.shift r) (Syn.shift h₂))
              (Syn.shift h₂) (Syn.shift h₂))
            (Syn.shift T₂) (Syn.shift h₂) (Syn.shift h₂) (Syn.shift h₂))
          (Syn.shift h₂) (Syn.shift h₂)) := by
      have h1a := h1.allE r
      simp only [Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_transpose,
        subst_blk, Syn.subst_var, up_var_zero, subst_up_shift, Syn.inst_zero, Syn.subst_inst_shift,
        up_inst_var_one] at h1a
      simpa only [Δ, T₂, G₂, v₂, h₂, r, Fm.shift, List.map_map, Function.comp_apply, Syn.shift] using h1a.wk.wk
    have h3 := (h2.impE hr).allE c
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_transpose, subst_blk,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h3
    exact h3.impE hc
  have hL : Δ ⊢[PRAAx] matEq (blk (transpose (traceForm T₂ G₂ v₂ h₂) (v₂ * h₂) (v₂ * h₂)) r c h₂)
      (matMul (transpose (blk G₂ c r h₂) h₂ h₂) T₂ h₂ h₂ h₂) h₂ h₂ :=
    matEq_trans (blk_transpose (traceForm T₂ G₂ v₂ h₂) v₂ v₂ h₂ r c hr hc)
      (matEq_trans (transpose_congr_matEq (blk_traceForm T₂ G₂ v₂ h₂ c r hc hr))
        (matEq_trans (transpose_matMul T₂ (blk G₂ c r h₂) h₂ h₂ h₂)
          (matMul_congr_right (transpose (blk G₂ c r h₂) h₂ h₂) h₂ h₂ h₂ hTsym₂)))
  have hR := blk_traceForm T₂ G₂ v₂ h₂ r c hr hc
  simpa only [Δ, T₂, G₂, v₂, h₂, r, c, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
    subst_lt, subst_matEq, subst_blk, subst_transpose, subst_traceForm, PTm.subst_mul,
    Syn.subst_var, fin_succ_zero_eq_one, Syn.shift] using
    matEq_trans hL (matEq_trans (matEq_symm hHerm₂) (matEq_symm hR))

/-- General pullback of `traceForm`: if `Yᵀ (I_v ⊗ T) = (I_w ⊗ T) B*`, then
`Yᵀ H₀(G) Y = H₀(B* G Y)`. -/
theorem traceForm_pullback (T G Y Bstar v w h : PTm n)
    (hAdj : Γ ⊢[PRAAx] matEq
      (matMul (transpose Y (v * h) (w * h)) (blockMetric T v h) (w * h) (v * h) (v * h))
      (matMul (blockMetric T w h) Bstar (w * h) (w * h) (v * h)) (w * h) (v * h)) :
    Γ ⊢[PRAAx] matEq (metricGram (traceForm T G v h) Y (v * h) (w * h))
      (traceForm T (matMul Bstar (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) w h)
      (w * h) (w * h) := by
  unfold metricGram traceForm
  have p1 := matMul_congr_left (Γ := Γ) Y (w * h) (v * h) (w * h)
    (matEq_symm (matMul_assoc (transpose Y (v * h) (w * h)) (blockMetric T v h) G (w * h) (v * h) (v * h) (v * h)))
  have p2 := matMul_congr_left Y (w * h) (v * h) (w * h) (matMul_congr_left G (w * h) (v * h) (v * h) hAdj)
  have p3 := matMul_congr_left (Γ := Γ) Y (w * h) (v * h) (w * h)
    (matMul_assoc (blockMetric T w h) Bstar G (w * h) (w * h) (v * h) (v * h))
  have p4 := matMul_assoc (Γ := Γ) (blockMetric T w h) (matMul Bstar G (w * h) (v * h) (v * h)) Y
    (w * h) (w * h) (v * h) (w * h)
  have p5 := matMul_congr_right (Γ := Γ) (blockMetric T w h) (w * h) (w * h) (w * h)
    (matMul_assoc Bstar G Y (w * h) (v * h) (v * h) (w * h))
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))

/-- Pullback identity instantiated with the canonical `∗`-adjoint `B* = starAdjoint T Y v w h`. -/
theorem traceForm_pullback_starAdjoint (T G Y v w h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] matEq (metricGram (traceForm T G v h) Y (v * h) (w * h))
      (traceForm T (matMul (starAdjoint T Y v w h) (matMul G Y (v * h) (v * h) (w * h))
        (w * h) (v * h) (w * h)) w h)
      (w * h) (w * h) :=
  traceForm_pullback T G Y (starAdjoint T Y v w h) v w h
    (matEq_symm (blockMetric_mul_starAdjoint T Y v w h hT))

theorem determinant_blockMetric (T v h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockMetric T v h) (v * h)) (power (determinant T h) v) :=
  determinant_matKron_id_left T v h

theorem determinant_traceForm (T G v h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (traceForm T G v h) (v * h))
      (multiply (power (determinant T h) v) (determinant G (v * h))) :=
  rationalEq_trans (determinant_matMul (blockMetric T v h) G (v * h))
    (rationalEq_multiply_congr (determinant_blockMetric T v h) (rationalEq_refl _))

theorem val_determinant_traceForm (p T G v h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hG : Γ ⊢[PRAAx] nonzero (determinant G (v * h))) :
    Γ ⊢[PRAAx] nonzero (determinant (traceForm T G v h) (v * h)) ⋏
      ZT.eq (value p (determinant (traceForm T G v h) (v * h)))
        (ZT.ofNat v * value p (determinant T h) + value p (determinant G (v * h))) := by
  have hpT := RationalPrimeValuation.value_power p (determinant T h) v hp hT
  have hm := value_multiply p (power (determinant T h) v) (determinant G (v * h)) hp hpT.andE₁ hG
  have hc := congr_value p (determinant (traceForm T G v h) (v * h))
    (multiply (power (determinant T h) v) (determinant G (v * h)))
    hp hm.andE₁ (determinant_traceForm T G v h)
  refine .andI hc.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq hc.andE₂, ZT.toZ_eq hm.andE₂]
  simp only [ZT.toZ_add]
  rw [ZT.toZ_eq hpT.andE₂]

theorem determinant_traceForm_gram (T G Y v h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (gramMatrix (traceForm T G v h) Y (v * h)) (v * h))
      (multiply (multiply (power (determinant T h) v) (determinant G (v * h)))
        (multiply (determinant Y (v * h)) (determinant Y (v * h)))) :=
  rationalEq_trans (determinant_gram (traceForm T G v h) Y (v * h))
    (rationalEq_multiply_congr (determinant_traceForm T G v h) (rationalEq_refl _))

theorem weightedTraceMetric_gram_factor (w T D C v h : PTm n)
    (hT : Γ ⊢[PRAAx] matEq T (gramMatrix D C h) h h) :
    Γ ⊢[PRAAx] matEq (weightedTraceMetric w T v h)
      (gramMatrix (matKron (diagMat v w) D v v h h) (matKron (identityMat v) C v v h h) (v * h))
      (v * h) (v * h) := by
  have gLeft : ∀ (H Y m : PTm n), Γ ⊢[PRAAx] matEq (gramMatrix H Y m) (metricGram H Y m m) m m := by
    intro H Y m; unfold gramMatrix metricGram
    exact matEq_symm (matEq_trans
      (matMul_congr_left Y m m m (matEq_matMul_product (transpose Y m m) H m))
      (matEq_matMul_product _ Y m))
  have hDiag : Γ ⊢[PRAAx] matEq (diagMat v w) (gramMatrix (diagMat v w) (identityMat v) v) v v := by
    refine matEq_symm (matEq_trans (gLeft (diagMat v w) (identityMat v) v) ?_)
    unfold metricGram
    exact matEq_trans (matMul_id_right _ v v)
      (matEq_trans (matMul_congr_left (diagMat v w) v v v (transpose_identityMat v))
        (matMul_id_left (diagMat v w) v v))
  exact matEq_trans (matKron_congr_matEq hDiag hT)
    (matEq_symm (gramMatrix_matKron (diagMat v w) D (identityMat v) C v h))

theorem determinant_weightedTraceMetric (w T v h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (weightedTraceMetric w T v h) (v * h))
      (multiply (power (determinant (diagMat v w) v) h) (power (determinant T h) v)) :=
  determinant_matKron (diagMat v w) T v h

theorem ratInv_weightedTraceMetric (w T v h : PTm n)
    (hw : Γ ⊢[PRAAx] nonzero (determinant (diagMat v w) v))
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] matEq (ratInv (weightedTraceMetric w T v h) (v * h))
      (matKron (ratInv (diagMat v w) v) (ratInv T h) v v h h) (v * h) (v * h) :=
  ratInv_matKron (diagMat v w) T v h hw hT

end LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
