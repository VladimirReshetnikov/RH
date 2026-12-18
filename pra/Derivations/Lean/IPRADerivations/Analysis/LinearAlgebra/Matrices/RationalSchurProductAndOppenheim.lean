import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpectralAndTraceBounds

/-!
# Rational Schur Product Theorem, Oppenheim's Inequality, Kronecker PSD Monotonicity,
and Trace-Form Spectral Corollaries

General rational linear algebra module outside `GRH/`:

1. **Section 1 (Hadamard / Schur entrywise product algebra)**:
   defines `matHadamard A B M N` as an `M × N` rational table and proves substitution,
   lookup, congruence, commutativity, associativity, bilinearity (`matAdd`, `matNeg`, `matSub`,
   `scaleMat`, `zeroMat`), transpose compatibility, symmetry preservation, `subMat` restriction,
   and diagonal extraction.
2. **Section 2 (Schur Product Theorem)**:
   identifies rank-1 Hadamard products `(w u uᵀ) ∘ B = w · D_uᵀ B D_u` (`matHadamard_rank1`),
   lifts Cholesky rank-1 decompositions (`RationalSymmetricFactorization.cholesky_sum_identity`)
   by quantifier-free induction (`PRA.qfInd`) to prove `A ∘ B` is PSD when `A` is SPD and `B`
   is PSD (`posSemiDef_matHadamard_of_posDef_left`), eliminates strict definiteness on `A` by
   exact rational `ε`-perturbation (`posSemiDef_matHadamard`), proves strict SPD closure
   `positivePivots_matHadamard` via `rayleigh_lower_inv_trace` and `isDiagMat`, and deduces
   Loewner monotonicity (`loewnerLe_matHadamard_left`, `loewnerLe_matHadamard_right`,
   `loewnerLe_matHadamard`).
3. **Section 3 (Oppenheim's Inequality)**:
   proves `oppenheim_det_ge_det_diagProd` (`det A · ∏ B_{ii} ≤ det(A ∘ B)`) by `(k, 1)` block
   Schur complement reduction subtracting `(blockSchur A k 1)_{0,0}` from the bottom-right entry,
   deduces `oppenheim_det_ge_diagProd_det`, and derives `oppenheim_det_ge_det_mul_det`
   (`det A · det B ≤ det(A ∘ B)`).
4. **Section 4 (Kronecker PSD & Loewner monotonicity)**:
   lifts `positivePivots_matKron` by `ε`-perturbation (`nonneg_of_add_pos_mul_nonneg`) to
   general PSD Kronecker closure `posSemiDef_matKron` and Loewner monotonicity
   (`loewnerLe_matKron_left`, `loewnerLe_matKron_right`, `loewnerLe_matKron`).
5. **Section 5 (`∗`-algebra trace-form spectral & box corollaries)**:
   exports dimension-generic trace-form AM–GM determinant bounds, Rayleigh lower spectral bounds
   on `traceForm` and `weightedTraceMetric`, inverse-trace upper bounds, and change-of-basis
   entry bounds.
6. **Section 6**: `#print axioms` audit on every public theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalSchurProductAndOppenheim

open_ipra
open LeanProofs.IPRA (one two subst_repl_shift)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_sequence subst_entry
  sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody scalar_body_at)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open GaussianScalarColumnSelection (cell_congr)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE
  rationalLE_congr rationalEq_congr reflexive transitive antisymm eq_le)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative add_associative
  multiply_commutative multiply_associative multiply_add multiply_negative positive_product)
open RationalArithmetic (add multiply negative recode subst_add subst_multiply subst_negative
  order_of_representations)
open RationalDivision (subtract subst_subtract subtract_congr divide subst_divide divide_congr
  divide_rationalEq_congr reciprocal subst_reciprocal positive subst_positive
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr
  rationalEq_subtract_congr add_rationalEq_congr multiply_rationalEq_congr
  add_zero_left add_zero_right add_subtract_cancel add_subtract_cancel_left
  subtract_self subtract_zero_right multiply_zero_left multiply_zero_right
  multiply_one_left multiply_one_right positive_nonzero)
open RationalFiniteSum (sum subst_sum term)
open RationalGaussianEmbedding (scalarZero scalarOne embed subst_scalarZero subst_scalarOne
  embed_congr embed_eq_iff embed_zero embed_multiply embed_canonical scalar_zero_represents)
open RationalNormalForm (wellFormed denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixAlgebra (identityMat subst_identityMat identityMat_at identityMat_diag
  identityMat_off diagMat subst_diagMat diagMat_at diagMat_diag diagMat_off
  matMul_diag_left matMul_diag_right
  matEq subst_matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_of_eq
  matMul subst_matMul matMul_cell_embedding matMul_congr matMul_congr_left matMul_congr_right
  matMul_assoc matMul_id_left matMul_id_right
  determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat
  qsum_single_term)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalBlockMatrices (subMat subst_subMat subMat_at
  hcatMat subst_hcatMat hcatMat_left hcatMat_right
  vcatMat subst_vcatMat vcatMat_top vcatMat_bot
  blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg matNeg_at
  matNeg_congr_matEq matAdd subst_matAdd matAdd_at matAdd_congr_matEq matAdd_zero_left
  matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc matMul_zero_left matMul_zero_right
  transpose_zeroMat transpose_identityMat matEq_vcatMat matEq_hcatMat determinant_transpose)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one determinant_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalSmith (isDiagMat isDiagMat_intro isDiagMat_at)
open RationalLocalDefect (matEq_subMat matEq_vcat_subMat)
open RationalLocalExceptional (matMul_add_right matMul_add_left matNeg_eq_scaleMat
  matMul_neg_left matMul_neg_right scaleMat_add scaleMat_neg)
open RationalBlockSchur (blk subst_blk blk_at blk_congr_matEq blockSchur subst_blockSchur
  blockSchur_congr_matEq determinant_blockSchur)
open RationalKroneckerProduct (matKron subst_matKron matKron_at matKron_congr_matEq
  matKron_add_left matKron_add_right matKron_sub_left matKron_sub_right
  matKron_scale_left matKron_scale_right symmetric_matKron determinant_zero)
open RationalSymmetricFactorization (symmetric subst_symmetric symmetric_at
  positivePivots subst_positivePivots positive_pivots_nonzero
  pivotWeight scaledFactor subst_scaledFactor
  choleskyTerm subst_choleskyTerm choleskySum subst_choleskySum
  cholesky_term_at cholesky_sum_identity sum_eq_zero_at
  symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq
  matSub_zero_right matSub_self matAdd_sub_cancel
  matTrace subst_matTrace matTrace_congr_matEq
  metricGram subst_metricGram metricGram_symmetric)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right
  ratInv_congr_matEq ratInv_symmetric
  symmetric_to_matEq_transpose symmetric_of_matEq_transpose
  positive_nonneg positive_reciprocal positive_mul
  rationalLE_of_rationalEq rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right
  rationalLE_add_nonneg rationalLE_mul_nonneg
  bilinearForm subst_bilinearForm quadForm subst_quadForm stdBasisVec subst_stdBasisVec
  quadForm_nonneg pd_diag_positive short_vector_coord_box_bound)
open RationalOrthogonalBasis (positive_of_rationalEq positive_of_le_pos positive_congr
  symmetric_congr_matEq positivePivots_congr_matEq subMat_full)
open RationalPositiveDefiniteEquivalence (posSemiDef subst_posSemiDef posDef subst_posDef
  loewnerLe subst_loewnerLe posSemiDef_at posDef_at loewnerLe_at
  quadForm_congr_matEq quadForm_metricGram quadForm_stdBasisVec quadForm_zero_vec
  quadForm_matAdd_metric quadForm_matSub_metric quadForm_scaleMat quadForm_blockDiagMat
  quadForm_schur_split quadForm_schurLift schurShiftVec schurLiftVec
  symmetric_principal_subMat symmetric_scaleMat symmetric_matAdd symmetric_matSub
  symmetric_blockDiagMat symmetric_of_isDiagMat
  posDef_of_positivePivots posSemiDef_of_positivePivots
  positivePivots_scaleMat positivePivots_matAdd_psd positivePivots_identityMat
  positivePivots_principal_subMat positivePivots_ratInv positivePivots_matKron
  positivePivots_blockMetric positivePivots_weightedTraceMetric
  positivePivots_of_isDiagMat)
open RationalLoewnerAndFischer (determinant_one positive_right_of_mul_pos positive_power
  rationalLE_mul_pos_left rationalLE_cancel_pos_left
  loewnerLe_refl loewnerLe_trans loewnerLe_iff_posSemiDef_matSub loewnerLe_congr_matEq
  loewnerLe_scaleMat loewnerLe_add positivePivots_of_loewnerLe
  positive_determinant_of_positivePivots)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric traceForm subst_traceForm
  weightedTraceMetric subst_weightedTraceMetric
  traceForm_symmetric_of_hermitian determinant_traceForm determinant_traceForm_gram
  weightedTraceMetric_gram_factor determinant_weightedTraceMetric ratInv_weightedTraceMetric)
open RationalSpectralAndTraceBounds (posSemiDef_congr_matEq posSemiDef_metricGram
  nonneg_of_add_pos_mul_nonneg posDef_trace_pos
  diagProd subst_diagProd diagProd_zero diagProd_succ
  hadamard_det_le_diag_prod rayleigh_lower_inv_trace rayleigh_lower_det_trace
  changeOfBasis_entry_sq_le_det_trace det_le_trace_amgm
  ratInv_trace_le_mul_trace_pow_div_det_mul ratInv_trace_le_mul_trace_pow_div_det)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Small Syntax, Rational, and Matrix Helpers -/

@[simp] private theorem subst_zero' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (zero : PTm k) = (zero : PTm l) := by
  simp [PTm.subst_zero]

@[simp] private theorem subst_one' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (one : PTm k) = (one : PTm l) := by
  simp [one, PTm.subst_succ, PTm.subst_zero]

private theorem zero_lt_one : Γ ⊢[PRAAx] lt zero one := le_refl one
private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a := zero_add a
private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a := add_zero a
private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) := le_add_right a b
private theorem ipra_add_one_eq_succ (a : PTm n) : Γ ⊢[PRAAx] a + one ≐ succ a :=
  (add_succ a zero).eqTrans (congrSucc (add_zero a))

private theorem ipra_add_monus_lt {p q i : PTm n} (hpi : Γ ⊢[PRAAx] le p i)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) : Γ ⊢[PRAAx] lt (PTm.monus i p) q :=
  RationalPrimeValuationOrder.le_of_add_le_add_left
    (le_congr ((add_succ p (PTm.monus i p)).eqTrans
      (congrSucc (eq_add_of_le hpi).eqSymm)).eqSymm (.eqRefl (p + q)) hi)

private theorem ipra_add_lt_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt (a + b) (a + c) := by
  have hd := natEq (eq_add_of_le h)
  refine le_of_eq_add (d := monus c (succ b)) ?_
  apply deriveNat
  simp only [Q.mk_add, Q.mk_succ, map_add, map_one] at hd ⊢
  linear_combination hd

private theorem lt_one_eq_zero {j : PTm n} (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] j ≐ zero := by
  have hd := natEq (eq_add_of_le hj)
  have hle : Γ ⊢[PRAAx] le j zero := by
    refine le_of_eq_add (d := monus one (succ j)) ?_
    apply deriveNat
    simp only [one, Q.mk_add, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one] at hd ⊢
    linear_combination hd
  exact le_antisymm hle (zero_le j)

private theorem one_le_mul_of_one_le {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) := positive_product ha hb

private theorem natCode_nonneg (k : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (natCode k) := by
  have hz := scalar_zero_represents (Γ := Γ) one
  have hk := natCode_represents (Γ := Γ) k
  refine order_of_representations scalarZero (natCode k)
    (ZT.ofNat zero) (ZT.ofNat k) one one hz hk (le_refl one) (le_refl one) ?_
  apply LeanProofs.IPRA.zle_of_toZ k
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, one, Q.mk_succ, map_add,
    map_zero, map_one]
  ring

private theorem positive_natCode_of_pos {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] positive (natCode k) := by
  have hr := natCode_represents (Γ := Γ) k
  have he := ZT.toZ_eq hr
  have hNat : Γ ⊢[PRAAx] (numeratorOf (natCode k)).pos ≐
      (numeratorOf (natCode k)).neg + k * denominatorOf (natCode k) := by
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at he
    simp only [ZT.toZ] at he
    apply deriveNat
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
    linear_combination -he
  have hP : Γ ⊢[PRAAx] le one (k * denominatorOf (natCode k)) :=
    positive_product hk (denominator_positive _)
  ipra_le sl hP with natEq hNat

private theorem isDiagMat_diagMat (m d : PTm n) : Γ ⊢[PRAAx] isDiagMat (diagMat m d) m := by
  refine isDiagMat_intro _ _ ?_
  let m₂ := Syn.shift (Syn.shift m); let d₂ := Syn.shift (Syn.shift d)
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h0 : Δ ⊢[PRAAx] _ := diagMat_off m₂ d₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
  simpa only [Δ, m₂, d₂, Syn.shift, subst_diagMat] using rationalEq_of_eq h0

private theorem symmetric_diagMat (m d : PTm n) : Γ ⊢[PRAAx] symmetric (diagMat m d) m :=
  symmetric_of_isDiagMat (diagMat m d) m (isDiagMat_diagMat m d)

private theorem rationalEq_subtract_add_cancel (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract (add a b) b) a := by
  have h1 : Γ ⊢[PRAAx] add (add a b) (negative b) ≐ add a (add b (negative b)) :=
    add_associative a b (negative b)
  have h2 : Γ ⊢[PRAAx] add a (add b (negative b)) ≐ recode a :=
    (add_congr (.eqRefl a) (subtract_self b)).eqTrans (add_zero_right a)
  exact rationalEq_trans (rationalEq_of_eq (h1.eqTrans h2)) (rationalEq_recode a)

private theorem rationalEq_subtract_add_left (a b c : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract (add a b) c) (add (subtract a c) b) := by
  have h : Γ ⊢[PRAAx] add (add a b) (negative c) ≐ add (add a (negative c)) b :=
    (add_associative a b (negative c)).eqTrans
      ((add_congr (.eqRefl a) (add_commutative b (negative c))).eqTrans
        (add_associative a (negative c) b).eqSymm)
  exact rationalEq_of_eq h

private theorem rationalEq_add_zero_left (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add scalarZero a) a :=
  rationalEq_trans (rationalEq_of_eq (add_zero_left a)) (rationalEq_recode a)

private theorem subMat_congr {A A' r0 r0' c0 c0' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r0 ≐ r0') (hc : Γ ⊢[PRAAx] c0 ≐ c0')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0' c0' M' N' := by
  ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hA, hr, hc, hM, hN]
    using [subst_subMat]

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem quadForm_congr_vec {H u₁ u₂ m : PTm n} (hu : Γ ⊢[PRAAx] matEq u₁ u₂ m one) :
    Γ ⊢[PRAAx] rationalEq (quadForm H u₁ m) (quadForm H u₂ m) := by
  unfold quadForm bilinearForm
  have hT := transpose_congr_matEq hu
  have hM : Γ ⊢[PRAAx] _ := matMul_congr_matEq (matMul_congr_left H one m m hT) hu
  exact matEq_at hM zero_lt_one zero_lt_one

private theorem symmetric_identityMat (m : PTm n) : Γ ⊢[PRAAx] symmetric (identityMat m) m :=
  symmetric_of_matEq_transpose (transpose_identityMat m)

private theorem symmetric_zeroMat (m : PTm n) : Γ ⊢[PRAAx] symmetric (zeroMat m m) m :=
  symmetric_of_matEq_transpose (transpose_zeroMat m m)

private theorem positivePivots_zero (H : PTm n) : Γ ⊢[PRAAx] positivePivots H zero := by
  unfold positivePivots
  refine .allI (.impI ?_)
  have hz : (lt (var 0) (Syn.shift (zero : PTm n)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) zero := by
    simpa only [Fm.shift, Syn.shift, subst_zero'] using Prf.hyp0
  exact .botE _ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le _) hz))

private theorem posSemiDef_zeroMat (m : PTm n) : Γ ⊢[PRAAx] posSemiDef (zeroMat m m) m := by
  unfold posSemiDef
  refine .allI ?_
  let m₁ := Syn.shift m
  let q := quadForm (zeroMat m₁ m₁) (var 0) m₁
  have hzMul : (Γ.map Fm.shift) ⊢[PRAAx]
      matEq (matMul (transpose (var 0) m₁ one) (zeroMat m₁ m₁) one m₁ m₁) (zeroMat one m₁) one m₁ :=
    matMul_zero_right one m₁ m₁ (transpose (var 0) m₁ one)
  have hzMul2 : (Γ.map Fm.shift) ⊢[PRAAx]
      matEq (matMul (matMul (transpose (var 0) m₁ one) (zeroMat m₁ m₁) one m₁ m₁) (var 0) one m₁ one)
        (zeroMat one one) one one :=
    matEq_trans (matMul_congr_left (var 0) one m₁ one hzMul)
      (matMul_zero_left one m₁ one (var 0))
  have hCell : (Γ.map Fm.shift) ⊢[PRAAx] rationalEq q (cell (zeroMat one one) zero zero) :=
    matEq_at hzMul2 zero_lt_one zero_lt_one
  have hQ0 : (Γ.map Fm.shift) ⊢[PRAAx] rationalEq q scalarZero :=
    rationalEq_trans hCell (rationalEq_of_eq (zeroMat_at one one zero zero zero_lt_one zero_lt_one))
  simpa only [q, m₁, Syn.shift, subst_zeroMat] using
    rationalLE_of_rationalEq_right (rationalEq_symm hQ0) (reflexive scalarZero)

private theorem quadForm_zeroMat (m v : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (zeroMat m m) v m) scalarZero := by
  have hzMul : Γ ⊢[PRAAx] matEq (matMul (transpose v m one) (zeroMat m m) one m m) (zeroMat one m) one m :=
    matMul_zero_right one m m (transpose v m one)
  have hzMul2 : Γ ⊢[PRAAx]
      matEq (matMul (matMul (transpose v m one) (zeroMat m m) one m m) v one m one)
        (zeroMat one one) one one :=
    matEq_trans (matMul_congr_left v one m one hzMul)
      (matMul_zero_left one m one v)
  exact rationalEq_trans (matEq_at hzMul2 zero_lt_one zero_lt_one)
    (rationalEq_of_eq (zeroMat_at one one zero zero zero_lt_one zero_lt_one))

private theorem posSemiDef_scaleMat (c A m : PTm n)
    (hc : Γ ⊢[PRAAx] rationalLE scalarZero c) (hA : Γ ⊢[PRAAx] posSemiDef A m) :
    Γ ⊢[PRAAx] posSemiDef (scaleMat c A m m) m := by
  unfold posSemiDef
  refine .allI ?_
  let c₁ := Syn.shift c; let A₁ := Syn.shift A; let m₁ := Syn.shift m
  have hc₁ : (Γ.map Fm.shift) ⊢[PRAAx] rationalLE scalarZero c₁ := by
    simpa only [c₁, Fm.shift, Syn.shift, subst_rationalLE, subst_scalarZero] using hc.shift
  have hA₁ : (Γ.map Fm.shift) ⊢[PRAAx] posSemiDef A₁ m₁ := by
    simpa only [A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hA.shift
  have hProd := transitive (natCode_nonneg zero) (RationalNonnegativeFiniteSums.product_nonnegative _ _ hc₁ (posSemiDef_at (v := var 0) hA₁))
  simpa only [c₁, A₁, m₁, Syn.shift, subst_scaleMat] using
    rationalLE_of_rationalEq_right (rationalEq_symm (quadForm_scaleMat c₁ A₁ (var 0) m₁)) hProd

private theorem loewnerLe_of_matSub_posSemiDef (A B m : PTm n)
    (hPSD : Γ ⊢[PRAAx] posSemiDef (matSub B A m m) m) :
    Γ ⊢[PRAAx] loewnerLe A B m :=
  (loewnerLe_iff_posSemiDef_matSub A B m).iffMpr hPSD

private theorem symmetric_congr_dim {A m₁ m₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hSym : Γ ⊢[PRAAx] symmetric A m₁) :
    Γ ⊢[PRAAx] symmetric A m₂ := by
  ipra_eqSubsts (symmetric (var 0) (var 1) : Fm PTm 2) with [.eqRefl A, hm] from hSym
    using [subst_symmetric]

private theorem positivePivots_congr_dim {A m₁ m₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hPos : Γ ⊢[PRAAx] positivePivots A m₁) :
    Γ ⊢[PRAAx] positivePivots A m₂ := by
  ipra_eqSubsts (positivePivots (var 0) (var 1) : Fm PTm 2) with [.eqRefl A, hm] from hPos
    using [subst_positivePivots]

private theorem posSemiDef_congr_dim {A m₁ m₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hPSD : Γ ⊢[PRAAx] posSemiDef A m₁) :
    Γ ⊢[PRAAx] posSemiDef A m₂ := by
  ipra_eqSubsts (posSemiDef (var 0) (var 1) : Fm PTm 2) with [.eqRefl A, hm] from hPSD
    using [subst_posSemiDef]

private theorem matEq_subMat_zero_nested (M m k : PTm n) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] matEq (subMat (subMat M zero zero m m) zero zero k k) (subMat M zero zero k k) k k := by
  refine matEq_intro _ _ k k ?_
  let M₂ := Syn.shift (Syn.shift M); let m₂ := Syn.shift (Syn.shift m); let k₂ := Syn.shift (Syn.shift k)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c k₂ :: lt r k₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hkm₂ : Δ ⊢[PRAAx] le k₂ m₂ := by
    simpa only [Δ, k₂, m₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift, subst_le]
      using hkm.shift.shift.wk.wk
  have hrm : Δ ⊢[PRAAx] lt r m₂ := lt_of_lt_of_le Prf.hyp1 hkm₂
  have hcm : Δ ⊢[PRAAx] lt c m₂ := lt_of_lt_of_le Prf.hyp0 hkm₂
  have hrZ : Δ ⊢[PRAAx] lt (zero + r) m₂ := lt_congr (ipra_zero_add r).eqSymm (.eqRefl m₂) hrm
  have hcZ : Δ ⊢[PRAAx] lt (zero + c) m₂ := lt_congr (ipra_zero_add c).eqSymm (.eqRefl m₂) hcm
  have e1 : Δ ⊢[PRAAx] _ := subMat_at (subMat M₂ zero zero m₂ m₂) zero zero k₂ k₂ r c Prf.hyp1 Prf.hyp0
  have e2 : Δ ⊢[PRAAx] _ := subMat_at M₂ zero zero m₂ m₂ (zero + r) (zero + c) hrZ hcZ
  have e3 : Δ ⊢[PRAAx] _ := cell_congr (.eqRefl M₂)
    ((ipra_zero_add (zero + r)).eqTrans (ipra_zero_add r))
    ((ipra_zero_add (zero + c)).eqTrans (ipra_zero_add c))
  have eR : Δ ⊢[PRAAx] _ := (subMat_at M₂ zero zero k₂ k₂ r c Prf.hyp1 Prf.hyp0).eqTrans
    (cell_congr (.eqRefl M₂) (ipra_zero_add r) (ipra_zero_add c))
  simpa only [Δ, M₂, m₂, k₂, r, c, Syn.shift, subst_subMat, subst_zero'] using
    rationalEq_of_eq ((e1.eqTrans (e2.eqTrans e3)).eqTrans eR.eqSymm)

private theorem matEq_one_by_one (M : PTm n) :
    Γ ⊢[PRAAx] matEq M (scaleMat (cell M zero zero) (identityMat one) one one) one one := by
  refine matEq_intro _ _ one one ?_
  let M₂ := Syn.shift (Syn.shift M)
  let o₂ := Syn.shift (Syn.shift (one : PTm n))
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c o₂ :: lt r o₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr1 : Δ ⊢[PRAAx] lt r one := by simpa only [Δ, o₂, Syn.shift, subst_one'] using (Prf.hyp1 : Δ ⊢[PRAAx] lt r o₂)
  have hc1 : Δ ⊢[PRAAx] lt c one := by simpa only [Δ, o₂, Syn.shift, subst_one'] using (Prf.hyp0 : Δ ⊢[PRAAx] lt c o₂)
  have hr0 := lt_one_eq_zero hr1
  have hc0 := lt_one_eq_zero hc1
  have hS := scaleMat_at (cell M₂ zero zero) (identityMat one) one one r c hr1 hc1
  have hI := identityMat_diag one r c hr1 hc1 (hr0.eqTrans hc0.eqSymm)
  have hR := (hS.eqTrans ((multiply_congr (.eqRefl _) hI).eqTrans (multiply_one_right _))).eqSymm
  have hL := cell_congr (.eqRefl M₂) hr0 hc0
  simpa only [Δ, M₂, o₂, r, c, Syn.shift, subst_scaleMat, subst_identityMat, subst_cell, subst_zero',
    subst_one'] using rationalEq_trans (rationalEq_of_eq hL)
    (rationalEq_trans (rationalEq_symm (rationalEq_recode (cell M₂ zero zero))) (rationalEq_of_eq hR))

private theorem quadForm_one_by_one_id (M : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm M (identityMat one) one) (cell M zero zero) := by
  unfold quadForm bilinearForm
  have hT : Γ ⊢[PRAAx] _ := transpose_identityMat (Γ := Γ) one
  have hL : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left M one one one hT) (matMul_id_left M one one)
  have hAll : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left (identityMat one) one one one hL)
    (matMul_id_right M one one)
  exact matEq_at hAll zero_lt_one zero_lt_one

/-! ## Section 1: Hadamard / Schur Entrywise Product Algebra -/

private def matHadamardBody : PTm 3 :=
  multiply (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 0) (var 1))

/-- Entrywise (Hadamard / Schur) product `A ∘ B` of two `M × N` rational matrices. -/
def matHadamard (A B M N : PTm n) : PTm n := table matHadamardBody M N (pairT A B)

ipra_subst matHadamard [subst_table, subst_pairT]

theorem matHadamard_congr {A A' B B' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] matHadamard A B M N ≐ matHadamard A' B' M' N' := by
  ipra_congr (matHadamard (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hA, hB, hM, hN]

theorem matHadamard_at (A B M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matHadamard A B M N) i j ≐ multiply (cell A i j) (cell B i j) := by
  refine (table_lookup matHadamardBody M N (pairT A B) i j hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 matHadamardBody i j (pairT A B) ≐ _
  simp only [matHadamardBody, inst3, subst_multiply, subst_cell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact multiply_congr (cell_congr (fst_pair A B) (.eqRefl i) (.eqRefl j))
    (cell_congr (snd_pair A B) (.eqRefl i) (.eqRefl j))

theorem matHadamard_congr_matEq {A A' B B' M N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M N) (hB : Γ ⊢[PRAAx] matEq B B' M N) :
    Γ ⊢[PRAAx] matEq (matHadamard A B M N) (matHadamard A' B' M N) M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A); let A₂' := Syn.shift (Syn.shift A')
  let B₂ := Syn.shift (Syn.shift B); let B₂' := Syn.shift (Syn.shift B')
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] matEq A₂ A₂' M₂ N₂ := by
    simpa only [Δ, A₂, A₂', M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] matEq B₂ B₂' M₂ N₂ := by
    simpa only [Δ, B₂, B₂', M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, Syn.shift] using hB.shift.shift.wk.wk
  have eL : Δ ⊢[PRAAx] _ := matHadamard_at A₂ B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have eR : Δ ⊢[PRAAx] _ := matHadamard_at A₂' B₂' M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hm := rationalEq_multiply_congr (matEq_at hA₂ Prf.hyp1 Prf.hyp0) (matEq_at hB₂ Prf.hyp1 Prf.hyp0)
  simpa only [Δ, A₂, A₂', B₂, B₂', M₂, N₂, Syn.shift, subst_matHadamard] using
    rationalEq_trans (rationalEq_of_eq eL) (rationalEq_trans hm (rationalEq_of_eq eR.eqSymm))

theorem matHadamard_comm (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard A B M N) (matHadamard B A M N) M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have eL := matHadamard_at (Γ := Δ) A₂ B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have eR := matHadamard_at (Γ := Δ) B₂ A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, B₂, M₂, N₂, Syn.shift, subst_matHadamard] using
    rationalEq_of_eq ((eL.eqTrans (multiply_commutative _ _)).eqTrans eR.eqSymm)

theorem matHadamard_assoc (A B C M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard (matHadamard A B M N) C M N)
      (matHadamard A (matHadamard B C M N) M N) M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let C₂ := Syn.shift (Syn.shift C); let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c N₂ :: lt r M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have eL1 := matHadamard_at (Γ := Δ) (matHadamard A₂ B₂ M₂ N₂) C₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0
  have eL2 := matHadamard_at (Γ := Δ) A₂ B₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0
  have eR1 := matHadamard_at (Γ := Δ) A₂ (matHadamard B₂ C₂ M₂ N₂) M₂ N₂ r c Prf.hyp1 Prf.hyp0
  have eR2 := matHadamard_at (Γ := Δ) B₂ C₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0
  have eEq := (eL1.eqTrans (multiply_congr eL2 (.eqRefl _))).eqTrans
    ((multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) eR2.eqSymm).eqTrans eR1.eqSymm))
  simpa only [Δ, A₂, B₂, C₂, M₂, N₂, r, c, Syn.shift, subst_matHadamard] using rationalEq_of_eq eEq

theorem matHadamard_add_left (A₁ A₂ B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard (matAdd A₁ A₂ M N) B M N)
      (matAdd (matHadamard A₁ B M N) (matHadamard A₂ B M N) M N) M N := by
  refine matEq_intro _ _ M N ?_
  let A₁' := Syn.shift (Syn.shift A₁); let A₂' := Syn.shift (Syn.shift A₂)
  let B' := Syn.shift (Syn.shift B); let M' := Syn.shift (Syn.shift M); let N' := Syn.shift (Syn.shift N)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c N' :: lt r M' :: Γ.map (Fm.shift ∘ Fm.shift)
  have eL1 := matHadamard_at (Γ := Δ) (matAdd A₁' A₂' M' N') B' M' N' r c Prf.hyp1 Prf.hyp0
  have eL2 := matAdd_at (Γ := Δ) A₁' A₂' M' N' r c Prf.hyp1 Prf.hyp0
  have eR1 := matAdd_at (Γ := Δ) (matHadamard A₁' B' M' N') (matHadamard A₂' B' M' N') M' N' r c Prf.hyp1 Prf.hyp0
  have eR2 := matHadamard_at (Γ := Δ) A₁' B' M' N' r c Prf.hyp1 Prf.hyp0
  have eR3 := matHadamard_at (Γ := Δ) A₂' B' M' N' r c Prf.hyp1 Prf.hyp0
  have eDist : Δ ⊢[PRAAx] multiply (add (cell A₁' r c) (cell A₂' r c)) (cell B' r c) ≐
      add (multiply (cell A₁' r c) (cell B' r c)) (multiply (cell A₂' r c) (cell B' r c)) :=
    (multiply_commutative _ _).eqTrans ((multiply_add (cell B' r c) _ _).eqTrans
      (add_congr (multiply_commutative _ _) (multiply_commutative _ _)))
  have eEq := (eL1.eqTrans (multiply_congr eL2 (.eqRefl _))).eqTrans
    (eDist.eqTrans ((add_congr eR2.eqSymm eR3.eqSymm).eqTrans eR1.eqSymm))
  simpa only [Δ, A₁', A₂', B', M', N', r, c, Syn.shift, subst_matHadamard, subst_matAdd] using
    rationalEq_of_eq eEq

theorem matHadamard_add_right (A B₁ B₂ M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard A (matAdd B₁ B₂ M N) M N)
      (matAdd (matHadamard A B₁ M N) (matHadamard A B₂ M N) M N) M N :=
  matEq_trans (matHadamard_comm A (matAdd B₁ B₂ M N) M N)
    (matEq_trans (matHadamard_add_left B₁ B₂ A M N)
      (matAdd_congr_matEq (matHadamard_comm B₁ A M N) (matHadamard_comm B₂ A M N)))

theorem matHadamard_neg_left (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard (matNeg A M N) B M N)
      (matNeg (matHadamard A B M N) M N) M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c N₂ :: lt r M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have eL := (matHadamard_at (Γ := Δ) (matNeg A₂ M₂ N₂) B₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0).eqTrans
    (multiply_congr (matNeg_at A₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0) (.eqRefl _))
  have eNeg : Δ ⊢[PRAAx] multiply (negative (cell A₂ r c)) (cell B₂ r c) ≐
      negative (multiply (cell A₂ r c) (cell B₂ r c)) :=
    (multiply_commutative _ _).eqTrans ((multiply_negative (cell B₂ r c) (cell A₂ r c)).eqTrans
      (negative_congr (multiply_commutative _ _)))
  have eR := (matNeg_at (Γ := Δ) (matHadamard A₂ B₂ M₂ N₂) M₂ N₂ r c Prf.hyp1 Prf.hyp0).eqTrans
    (negative_congr (matHadamard_at A₂ B₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0))
  simpa only [Δ, A₂, B₂, M₂, N₂, r, c, Syn.shift, subst_matHadamard, subst_matNeg] using
    rationalEq_of_eq ((eL.eqTrans eNeg).eqTrans eR.eqSymm)

theorem matHadamard_sub_left (A₁ A₂ B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard (matSub A₁ A₂ M N) B M N)
      (matSub (matHadamard A₁ B M N) (matHadamard A₂ B M N) M N) M N := by
  unfold matSub
  exact matEq_trans (matHadamard_add_left A₁ (matNeg A₂ M N) B M N)
    (matAdd_congr_matEq (matEq_refl _ M N) (matHadamard_neg_left A₂ B M N))

theorem matHadamard_sub_right (A B₁ B₂ M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard A (matSub B₁ B₂ M N) M N)
      (matSub (matHadamard A B₁ M N) (matHadamard A B₂ M N) M N) M N :=
  matEq_trans (matHadamard_comm A (matSub B₁ B₂ M N) M N)
    (matEq_trans (matHadamard_sub_left B₁ B₂ A M N)
      (matSub_congr_matEq (matHadamard_comm B₁ A M N) (matHadamard_comm B₂ A M N)))

theorem matHadamard_scale_left (s A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard (scaleMat s A M N) B M N)
      (scaleMat s (matHadamard A B M N) M N) M N := by
  refine matEq_intro _ _ M N ?_
  let s₂ := Syn.shift (Syn.shift s)
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c N₂ :: lt r M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have eL := (matHadamard_at (Γ := Δ) (scaleMat s₂ A₂ M₂ N₂) B₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0).eqTrans
    (multiply_congr (scaleMat_at s₂ A₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0) (.eqRefl _))
  have eR := (scaleMat_at (Γ := Δ) s₂ (matHadamard A₂ B₂ M₂ N₂) M₂ N₂ r c Prf.hyp1 Prf.hyp0).eqTrans
    (multiply_congr (.eqRefl s₂) (matHadamard_at A₂ B₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0))
  simpa only [Δ, s₂, A₂, B₂, M₂, N₂, r, c, Syn.shift, subst_matHadamard, subst_scaleMat] using
    rationalEq_of_eq ((eL.eqTrans (multiply_associative _ _ _)).eqTrans eR.eqSymm)

theorem matHadamard_scale_right (s A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard A (scaleMat s B M N) M N)
      (scaleMat s (matHadamard A B M N) M N) M N :=
  matEq_trans (matHadamard_comm A (scaleMat s B M N) M N)
    (matEq_trans (matHadamard_scale_left s B A M N)
      (scaleMat_congr_matEq (rationalEq_refl s) (matHadamard_comm B A M N)))

theorem matHadamard_zero_left (B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard (zeroMat M N) B M N) (zeroMat M N) M N := by
  refine matEq_intro _ _ M N ?_
  let B₂ := Syn.shift (Syn.shift B); let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c N₂ :: lt r M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have eL := (matHadamard_at (Γ := Δ) (zeroMat M₂ N₂) B₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0).eqTrans
    ((multiply_congr (zeroMat_at M₂ N₂ r c Prf.hyp1 Prf.hyp0) (.eqRefl _)).eqTrans
      (multiply_zero_left _))
  have eR := zeroMat_at (Γ := Δ) M₂ N₂ r c Prf.hyp1 Prf.hyp0
  simpa only [Δ, B₂, M₂, N₂, r, c, Syn.shift, subst_matHadamard, subst_zeroMat] using
    rationalEq_of_eq (eL.eqTrans eR.eqSymm)

theorem matHadamard_zero_right (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matHadamard A (zeroMat M N) M N) (zeroMat M N) M N :=
  matEq_trans (matHadamard_comm A (zeroMat M N) M N) (matHadamard_zero_left A M N)

theorem transpose_matHadamard (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matHadamard A B M N) M N)
      (matHadamard (transpose A M N) (transpose B M N) N M) N M := by
  refine matEq_intro _ _ N M ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c M₂ :: lt r N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have eL := (transpose_lookup (Γ := Δ) (matHadamard A₂ B₂ M₂ N₂) M₂ N₂ r c Prf.hyp1 Prf.hyp0).eqTrans
    (matHadamard_at A₂ B₂ M₂ N₂ c r Prf.hyp0 Prf.hyp1)
  have eR := (matHadamard_at (Γ := Δ) (transpose A₂ M₂ N₂) (transpose B₂ M₂ N₂) N₂ M₂ r c
    Prf.hyp1 Prf.hyp0).eqTrans
    (multiply_congr (transpose_lookup A₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0)
      (transpose_lookup B₂ M₂ N₂ r c Prf.hyp1 Prf.hyp0))
  simpa only [Δ, A₂, B₂, M₂, N₂, r, c, Syn.shift, subst_transpose, subst_matHadamard] using
    rationalEq_of_eq (eL.eqTrans eR.eqSymm)

theorem symmetric_matHadamard (A B m : PTm n)
    (hA : Γ ⊢[PRAAx] symmetric A m) (hB : Γ ⊢[PRAAx] symmetric B m) :
    Γ ⊢[PRAAx] symmetric (matHadamard A B m m) m :=
  symmetric_of_matEq_transpose
    (matEq_trans (transpose_matHadamard A B m m)
      (matHadamard_congr_matEq (symmetric_to_matEq_transpose hA) (symmetric_to_matEq_transpose hB)))

theorem matHadamard_subMat (A B r c k l M N : PTm n)
    (hrk : Γ ⊢[PRAAx] le (r + k) M) (hcl : Γ ⊢[PRAAx] le (c + l) N) :
    Γ ⊢[PRAAx] matEq (subMat (matHadamard A B M N) r c k l)
      (matHadamard (subMat A r c k l) (subMat B r c k l) k l) k l := by
  refine matEq_intro _ _ k l ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let r₂ := Syn.shift (Syn.shift r); let c₂ := Syn.shift (Syn.shift c)
  let k₂ := Syn.shift (Syn.shift k); let l₂ := Syn.shift (Syn.shift l)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j l₂ :: lt i k₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hrk₂ : Δ ⊢[PRAAx] le (r₂ + k₂) M₂ := by
    simpa only [Δ, r₂, k₂, M₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift, subst_le,
      PTm.subst_add] using hrk.shift.shift.wk.wk
  have hcl₂ : Δ ⊢[PRAAx] le (c₂ + l₂) N₂ := by
    simpa only [Δ, c₂, l₂, N₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift, subst_le,
      PTm.subst_add] using hcl.shift.shift.wk.wk
  have hri : Δ ⊢[PRAAx] lt (r₂ + i) M₂ := lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hrk₂
  have hcj : Δ ⊢[PRAAx] lt (c₂ + j) N₂ := lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp0) hcl₂
  have eL : Δ ⊢[PRAAx] _ := (subMat_at (matHadamard A₂ B₂ M₂ N₂) r₂ c₂ k₂ l₂ i j Prf.hyp1 Prf.hyp0).eqTrans
    (matHadamard_at A₂ B₂ M₂ N₂ (r₂ + i) (c₂ + j) hri hcj)
  have eR : Δ ⊢[PRAAx] _ := (matHadamard_at (subMat A₂ r₂ c₂ k₂ l₂) (subMat B₂ r₂ c₂ k₂ l₂) k₂ l₂ i j
    Prf.hyp1 Prf.hyp0).eqTrans
    (multiply_congr (subMat_at A₂ r₂ c₂ k₂ l₂ i j Prf.hyp1 Prf.hyp0)
      (subMat_at B₂ r₂ c₂ k₂ l₂ i j Prf.hyp1 Prf.hyp0))
  simpa only [Δ, A₂, B₂, r₂, c₂, k₂, l₂, M₂, N₂, i, j, Syn.shift, subst_subMat, subst_matHadamard] using
    rationalEq_of_eq (eL.eqTrans eR.eqSymm)

theorem matHadamard_diag_entry (A B m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (matHadamard A B m m) i i ≐ multiply (cell A i i) (cell B i i) :=
  matHadamard_at A B m m i i hi hi

/-! ## Section 2: Schur Product Theorem (`posSemiDef`, `positivePivots`, `loewnerLe`) -/

private def colListBody : PTm 2 := cell (var 1) (var 0) zero

/-- List of length `m` containing the column entries `u_{i, 0}` (`i < m`). -/
private def colVecList (u m : PTm n) : PTm n := sequence colListBody m u

ipra_subst colVecList [subst_sequence]

private theorem colVecList_at (u m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (colVecList u m) i ≐ cell u i zero := by
  have h := sequence_decode (x := u) colListBody hi
  simpa only [colVecList, colListBody, inst2, subst_cell, Syn.subst_var, PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- `m × m` diagonal matrix `diag(u_0, …, u_{m-1})` formed from an `m × 1` column vector `u`. -/
def diagFromColVec (u m : PTm n) : PTm n := diagMat m (colVecList u m)

ipra_subst diagFromColVec [subst_diagMat, subst_colVecList]

private theorem diagFromColVec_diag (u m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (heq : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (diagFromColVec u m) i j ≐ cell u i zero :=
  (diagMat_diag m (colVecList u m) i j hi hj heq).eqTrans (colVecList_at u m i hi)

private theorem diagFromColVec_off (u m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (diagFromColVec u m) i j ≐ scalarZero :=
  diagMat_off m (colVecList u m) i j hi hj hne

private theorem transpose_diagFromColVec (u m : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (diagFromColVec u m) m m) (diagFromColVec u m) m m := by
  refine matEq_intro _ _ m m ?_
  let u₂ := Syn.shift (Syn.shift u); let m₂ := Syn.shift (Syn.shift m)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c m₂ :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hTr : Δ ⊢[PRAAx] _ := transpose_lookup (diagFromColVec u₂ m₂) m₂ m₂ r c Prf.hyp1 Prf.hyp0
  have hCell : Δ ⊢[PRAAx] rationalEq (cell (diagFromColVec u₂ m₂) c r) (cell (diagFromColVec u₂ m₂) r c) := by
    refine .orE (eq_or_ne c r) ?_ ?_
    · have e1 : ((c ≐ r) :: Δ) ⊢[PRAAx] _ := diagFromColVec_diag u₂ m₂ c r Prf.hyp0.wk Prf.hyp1.wk Prf.hyp0
      have e2 : ((c ≐ r) :: Δ) ⊢[PRAAx] _ := diagFromColVec_diag u₂ m₂ r c Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0.eqSymm
      exact rationalEq_of_eq (e1.eqTrans ((cell_congr (.eqRefl u₂) Prf.hyp0 (.eqRefl zero)).eqTrans e2.eqSymm))
    · have hne2 : (neg (c ≐ r) :: Δ) ⊢[PRAAx] neg (r ≐ c) :=
        .impI (.impE (Prf.hyp0 : (neg (c ≐ r) :: Δ) ⊢[PRAAx] neg (c ≐ r)).wk Prf.hyp0.eqSymm)
      have e1 : (neg (c ≐ r) :: Δ) ⊢[PRAAx] _ := diagFromColVec_off u₂ m₂ c r Prf.hyp0.wk Prf.hyp1.wk Prf.hyp0
      have e2 : (neg (c ≐ r) :: Δ) ⊢[PRAAx] _ := diagFromColVec_off u₂ m₂ r c Prf.hyp1.wk Prf.hyp0.wk hne2
      exact rationalEq_of_eq (e1.eqTrans e2.eqSymm)
  simpa only [Δ, u₂, m₂, r, c, Syn.shift, subst_transpose, subst_diagFromColVec] using
    rationalEq_trans (rationalEq_of_eq hTr) hCell

private theorem matMul_one_col_row_at (u v M N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul u v M one N) i j) (multiply (cell u i zero) (cell v zero j)) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody zero
      (scalarData (matrix u M one) (matrix v one N) i j) ≐
      embed (multiply (cell u i zero) (cell v zero j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix u M one) (matrix v one N) i j zero
    have hU := matrix_lookup u M one i zero hi zero_lt_one
    have hV := matrix_lookup v one N zero j zero_lt_one hj
    exact hbody.eqTrans ((GaussianRationalSyntheticDivision.qmul_congr hU hV).eqTrans
      (embed_multiply (cell u i zero) (cell v zero j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (one : PTm n)) ⟶ neg (var 0 ≐ Syn.shift zero) ⟶
      inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix u M one) (matrix v one N) i j)) ≐ qzero) := by
    refine .allI (.impI (.impI ?_))
    let k : PTm (n + 1) := var 0
    let o₁ := Syn.shift (one : PTm n); let z₁ := Syn.shift (zero : PTm n)
    let Δ := neg (k ≐ z₁) :: lt k o₁ :: Γ.map Fm.shift
    have hk1 : Δ ⊢[PRAAx] lt k one := by
      simpa only [Δ, o₁, Syn.shift, subst_one'] using (Prf.hyp1 : Δ ⊢[PRAAx] lt k o₁)
    have hk0 : Δ ⊢[PRAAx] k ≐ z₁ := by
      simpa only [z₁, Syn.shift, subst_zero'] using lt_one_eq_zero hk1
    exact .botE _ ((Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ z₁)).impE hk0)
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix u M one) (matrix v one N) one i j ≐
      embed (multiply (cell u i zero) (cell v zero j)) :=
    qsum_single_term scalarBody one zero
      (scalarData (matrix u M one) (matrix v one N) i j)
      (embed (multiply (cell u i zero) (cell v zero j))) zero_lt_one (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding u v M one N i j hi hj).eqTrans hsum)

/-- **Rank-1 Hadamard factorization**: `(w u uᵀ) ∘ B = w · D_uᵀ B D_u`. -/
theorem matHadamard_rank1 (w u B m : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matHadamard (scaleMat w (matMul u (transpose u m one) m one m) m m) B m m)
      (scaleMat w (metricGram B (diagFromColVec u m) m m) m m) m m := by
  refine matEq_intro _ _ m m ?_
  let w₂ := Syn.shift (Syn.shift w); let u₂ := Syn.shift (Syn.shift u)
  let B₂ := Syn.shift (Syn.shift B); let m₂ := Syn.shift (Syn.shift m)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1; have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp0
  let R₂ := matMul u₂ (transpose u₂ m₂ one) m₂ one m₂
  have hL1 := matHadamard_at (Γ := Δ) (scaleMat w₂ R₂ m₂ m₂) B₂ m₂ m₂ i j hi hj
  have hL2 := scaleMat_at (Γ := Δ) w₂ R₂ m₂ m₂ i j hi hj
  have hR1 := matMul_one_col_row_at (Γ := Δ) u₂ (transpose u₂ m₂ one) m₂ m₂ i j hi hj
  have hTr := transpose_lookup (Γ := Δ) u₂ m₂ one zero j zero_lt_one hj
  have hRank : Δ ⊢[PRAAx] rationalEq (cell R₂ i j) (multiply (cell u₂ i zero) (cell u₂ j zero)) :=
    rationalEq_trans hR1 (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq hTr))
  have hLHS : Δ ⊢[PRAAx] rationalEq
      (cell (matHadamard (scaleMat w₂ R₂ m₂ m₂) B₂ m₂ m₂) i j)
      (multiply w₂ (multiply (multiply (cell u₂ i zero) (cell u₂ j zero)) (cell B₂ i j))) :=
    rationalEq_trans (rationalEq_of_eq (hL1.eqTrans (multiply_congr hL2 (.eqRefl _))))
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_multiply_congr (rationalEq_refl w₂) hRank)
        (rationalEq_refl _))
        (rationalEq_of_eq (multiply_associative w₂ _ _)))
  let D₂ := diagFromColVec u₂ m₂
  have hDswap : Δ ⊢[PRAAx] matEq (metricGram B₂ D₂ m₂ m₂)
      (matMul (matMul D₂ B₂ m₂ m₂ m₂) D₂ m₂ m₂ m₂) m₂ m₂ :=
    matMul_congr_left D₂ m₂ m₂ m₂ (matMul_congr_left B₂ m₂ m₂ m₂ (transpose_diagFromColVec u₂ m₂))
  have hDR := matMul_diag_right (Γ := Δ) (matMul D₂ B₂ m₂ m₂ m₂) (colVecList u₂ m₂) m₂ m₂ i j hi hj
  have hDL := matMul_diag_left (Γ := Δ) (colVecList u₂ m₂) B₂ m₂ m₂ i j hi hj
  have hUi := colVecList_at (Γ := Δ) u₂ m₂ i hi
  have hUj := colVecList_at (Γ := Δ) u₂ m₂ j hj
  have hMG : Δ ⊢[PRAAx] rationalEq (cell (metricGram B₂ D₂ m₂ m₂) i j)
      (multiply (multiply (cell u₂ i zero) (cell B₂ i j)) (cell u₂ j zero)) :=
    rationalEq_trans (matEq_at hDswap hi hj)
      (rationalEq_trans hDR (rationalEq_multiply_congr
        (rationalEq_trans hDL (rationalEq_multiply_congr (rationalEq_of_eq hUi) (rationalEq_refl _)))
        (rationalEq_of_eq hUj)))
  have hRHS := rationalEq_trans (rationalEq_of_eq (scaleMat_at w₂ (metricGram B₂ D₂ m₂ m₂) m₂ m₂ i j hi hj))
    (rationalEq_multiply_congr (rationalEq_refl w₂) hMG)
  have hRearr : Δ ⊢[PRAAx] multiply (multiply (cell u₂ i zero) (cell u₂ j zero)) (cell B₂ i j) ≐
      multiply (multiply (cell u₂ i zero) (cell B₂ i j)) (cell u₂ j zero) :=
    (multiply_associative _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) (multiply_commutative (cell u₂ j zero) (cell B₂ i j))).eqTrans
        (multiply_associative _ _ _).eqSymm)
  have hFull := rationalEq_trans hLHS
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl w₂) (rationalEq_of_eq hRearr))
      (rationalEq_symm hRHS))
  simpa only [Δ, w₂, u₂, B₂, m₂, R₂, D₂, i, j, Syn.shift, subst_matHadamard, subst_scaleMat,
    subst_matMul, subst_transpose, subst_metricGram, subst_diagFromColVec, subst_one'] using hFull

/-- Rank-1 Hadamard PSD preservation: `(w u uᵀ) ∘ B` is PSD whenever `0 ≤ w` and `B` is PSD. -/
theorem posSemiDef_matHadamard_rank1 (w u B m : PTm n)
    (hw : Γ ⊢[PRAAx] rationalLE scalarZero w) (hB : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] posSemiDef (matHadamard (scaleMat w (matMul u (transpose u m one) m one m) m m) B m m) m :=
  posSemiDef_congr_matEq (matEq_symm (matHadamard_rank1 w u B m))
    (posSemiDef_scaleMat w (metricGram B (diagFromColVec u m) m m) m hw
      (posSemiDef_metricGram B (diagFromColVec u m) m m hB))

private def choleskyPrefixMatBody : PTm 3 :=
  choleskySum (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

private def choleskyPrefixMat (A m t : PTm n) : PTm n :=
  table choleskyPrefixMatBody m m (pairT A (pairT m t))

ipra_subst choleskyPrefixMat [subst_table, subst_pairT]

private theorem choleskyPrefixMat_at (A m t i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (choleskyPrefixMat A m t) i j ≐ choleskySum A m t i j := by
  refine (table_lookup choleskyPrefixMatBody m m (pairT A (pairT m t)) i j hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 choleskyPrefixMatBody i j (pairT A (pairT m t)) ≐ _
  simp only [choleskyPrefixMatBody, inst3, subst_choleskySum, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have eA : Γ ⊢[PRAAx] fstT (pairT A (pairT m t)) ≐ A := fst_pair A (pairT m t)
  have eM : Γ ⊢[PRAAx] fstT (sndT (pairT A (pairT m t))) ≐ m :=
    (congrFst (snd_pair A (pairT m t))).eqTrans (fst_pair m t)
  have eT : Γ ⊢[PRAAx] sndT (sndT (pairT A (pairT m t))) ≐ t :=
    (congrSnd (snd_pair A (pairT m t))).eqTrans (snd_pair m t)
  ipra_congr (choleskySum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [eA, eM, eT, .eqRefl i, .eqRefl j] using [subst_choleskySum]

private def choleskyRowVec (A m k : PTm n) : PTm n :=
  transpose (subMat (scaledFactor A m) k zero one m) one m

ipra_subst choleskyRowVec [subst_transpose, subst_subMat, subst_scaledFactor, subst_zero', subst_one']

private theorem choleskyRowVec_at (A m k i : PTm n) (_hk : Γ ⊢[PRAAx] lt k m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (choleskyRowVec A m k) i zero ≐ cell (scaledFactor A m) k i := by
  have e1 := transpose_lookup (subMat (scaledFactor A m) k zero one m) one m i zero hi zero_lt_one
  have e2 := subMat_at (scaledFactor A m) k zero one m zero i zero_lt_one hi
  have e3 : Γ ⊢[PRAAx] _ := cell_congr (.eqRefl (scaledFactor A m)) (ipra_add_zero k) (ipra_zero_add i)
  exact e1.eqTrans (e2.eqTrans e3)

private theorem choleskyPrefixMat_zero (A m : PTm n) :
    Γ ⊢[PRAAx] matEq (choleskyPrefixMat A m zero) (zeroMat m m) m m := by
  refine matEq_intro _ _ m m ?_
  let A₂ := Syn.shift (Syn.shift A); let m₂ := Syn.shift (Syn.shift m)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c m₂ :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have e1 : Δ ⊢[PRAAx] _ := choleskyPrefixMat_at A₂ m₂ zero r c Prf.hyp1 Prf.hyp0
  have e2 := sum_eq_zero_at (Γ := Δ) RationalSymmetricFactorization.choleskyTermBody
    (RationalSymmetricFactorization.choleskyData A₂ m₂ r c)
  have eZ := zeroMat_at (Γ := Δ) m₂ m₂ r c Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, m₂, r, c, Syn.shift, subst_choleskyPrefixMat, subst_zeroMat, subst_zero'] using
    rationalEq_trans (rationalEq_of_eq e1) (rationalEq_trans e2 (rationalEq_of_eq eZ.eqSymm))

private theorem choleskyPrefixMat_succ (A m k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] matEq (choleskyPrefixMat A m (succ k))
      (matAdd (choleskyPrefixMat A m k)
        (scaleMat (natCode (inst2 pivotWeight k (pairT A m)))
          (matMul (choleskyRowVec A m k) (transpose (choleskyRowVec A m k) m one) m one m) m m) m m) m m := by
  refine matEq_intro _ _ m m ?_
  let A₂ := Syn.shift (Syn.shift A); let m₂ := Syn.shift (Syn.shift m); let k₂ := Syn.shift (Syn.shift k)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hk₂ : Δ ⊢[PRAAx] lt k₂ m₂ := by
    simpa only [Δ, k₂, m₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift, subst_lt]
      using hk.shift.shift.wk.wk
  have eL : Δ ⊢[PRAAx] _ := (choleskyPrefixMat_at A₂ m₂ (succ k₂) i j Prf.hyp1 Prf.hyp0).eqTrans
    ((RationalFiniteSum.sum_succ RationalSymmetricFactorization.choleskyTermBody k₂
        (RationalSymmetricFactorization.choleskyData A₂ m₂ i j)).eqTrans
      (add_congr (.eqRefl _) (cholesky_term_at A₂ m₂ i j k₂)))
  let w₂ := natCode (inst2 pivotWeight k₂ (pairT A₂ m₂))
  let u₂ := choleskyRowVec A₂ m₂ k₂
  let R₂ := matMul u₂ (transpose u₂ m₂ one) m₂ one m₂
  have eRank1 := matMul_one_col_row_at (Γ := Δ) u₂ (transpose u₂ m₂ one) m₂ m₂ i j Prf.hyp1 Prf.hyp0
  have eTr := transpose_lookup (Γ := Δ) u₂ m₂ one zero j zero_lt_one Prf.hyp0
  have eUi := choleskyRowVec_at A₂ m₂ k₂ i hk₂ Prf.hyp1
  have eUj := choleskyRowVec_at A₂ m₂ k₂ j hk₂ Prf.hyp0
  have hCellR : Δ ⊢[PRAAx] rationalEq (cell (scaleMat w₂ R₂ m₂ m₂) i j) (choleskyTerm A₂ m₂ i j k₂) := by
    have hs := scaleMat_at (Γ := Δ) w₂ R₂ m₂ m₂ i j Prf.hyp1 Prf.hyp0
    have hM := rationalEq_trans eRank1
      (rationalEq_multiply_congr (rationalEq_of_eq eUi) (rationalEq_of_eq (eTr.eqTrans eUj)))
    have hW := rationalEq_trans (rationalEq_of_eq hs)
      (rationalEq_multiply_congr (rationalEq_refl w₂) hM)
    unfold choleskyTerm
    exact rationalEq_trans hW (rationalEq_of_eq (multiply_associative _ _ _).eqSymm)
  have eAdd := matAdd_at (Γ := Δ) (choleskyPrefixMat A₂ m₂ k₂) (scaleMat w₂ R₂ m₂ m₂) m₂ m₂ i j
    Prf.hyp1 Prf.hyp0
  have eSumP : Δ ⊢[PRAAx] _ := rationalEq_of_eq (choleskyPrefixMat_at A₂ m₂ k₂ i j Prf.hyp1 Prf.hyp0)
  have hR := rationalEq_trans (rationalEq_of_eq eAdd) (rationalEq_add_congr eSumP hCellR)
  have hGoal : Δ ⊢[PRAAx] rationalEq (cell (choleskyPrefixMat A₂ m₂ (succ k₂)) i j)
      (cell (matAdd (choleskyPrefixMat A₂ m₂ k₂) (scaleMat w₂ R₂ m₂ m₂) m₂ m₂) i j) :=
    rationalEq_trans (rationalEq_of_eq eL) (rationalEq_symm hR)
  simpa only [Δ, A₂, m₂, k₂, w₂, u₂, R₂, i, j, Syn.shift, subst_choleskyPrefixMat, subst_matAdd,
    subst_scaleMat, subst_matMul, subst_transpose, subst_choleskyRowVec, subst_natCode,
    subst_inst2, subst_pairT, subst_zero', subst_one', PTm.subst_succ] using hGoal

private theorem choleskyPrefixMat_full (A m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] matEq (choleskyPrefixMat A m m) A m m := by
  refine matEq_intro _ _ m m ?_
  let A₂ := Syn.shift (Syn.shift A); let m₂ := Syn.shift (Syn.shift m)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSym₂ : Δ ⊢[PRAAx] symmetric A₂ m₂ := by
    simpa only [Δ, A₂, m₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift, subst_symmetric]
      using hSym.shift.shift.wk.wk
  have hPos₂ : Δ ⊢[PRAAx] positivePivots A₂ m₂ := by
    simpa only [Δ, A₂, m₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift, subst_positivePivots]
      using hPos.shift.shift.wk.wk
  have e1 : Δ ⊢[PRAAx] _ := choleskyPrefixMat_at A₂ m₂ m₂ i j Prf.hyp1 Prf.hyp0
  have e2 := cholesky_sum_identity A₂ m₂ i j hSym₂ hPos₂ Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, m₂, i, j, Syn.shift, subst_choleskyPrefixMat] using
    rationalEq_trans (rationalEq_of_eq e1) e2

/-- **Schur Product Theorem (SPD × PSD → PSD)**:
for symmetric `A` with positive pivots (`positivePivots A m`) and PSD `B`,
the Hadamard product `matHadamard A B m m` is PSD. -/
theorem posSemiDef_matHadamard_of_posDef_left (A B m : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPosA : Γ ⊢[PRAAx] positivePivots A m)
    (hPSDB : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] posSemiDef (matHadamard A B m m) m := by
  unfold posSemiDef
  refine .allI ?_
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m; let v : PTm (n + 1) := var 0
  let Δ₀ := Γ.map Fm.shift
  have hSym₁ : Δ₀ ⊢[PRAAx] symmetric A₁ m₁ := by
    simpa only [Δ₀, A₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSymA.shift
  have hPos₁ : Δ₀ ⊢[PRAAx] positivePivots A₁ m₁ := by
    simpa only [Δ₀, A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPosA.shift
  have hB₁ : Δ₀ ⊢[PRAAx] posSemiDef B₁ m₁ := by
    simpa only [Δ₀, B₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSDB.shift
  let A₂ := Syn.shift A₁; let B₂ := Syn.shift B₁; let m₂ := Syn.shift m₁; let v₂ := Syn.shift v
  let P : Fm PTm ((n + 1) + 1) :=
    le (var 0) m₂ ⟶
      rationalLE scalarZero (quadForm (matHadamard (choleskyPrefixMat A₂ m₂ (var 0)) B₂ m₂ m₂) v₂ m₂)
  have hAll : Δ₀ ⊢[PRAAx] P.subst (Syn.inst m₁) := (PRA.qfInd (Γ := Δ₀) P ⟨trivial, trivial⟩
    (by
      simp only [P, A₂, B₂, m₂, v₂, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
        subst_quadForm, subst_matHadamard, subst_choleskyPrefixMat, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      have hz := matHadamard_congr_matEq (choleskyPrefixMat_zero (Γ := le zero m₁ :: Δ₀) A₁ m₁)
        (matEq_refl B₁ m₁ m₁)
      have hz0 := matEq_trans hz (matHadamard_zero_left B₁ m₁ m₁)
      exact posSemiDef_at (v := v) (posSemiDef_congr_matEq (matEq_symm hz0)
        (posSemiDef_zeroMat (Γ := le zero m₁ :: Δ₀) m₁)))
    (by
      simp only [P, A₂, B₂, m₂, v₂, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
        subst_quadForm, subst_matHadamard, subst_choleskyPrefixMat, PTm.subst_succ,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k : PTm ((n + 1) + 1) := var 0
      let Δ := le (succ k) m₂ :: P :: Δ₀.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k m₂ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] rationalLE scalarZero
          (quadForm (matHadamard (choleskyPrefixMat A₂ m₂ k) B₂ m₂ m₂) v₂ m₂) :=
        Prf.hyp1.impE (le_of_lt hk)
      have hB₂ : Δ ⊢[PRAAx] posSemiDef B₂ m₂ := by
        simpa only [Δ, B₂, m₂, Fm.shift, Syn.shift, subst_posSemiDef] using hB₁.shift.wk.wk
      let w₂ := natCode (inst2 pivotWeight k (pairT A₂ m₂))
      let u₂ := choleskyRowVec A₂ m₂ k
      let R₂ := scaleMat w₂ (matMul u₂ (transpose u₂ m₂ one) m₂ one m₂) m₂ m₂
      have hRank := posSemiDef_matHadamard_rank1 w₂ u₂ B₂ m₂ (natCode_nonneg _) hB₂
      have hStepEq := matEq_trans
        (matHadamard_congr_matEq (choleskyPrefixMat_succ A₂ m₂ k hk) (matEq_refl B₂ m₂ m₂))
        (matHadamard_add_left (choleskyPrefixMat A₂ m₂ k) R₂ B₂ m₂ m₂)
      have hQeq := quadForm_congr_matEq (u := v₂) hStepEq
      have hQadd : Δ ⊢[PRAAx] _ := quadForm_matAdd_metric
        (matHadamard (choleskyPrefixMat A₂ m₂ k) B₂ m₂ m₂) (matHadamard R₂ B₂ m₂ m₂) v₂ m₂
      exact rationalLE_of_rationalEq_right (rationalEq_symm (rationalEq_trans hQeq hQadd))
        (rationalLE_of_rationalEq_left (rationalEq_add_zero_left scalarZero)
          (rationalLE_add_nonneg ih (posSemiDef_at (v := v₂) hRank))))).allE m₁
  have hAll' : Δ₀ ⊢[PRAAx] le m₁ m₁ ⟶
      rationalLE scalarZero (quadForm (matHadamard (choleskyPrefixMat A₁ m₁ m₁) B₁ m₁ m₁) v m₁) := by
    simpa only [P, A₂, B₂, m₂, v₂, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
      subst_quadForm, subst_matHadamard, subst_choleskyPrefixMat,
      Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll
  have hm := hAll'.impE (le_refl (Γ := Δ₀) m₁)
  have hFull := matHadamard_congr_matEq (choleskyPrefixMat_full A₁ m₁ hSym₁ hPos₁) (matEq_refl B₁ m₁ m₁)
  have hRes := rationalLE_of_rationalEq_right (quadForm_congr_matEq (u := v) hFull) hm
  simpa only [Δ₀, A₁, B₁, m₁, v, Syn.shift, subst_matHadamard] using hRes

/-- **Schur Product Theorem (general PSD × PSD → PSD)**:
if `A` is symmetric PSD and `B` is PSD (`posSemiDef`), then `A ∘ B` is PSD. -/
theorem posSemiDef_matHadamard (A B m : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPSDA : Γ ⊢[PRAAx] posSemiDef A m)
    (hPSDB : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] posSemiDef (matHadamard A B m m) m := by
  unfold posSemiDef
  refine .allI ?_
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m; let v : PTm (n + 1) := var 0
  let Δ := Γ.map Fm.shift
  have hSym₁ : Δ ⊢[PRAAx] symmetric A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSymA.shift
  have hPSDA₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSDA.shift
  have hB₁ : Δ ⊢[PRAAx] posSemiDef B₁ m₁ := by
    simpa only [Δ, B₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSDB.shift
  let M_AB := matHadamard A₁ B₁ m₁ m₁
  let M_IB := matHadamard (identityMat m₁) B₁ m₁ m₁
  let a := quadForm M_AB v m₁
  let c := quadForm M_IB v m₁
  have hc : Δ ⊢[PRAAx] rationalLE scalarZero c :=
    posSemiDef_at (v := v) (posSemiDef_matHadamard_of_posDef_left (identityMat m₁) B₁ m₁
      (symmetric_identityMat m₁) (positivePivots_identityMat m₁) hB₁)
  have hElim := nonneg_of_add_pos_mul_nonneg (a := a) (c := c) hc (fun ε hEps => by
    let Δ' := positive (negative a) :: Δ
    let A_eps := matAdd A₁ (scaleMat ε (identityMat m₁) m₁ m₁) m₁ m₁
    have hEpsSym : Δ' ⊢[PRAAx] symmetric (scaleMat ε (identityMat m₁) m₁ m₁) m₁ :=
      symmetric_scaleMat ε (identityMat m₁) m₁ (symmetric_identityMat m₁)
    have hEpsPos : Δ' ⊢[PRAAx] positivePivots (scaleMat ε (identityMat m₁) m₁ m₁) m₁ :=
      positivePivots_scaleMat ε (identityMat m₁) m₁ hEps
        (symmetric_identityMat m₁) (positivePivots_identityMat m₁)
    have hAddPos : Δ' ⊢[PRAAx] positivePivots A_eps m₁ :=
      positivePivots_congr_matEq (matAdd_comm (scaleMat ε (identityMat m₁) m₁ m₁) A₁ m₁ m₁)
        (positivePivots_matAdd_psd (scaleMat ε (identityMat m₁) m₁ m₁) A₁ m₁
          hEpsSym hEpsPos hSym₁.wk hPSDA₁.wk)
    have hAddSym := symmetric_matAdd A₁ (scaleMat ε (identityMat m₁) m₁ m₁) m₁ hSym₁.wk hEpsSym
    have hHadPSD := posSemiDef_matHadamard_of_posDef_left A_eps B₁ m₁ hAddSym hAddPos hB₁.wk
    have hQnonneg := posSemiDef_at (v := v) hHadPSD
    have hMatEq : Δ' ⊢[PRAAx] matEq (matHadamard A_eps B₁ m₁ m₁)
        (matAdd M_AB (scaleMat ε M_IB m₁ m₁) m₁ m₁) m₁ m₁ :=
      matEq_trans (matHadamard_add_left A₁ (scaleMat ε (identityMat m₁) m₁ m₁) B₁ m₁ m₁)
        (matAdd_congr_matEq (matEq_refl M_AB m₁ m₁) (matHadamard_scale_left ε (identityMat m₁) B₁ m₁ m₁))
    have hQeq := rationalEq_trans (quadForm_congr_matEq (u := v) hMatEq)
      (rationalEq_trans (quadForm_matAdd_metric M_AB (scaleMat ε M_IB m₁ m₁) v m₁)
        (rationalEq_add_congr (rationalEq_refl a) (quadForm_scaleMat ε M_IB v m₁)))
    exact rationalLE_of_rationalEq_right hQeq hQnonneg)
  simpa only [Δ, M_AB, a, A₁, B₁, m₁, v, Syn.shift, subst_matHadamard] using hElim

private theorem positivePivots_diag_pos_hadamard (c B m : PTm n)
    (hc : Γ ⊢[PRAAx] positive c) (hSymB : Γ ⊢[PRAAx] symmetric B m)
    (hPosB : Γ ⊢[PRAAx] positivePivots B m) :
    Γ ⊢[PRAAx] positivePivots (matHadamard (scaleMat c (identityMat m) m m) B m m) m := by
  let D := matHadamard (scaleMat c (identityMat m) m m) B m m
  have hDiag : Γ ⊢[PRAAx] isDiagMat D m := by
    refine isDiagMat_intro D m ?_
    let c₂ := Syn.shift (Syn.shift c); let B₂ := Syn.shift (Syn.shift B); let m₂ := Syn.shift (Syn.shift m)
    let r : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
    let Δ := neg (r ≐ j) :: lt j m₂ :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have e1 := matHadamard_at (Γ := Δ) (scaleMat c₂ (identityMat m₂) m₂ m₂) B₂ m₂ m₂ r j Prf.hyp1.wk Prf.hyp0.wk
    have e2 := scaleMat_at (Γ := Δ) c₂ (identityMat m₂) m₂ m₂ r j Prf.hyp1.wk Prf.hyp0.wk
    have e3 := identityMat_off (Γ := Δ) m₂ r j Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
    have eZero := e1.eqTrans ((multiply_congr (e2.eqTrans ((multiply_congr (.eqRefl c₂) e3).eqTrans
      (multiply_zero_right c₂))) (.eqRefl _)).eqTrans (multiply_zero_left _))
    simpa only [Δ, D, c₂, B₂, m₂, r, j, Syn.shift, subst_matHadamard, subst_scaleMat, subst_identityMat]
      using rationalEq_of_eq eZero
  have hPosDiag : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      positive (cell (Syn.shift D) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let i : PTm (n + 1) := var 0
    let c₁ := Syn.shift c; let B₁ := Syn.shift B; let m₁ := Syn.shift m
    let Δ := lt i m₁ :: Γ.map Fm.shift
    have hc₁ : Δ ⊢[PRAAx] positive c₁ := by
      simpa only [Δ, c₁, Fm.shift, Syn.shift, subst_positive] using hc.shift.wk
    have hSym₁ : Δ ⊢[PRAAx] symmetric B₁ m₁ := by
      simpa only [Δ, B₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSymB.shift.wk
    have hPos₁ : Δ ⊢[PRAAx] positivePivots B₁ m₁ := by
      simpa only [Δ, B₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPosB.shift.wk
    have hbPos := (pd_diag_positive B₁ m₁ i hSym₁ hPos₁ Prf.hyp0).andE₁
    have e1 := matHadamard_at (Γ := Δ) (scaleMat c₁ (identityMat m₁) m₁ m₁) B₁ m₁ m₁ i i Prf.hyp0 Prf.hyp0
    have e2 := scaleMat_at (Γ := Δ) c₁ (identityMat m₁) m₁ m₁ i i Prf.hyp0 Prf.hyp0
    have e3 := identityMat_diag (Γ := Δ) m₁ i i Prf.hyp0 Prf.hyp0 (.eqRefl i)
    have hEq : Δ ⊢[PRAAx] rationalEq (cell (Syn.shift D) i i) (multiply c₁ (cell B₁ i i)) := by
      have e3' := e2.eqTrans ((multiply_congr (.eqRefl c₁) e3).eqTrans (multiply_one_right c₁))
      have h1 : Δ ⊢[PRAAx] rationalEq (cell (Syn.shift D) i i) (multiply (recode c₁) (cell B₁ i i)) := by
        simpa only [D, c₁, B₁, m₁, Syn.shift, subst_matHadamard, subst_scaleMat, subst_identityMat] using
          rationalEq_of_eq (e1.eqTrans (multiply_congr e3' (.eqRefl _)))
      exact rationalEq_trans h1
        (rationalEq_multiply_congr (rationalEq_recode c₁) (rationalEq_refl _))
    exact positive_of_rationalEq (positive_mul hc₁ hbPos) (rationalEq_symm hEq)
  exact positivePivots_of_isDiagMat D m hDiag hPosDiag

/-- **Schur Product Theorem (SPD × SPD → SPD)**:
if `A` and `B` are symmetric SPD (`positivePivots`), then `A ∘ B` is symmetric SPD. -/
theorem positivePivots_matHadamard (A B m : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPosA : Γ ⊢[PRAAx] positivePivots A m)
    (hSymB : Γ ⊢[PRAAx] symmetric B m) (hPosB : Γ ⊢[PRAAx] positivePivots B m) :
    Γ ⊢[PRAAx] positivePivots (matHadamard A B m m) m := by
  refine .orE (zero_or_succ m) ?_ ?_
  · exact positivePivots_congr_dim (Prf.hyp0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] m ≐ zero).eqSymm
      (positivePivots_zero _)
  · let Δ := (m ≐ succ (pred m)) :: Γ
    have hm : Δ ⊢[PRAAx] le one m :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le _))
    have hLow := rayleigh_lower_inv_trace A m hm hSymA.wk hPosA.wk
    let c := reciprocal (matTrace (ratInv A m) m)
    have hInvSym : Δ ⊢[PRAAx] _ := ratInv_symmetric A m hSymA.wk (symmetric_positive_nonzero A m hSymA.wk hPosA.wk)
    have hInvPos : Δ ⊢[PRAAx] _ := positivePivots_ratInv A m hSymA.wk hPosA.wk
    have hc : Δ ⊢[PRAAx] positive c :=
      positive_reciprocal (posDef_trace_pos hm hInvSym hInvPos)
    have hDiffPSD : Δ ⊢[PRAAx] posSemiDef (matSub A (scaleMat c (identityMat m) m m) m m) m :=
      (loewnerLe_iff_posSemiDef_matSub _ A m).iffMp hLow
    have hDiffSym : Δ ⊢[PRAAx] symmetric (matSub A (scaleMat c (identityMat m) m m) m m) m :=
      symmetric_matSub A _ m hSymA.wk (symmetric_scaleMat c (identityMat m) m (symmetric_identityMat m))
    have hHadPSD := posSemiDef_congr_matEq
      (matHadamard_sub_left A (scaleMat c (identityMat m) m m) B m m)
      (posSemiDef_matHadamard _ B m hDiffSym hDiffPSD (posSemiDef_of_positivePivots B m hSymB.wk hPosB.wk))
    have hLe := loewnerLe_of_matSub_posSemiDef _ _ m hHadPSD
    have hDiagSym : Δ ⊢[PRAAx] _ := symmetric_matHadamard (scaleMat c (identityMat m) m m) B m
      (symmetric_scaleMat c (identityMat m) m (symmetric_identityMat m)) hSymB.wk
    have hDiagPos := positivePivots_diag_pos_hadamard c B m hc hSymB.wk hPosB.wk
    exact positivePivots_of_loewnerLe _ _ m hDiagSym (symmetric_matHadamard A B m hSymA.wk hSymB.wk)
      hDiagPos hLe

/-- Left Loewner monotonicity of the Hadamard product:
if `A ⪯ B` (for symmetric `A, B`) and `0 ⪯ C` (symmetric), then `A ∘ C ⪯ B ∘ C`. -/
theorem loewnerLe_matHadamard_left (A B C m : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hSymB : Γ ⊢[PRAAx] symmetric B m)
    (_hSymC : Γ ⊢[PRAAx] symmetric C m) (hPSDC : Γ ⊢[PRAAx] posSemiDef C m)
    (hLe : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] loewnerLe (matHadamard A C m m) (matHadamard B C m m) m := by
  have hDiffSym := symmetric_matSub B A m hSymB hSymA
  have hDiffPSD := (loewnerLe_iff_posSemiDef_matSub A B m).iffMp hLe
  have hProdPSD := posSemiDef_matHadamard (matSub B A m m) C m hDiffSym hDiffPSD hPSDC
  exact loewnerLe_of_matSub_posSemiDef _ _ m
    (posSemiDef_congr_matEq (matHadamard_sub_left B A C m m) hProdPSD)

/-- Right Loewner monotonicity of the Hadamard product. -/
theorem loewnerLe_matHadamard_right (A B C m : PTm n)
    (_hSymA : Γ ⊢[PRAAx] symmetric A m) (hPSDA : Γ ⊢[PRAAx] posSemiDef A m)
    (hSymB : Γ ⊢[PRAAx] symmetric B m) (hSymC : Γ ⊢[PRAAx] symmetric C m)
    (hLe : Γ ⊢[PRAAx] loewnerLe B C m) :
    Γ ⊢[PRAAx] loewnerLe (matHadamard A B m m) (matHadamard A C m m) m := by
  have hDiffSym := symmetric_matSub C B m hSymC hSymB
  have hDiffPSD := (loewnerLe_iff_posSemiDef_matSub B C m).iffMp hLe
  have hProdPSD := posSemiDef_matHadamard (matSub C B m m) A m hDiffSym hDiffPSD hPSDA
  have hHad := posSemiDef_congr_matEq
    (matEq_trans (matHadamard_sub_left C B A m m)
      (matSub_congr_matEq (matHadamard_comm C A m m) (matHadamard_comm B A m m))) hProdPSD
  exact loewnerLe_of_matSub_posSemiDef _ _ m hHad

/-- Two-sided Loewner monotonicity of the Hadamard product
(`0 ⪯ A₁ ⪯ B₁` and `0 ⪯ A₂ ⪯ B₂` ⇒ `A₁ ∘ A₂ ⪯ B₁ ∘ B₂`). -/
theorem loewnerLe_matHadamard (A₁ B₁ A₂ B₂ m : PTm n)
    (hSymA₁ : Γ ⊢[PRAAx] symmetric A₁ m) (hPSDA₁ : Γ ⊢[PRAAx] posSemiDef A₁ m)
    (hSymB₁ : Γ ⊢[PRAAx] symmetric B₁ m)
    (hSymA₂ : Γ ⊢[PRAAx] symmetric A₂ m) (hPSDA₂ : Γ ⊢[PRAAx] posSemiDef A₂ m)
    (hSymB₂ : Γ ⊢[PRAAx] symmetric B₂ m)
    (h1 : Γ ⊢[PRAAx] loewnerLe A₁ B₁ m) (h2 : Γ ⊢[PRAAx] loewnerLe A₂ B₂ m) :
    Γ ⊢[PRAAx] loewnerLe (matHadamard A₁ A₂ m m) (matHadamard B₁ B₂ m m) m := by
  have hPSDB₁ : Γ ⊢[PRAAx] posSemiDef B₁ m := by
    unfold posSemiDef
    refine .allI ?_
    let A₁' := Syn.shift A₁; let B₁' := Syn.shift B₁; let m₁ := Syn.shift m
    have hA₁' : (Γ.map Fm.shift) ⊢[PRAAx] posSemiDef A₁' m₁ := by
      simpa only [A₁', m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSDA₁.shift
    have h1' : (Γ.map Fm.shift) ⊢[PRAAx] loewnerLe A₁' B₁' m₁ := by
      simpa only [A₁', B₁', m₁, Fm.shift, Syn.shift, subst_loewnerLe] using h1.shift
    exact transitive (posSemiDef_at (v := var 0) hA₁') (loewnerLe_at (v := var 0) h1')
  exact loewnerLe_trans (loewnerLe_matHadamard_left A₁ B₁ A₂ m hSymA₁ hSymB₁ hSymA₂ hPSDA₂ h1)
    (loewnerLe_matHadamard_right B₁ A₂ B₂ m hSymB₁ hPSDB₁ hSymA₂ hSymB₂ h2)

/-! ## Section 3: Oppenheim's Inequality -/

private theorem posSemiDef_schur_sub_bottom_right (M k : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (k + one))
    (h11sym : Γ ⊢[PRAAx] symmetric (subMat M zero zero k k) k)
    (h11pos : Γ ⊢[PRAAx] positivePivots (subMat M zero zero k k) k) :
    Γ ⊢[PRAAx] posSemiDef
      (matSub M (blockDiagMat (zeroMat k k)
        (scaleMat (cell (blockSchur M k one) zero zero) (identityMat one) one one) k one)
        (k + one) (k + one))
      (k + one) := by
  let s := cell (blockSchur M k one) zero zero
  let Ds := blockDiagMat (zeroMat k k) (scaleMat s (identityMat one) one one) k one
  let M₀ := matSub M Ds (k + one) (k + one)
  have h11nz : Γ ⊢[PRAAx] nonzero (determinant (subMat M zero zero k k) k) :=
    symmetric_positive_nonzero _ k h11sym h11pos
  unfold posSemiDef
  refine .allI ?_
  let M' := Syn.shift M; let k' := Syn.shift k; let Ds' := Syn.shift Ds; let s' := Syn.shift s
  let w : PTm (n + 1) := var 0
  let Δ := Γ.map Fm.shift
  have hSym' : Δ ⊢[PRAAx] symmetric M' (k' + one) := by
    simpa only [Δ, M', k', Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add, subst_one']
      using hSym.shift
  have h11sym' : Δ ⊢[PRAAx] symmetric (subMat M' zero zero k' k') k' := by
    simpa only [Δ, M', k', Fm.shift, Syn.shift, subst_symmetric, subst_subMat, subst_zero']
      using h11sym.shift
  have h11pos' : Δ ⊢[PRAAx] positivePivots (subMat M' zero zero k' k') k' := by
    simpa only [Δ, M', k', Fm.shift, Syn.shift, subst_positivePivots, subst_subMat, subst_zero']
      using h11pos.shift
  have h11nz' : Δ ⊢[PRAAx] nonzero (determinant (subMat M' zero zero k' k') k') := by
    simpa only [Δ, M', k', Fm.shift, Syn.shift, subst_nonzero, subst_determinant, subst_subMat,
      subst_zero'] using h11nz.shift
  let x := subMat w zero zero k' one
  let y := subMat w k' zero one one
  have hwVcat : Δ ⊢[PRAAx] matEq w (vcatMat x y k' one one) (k' + one) one :=
    matEq_vcat_subMat w k' one one
  have hSplit := quadForm_schur_split M' x y k' one hSym' h11nz'
  have hQ_M : Δ ⊢[PRAAx] rationalEq (quadForm M' w (k' + one))
      (add (quadForm (subMat M' zero zero k' k') (schurShiftVec M' k' one x y) k')
        (quadForm (blockSchur M' k' one) y one)) :=
    rationalEq_trans (quadForm_congr_vec (H := M') hwVcat) hSplit
  have hDsEq : Syn.shift Ds =
      blockDiagMat (zeroMat k' k') (scaleMat s' (identityMat one) one one) k' one := by
    simp only [Ds, Ds', M', k', s, s', Syn.shift, subst_blockDiagMat, subst_zeroMat, subst_scaleMat,
      subst_identityMat, subst_cell, subst_blockSchur, subst_zero', subst_one']
  have hS'_eq : s' = cell (blockSchur M' k' one) zero zero := by
    simp only [s, s', M', k', Syn.shift, subst_cell, subst_blockSchur, subst_zero', subst_one']
  have hSchurOne : Δ ⊢[PRAAx]
      matEq (blockSchur M' k' one) (scaleMat s' (identityMat one) one one) one one := by
    rw [hS'_eq]; exact matEq_one_by_one (blockSchur M' k' one)
  have hDsQuad1 := rationalEq_trans (quadForm_congr_vec (H := Ds') hwVcat)
    (by
      dsimp only [Ds']
      rw [hDsEq]
      exact quadForm_blockDiagMat (zeroMat k' k') (scaleMat s' (identityMat one) one one) x y k' one)
  have hDsQuad : Δ ⊢[PRAAx] rationalEq (quadForm Ds' w (k' + one))
      (quadForm (blockSchur M' k' one) y one) := by
    have hz0 := rationalEq_add_congr (quadForm_zeroMat (Γ := Δ) k' x)
      (quadForm_congr_matEq (u := y) (matEq_symm hSchurOne))
    have hz1 := rationalEq_trans hz0
      (rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _))
    exact rationalEq_trans hDsQuad1 hz1
  have hQsub : Δ ⊢[PRAAx] _ := quadForm_matSub_metric M' Ds' w (k' + one)
  have hCancel := rationalEq_subtract_add_cancel (Γ := Δ)
    (quadForm (subMat M' zero zero k' k') (schurShiftVec M' k' one x y) k')
    (quadForm (blockSchur M' k' one) y one)
  have hDiff : Δ ⊢[PRAAx] rationalEq (quadForm (matSub M' Ds' (k' + one) (k' + one)) w (k' + one))
      (quadForm (subMat M' zero zero k' k') (schurShiftVec M' k' one x y) k') :=
    rationalEq_trans hQsub (rationalEq_trans
      (RationalDivision.rationalEq_subtract_congr hQ_M hDsQuad) hCancel)
  have hNN := quadForm_nonneg (subMat M' zero zero k' k') (schurShiftVec M' k' one x y) k'
    h11sym' h11pos'
  simpa only [M₀, Ds', M', k', Syn.shift, subst_matSub, subst_one', PTm.subst_add] using
    rationalLE_of_rationalEq_right (rationalEq_symm hDiff) hNN

private theorem schur_sub_blocks_eq (M k : PTm n) (s : PTm n) :
    let Ds := blockDiagMat (zeroMat k k) (scaleMat s (identityMat one) one one) k one
    let M₀ := matSub M Ds (k + one) (k + one)
    (Γ ⊢[PRAAx] matEq (subMat M₀ zero zero k k) (subMat M zero zero k k) k k) ∧
    (Γ ⊢[PRAAx] matEq (subMat M₀ zero k k one) (subMat M zero k k one) k one) ∧
    (Γ ⊢[PRAAx] matEq (subMat M₀ k zero one k) (subMat M k zero one k) one k) ∧
    (Γ ⊢[PRAAx] rationalEq (cell M k k) (add (cell M₀ k k) s)) := by
  intro Ds M₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine matEq_intro _ _ k k ?_
    let M₂ := Syn.shift (Syn.shift M); let k₂ := Syn.shift (Syn.shift k); let s₂ := Syn.shift (Syn.shift s)
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ := lt c k₂ :: lt r k₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    let Ds₂ := blockDiagMat (zeroMat k₂ k₂) (scaleMat s₂ (identityMat one) one one) k₂ one
    let M₀₂ := matSub M₂ Ds₂ (k₂ + one) (k₂ + one)
    have hrk : Δ ⊢[PRAAx] lt r (k₂ + one) := lt_of_lt_of_le Prf.hyp1 (ipra_le_add_right k₂ one)
    have hck : Δ ⊢[PRAAx] lt c (k₂ + one) := lt_of_lt_of_le Prf.hyp0 (ipra_le_add_right k₂ one)
    have eL : Δ ⊢[PRAAx] _ := subMat_at M₀₂ zero zero k₂ k₂ r c Prf.hyp1 Prf.hyp0
    have eSub : Δ ⊢[PRAAx] _ := matSub_at M₂ Ds₂ (k₂ + one) (k₂ + one) (zero + r) (zero + c)
      (lt_congr (ipra_zero_add r).eqSymm (.eqRefl _) hrk)
      (lt_congr (ipra_zero_add c).eqSymm (.eqRefl _) hck)
    have eZ : Δ ⊢[PRAAx] _ := blockDiagMat_tl (zeroMat k₂ k₂) (scaleMat s₂ (identityMat one) one one) k₂ one
      (zero + r) (zero + c)
      (lt_congr (ipra_zero_add r).eqSymm (.eqRefl _) Prf.hyp1)
      (lt_congr (ipra_zero_add c).eqSymm (.eqRefl _) Prf.hyp0)
    have eZ2 := eZ.eqTrans (zeroMat_at k₂ k₂ (zero + r) (zero + c)
      (lt_congr (ipra_zero_add r).eqSymm (.eqRefl _) Prf.hyp1)
      (lt_congr (ipra_zero_add c).eqSymm (.eqRefl _) Prf.hyp0))
    have eM := RationalDivision.rationalEq_subtract_congr
      (rationalEq_of_eq (cell_congr (.eqRefl M₂) (ipra_zero_add r) (ipra_zero_add c)))
      (rationalEq_of_eq eZ2)
    have eS := rationalEq_trans (rationalEq_of_eq (eL.eqTrans eSub))
      (rationalEq_trans eM (rationalEq_trans
        (rationalEq_of_eq (subtract_zero_right (cell M₂ r c))) (rationalEq_recode _)))
    have eR : Δ ⊢[PRAAx] _ := rationalEq_of_eq (subMat_at M₂ zero zero k₂ k₂ r c Prf.hyp1 Prf.hyp0)
    have eR' := rationalEq_trans eR
      (rationalEq_of_eq (cell_congr (.eqRefl M₂) (ipra_zero_add r) (ipra_zero_add c)))
    simpa only [Δ, M₀, M₀₂, Ds, Ds₂, M₂, k₂, s₂, r, c, Syn.shift, subst_subMat, subst_matSub,
      subst_blockDiagMat, subst_zeroMat, subst_scaleMat, subst_identityMat,
      subst_zero', subst_one', PTm.subst_add] using rationalEq_trans eS (rationalEq_symm eR')
  · refine matEq_intro _ _ k one ?_
    let M₂ := Syn.shift (Syn.shift M); let k₂ := Syn.shift (Syn.shift k); let s₂ := Syn.shift (Syn.shift s)
    let o₂ := Syn.shift (Syn.shift (one : PTm n))
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ := lt c o₂ :: lt r k₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hc1 : Δ ⊢[PRAAx] lt c one := by simpa only [Δ, o₂, Syn.shift, subst_one'] using (Prf.hyp0 : Δ ⊢[PRAAx] lt c o₂)
    let Ds₂ := blockDiagMat (zeroMat k₂ k₂) (scaleMat s₂ (identityMat one) one one) k₂ one
    let M₀₂ := matSub M₂ Ds₂ (k₂ + one) (k₂ + one)
    have hrk : Δ ⊢[PRAAx] lt r (k₂ + one) := lt_of_lt_of_le Prf.hyp1 (ipra_le_add_right k₂ one)
    have hck : Δ ⊢[PRAAx] lt (k₂ + c) (k₂ + one) := ipra_add_lt_add_left hc1
    have eL := subMat_at M₀₂ zero k₂ k₂ one r c Prf.hyp1 hc1
    have eSub := matSub_at M₂ Ds₂ (k₂ + one) (k₂ + one) (zero + r) (k₂ + c)
      (lt_congr (ipra_zero_add r).eqSymm (.eqRefl _) hrk) hck
    have eZ := blockDiagMat_tr (zeroMat k₂ k₂) (scaleMat s₂ (identityMat one) one one) k₂ one
      (zero + r) (k₂ + c)
      (lt_congr (ipra_zero_add r).eqSymm (.eqRefl _) Prf.hyp1)
      (ipra_le_add_right k₂ c) hck
    have eS := rationalEq_trans (rationalEq_of_eq (eL.eqTrans eSub))
      (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
        (rationalEq_of_eq (cell_congr (.eqRefl M₂) (ipra_zero_add r) (.eqRefl _)))
        (rationalEq_of_eq eZ))
        (rationalEq_trans (rationalEq_of_eq (subtract_zero_right _)) (rationalEq_recode _)))
    have eR := rationalEq_trans (rationalEq_of_eq (subMat_at M₂ zero k₂ k₂ one r c Prf.hyp1 hc1))
      (rationalEq_of_eq (cell_congr (.eqRefl M₂) (ipra_zero_add r) (.eqRefl _)))
    simpa only [Δ, M₀, M₀₂, Ds, Ds₂, M₂, k₂, s₂, o₂, r, c, Syn.shift, subst_subMat, subst_matSub,
      subst_blockDiagMat, subst_zeroMat, subst_scaleMat, subst_identityMat,
      subst_zero', subst_one', PTm.subst_add] using rationalEq_trans eS (rationalEq_symm eR)
  · refine matEq_intro _ _ one k ?_
    let M₂ := Syn.shift (Syn.shift M); let k₂ := Syn.shift (Syn.shift k); let s₂ := Syn.shift (Syn.shift s)
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ := lt c k₂ :: lt r (Syn.shift (Syn.shift (one : PTm n))) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hr1 : Δ ⊢[PRAAx] lt r one := by simpa only [Δ, Syn.shift, subst_one'] using (Prf.hyp1 : Δ ⊢[PRAAx] lt r (Syn.shift (Syn.shift (one : PTm n))))
    let Ds₂ := blockDiagMat (zeroMat k₂ k₂) (scaleMat s₂ (identityMat one) one one) k₂ one
    let M₀₂ := matSub M₂ Ds₂ (k₂ + one) (k₂ + one)
    have hrk : Δ ⊢[PRAAx] lt (k₂ + r) (k₂ + one) := ipra_add_lt_add_left hr1
    have hck : Δ ⊢[PRAAx] lt c (k₂ + one) := lt_of_lt_of_le Prf.hyp0 (ipra_le_add_right k₂ one)
    have eL := subMat_at M₀₂ k₂ zero one k₂ r c hr1 Prf.hyp0
    have eSub := matSub_at M₂ Ds₂ (k₂ + one) (k₂ + one) (k₂ + r) (zero + c) hrk
      (lt_congr (ipra_zero_add c).eqSymm (.eqRefl _) hck)
    have eZ := blockDiagMat_bl (zeroMat k₂ k₂) (scaleMat s₂ (identityMat one) one one) k₂ one
      (k₂ + r) (zero + c) (ipra_le_add_right k₂ r) hrk
      (lt_congr (ipra_zero_add c).eqSymm (.eqRefl _) Prf.hyp0)
    have eS := rationalEq_trans (rationalEq_of_eq (eL.eqTrans eSub))
      (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
        (rationalEq_of_eq (cell_congr (.eqRefl M₂) (.eqRefl _) (ipra_zero_add c)))
        (rationalEq_of_eq eZ))
        (rationalEq_trans (rationalEq_of_eq (subtract_zero_right _)) (rationalEq_recode _)))
    have eR := rationalEq_trans (rationalEq_of_eq (subMat_at M₂ k₂ zero one k₂ r c hr1 Prf.hyp0))
      (rationalEq_of_eq (cell_congr (.eqRefl M₂) (.eqRefl _) (ipra_zero_add c)))
    simpa only [Δ, M₀, M₀₂, Ds, Ds₂, M₂, k₂, s₂, r, c, Syn.shift, subst_subMat, subst_matSub,
      subst_blockDiagMat, subst_zeroMat, subst_scaleMat, subst_identityMat,
      subst_zero', subst_one', PTm.subst_add] using rationalEq_trans eS (rationalEq_symm eR)
  · have hkk : Γ ⊢[PRAAx] lt k (k + one) := lt_congr (ipra_add_zero k) (.eqRefl _) (ipra_add_lt_add_left (a := k) zero_lt_one)
    have hDs : Γ ⊢[PRAAx] rationalEq (cell Ds k k) s := by
      have b1 : Γ ⊢[PRAAx] _ := blockDiagMat_br (zeroMat k k) (scaleMat s (identityMat one) one one) k one
        k k (le_refl k) hkk (le_refl k) hkk
      have b2 : Γ ⊢[PRAAx] _ := cell_congr (.eqRefl (scaleMat s (identityMat one) one one))
        (monus_self k) (monus_self k)
      have b3 : Γ ⊢[PRAAx] _ := scaleMat_at s (identityMat one) one one zero zero zero_lt_one zero_lt_one
      have b4 : Γ ⊢[PRAAx] _ := identityMat_diag one zero zero zero_lt_one zero_lt_one (.eqRefl zero)
      exact rationalEq_trans (rationalEq_of_eq (b1.eqTrans (b2.eqTrans (b3.eqTrans
        ((multiply_congr (.eqRefl s) b4).eqTrans (multiply_one_right s)))))) (rationalEq_recode s)
    have hSub := matSub_at M Ds (k + one) (k + one) k k hkk hkk
    have hAdd : Γ ⊢[PRAAx] rationalEq (add (cell M₀ k k) s) (add (subtract (cell M k k) s) s) :=
      rationalEq_add_congr
        (rationalEq_trans (rationalEq_of_eq hSub) (RationalDivision.rationalEq_subtract_congr (rationalEq_refl _) hDs))
        (rationalEq_refl s)
    have hCan : Γ ⊢[PRAAx] rationalEq (add (subtract (cell M k k) s) s) (cell M k k) :=
      rationalEq_trans (rationalEq_of_eq (add_subtract_cancel (cell M k k) s))
        (rationalEq_recode (cell M k k))
    exact rationalEq_symm (rationalEq_trans hAdd hCan)

private theorem schur_add_bottom_right_det (M B k : PTm n)
    (hSymM : Γ ⊢[PRAAx] symmetric M (k + one))
    (h11symM : Γ ⊢[PRAAx] symmetric (subMat M zero zero k k) k)
    (h11posM : Γ ⊢[PRAAx] positivePivots (subMat M zero zero k k) k)
    (hSymB : Γ ⊢[PRAAx] symmetric B (k + one))
    (hPosB : Γ ⊢[PRAAx] positivePivots B (k + one)) :
    let s := cell (blockSchur M k one) zero zero
    let H := matHadamard M B (k + one) (k + one)
    Γ ⊢[PRAAx] rationalLE (multiply s (cell B k k)) (determinant (blockSchur H k one) one) := by
  intro s H
  let Ds := blockDiagMat (zeroMat k k) (scaleMat s (identityMat one) one one) k one
  let M₀ := matSub M Ds (k + one) (k + one)
  let H₀ := matHadamard M₀ B (k + one) (k + one)
  have ⟨h11eq, h12eq, h21eq, hkkEq⟩ := schur_sub_blocks_eq (Γ := Γ) M k s
  have hM0psd := posSemiDef_schur_sub_bottom_right M k hSymM h11symM h11posM
  have hM0sym : Γ ⊢[PRAAx] symmetric M₀ (k + one) :=
    symmetric_matSub M Ds (k + one) hSymM
      (symmetric_blockDiagMat (zeroMat k k) _ k one (symmetric_zeroMat k)
        (symmetric_scaleMat s (identityMat one) one (symmetric_identityMat one)))
  have hBpsd := posSemiDef_of_positivePivots B (k + one) hSymB hPosB
  have hH0sym : Γ ⊢[PRAAx] symmetric H₀ (k + one) := symmetric_matHadamard M₀ B (k + one) hM0sym hSymB
  have hH0psd : Γ ⊢[PRAAx] posSemiDef H₀ (k + one) := posSemiDef_matHadamard M₀ B (k + one) hM0sym hM0psd hBpsd
  have hk_add1 : Γ ⊢[PRAAx] le (k + one) (k + one) := le_refl (k + one)
  have h0k_k1 : Γ ⊢[PRAAx] le (zero + k) (k + one) :=
    le_congr (ipra_zero_add k).eqSymm (.eqRefl _) (ipra_le_add_right k one)
  have hB11sym : Γ ⊢[PRAAx] symmetric (subMat B zero zero k k) k := symmetric_principal_subMat h0k_k1 hSymB
  have hB11pos : Γ ⊢[PRAAx] positivePivots (subMat B zero zero k k) k :=
    positivePivots_principal_subMat B zero k (k + one) h0k_k1 hSymB hPosB
  have hH11_sub : Γ ⊢[PRAAx] matEq (subMat H zero zero k k)
      (matHadamard (subMat M zero zero k k) (subMat B zero zero k k) k k) k k :=
    matHadamard_subMat M B zero zero k k (k + one) (k + one) h0k_k1 h0k_k1
  have hH0_11_sub : Γ ⊢[PRAAx] matEq (subMat H₀ zero zero k k)
      (matHadamard (subMat M₀ zero zero k k) (subMat B zero zero k k) k k) k k :=
    matHadamard_subMat M₀ B zero zero k k (k + one) (k + one) h0k_k1 h0k_k1
  have hH11_match : Γ ⊢[PRAAx] matEq (subMat H₀ zero zero k k) (subMat H zero zero k k) k k :=
    matEq_trans hH0_11_sub
      (matEq_trans (matHadamard_congr_matEq h11eq (matEq_refl _ k k)) (matEq_symm hH11_sub))
  have hH12_match : Γ ⊢[PRAAx] matEq (subMat H₀ zero k k one) (subMat H zero k k one) k one :=
    matEq_trans (matHadamard_subMat M₀ B zero k k one (k + one) (k + one) h0k_k1 hk_add1)
      (matEq_trans (matHadamard_congr_matEq h12eq (matEq_refl _ k one))
        (matEq_symm (matHadamard_subMat M B zero k k one (k + one) (k + one) h0k_k1 hk_add1)))
  have hH21_match : Γ ⊢[PRAAx] matEq (subMat H₀ k zero one k) (subMat H k zero one k) one k :=
    matEq_trans (matHadamard_subMat M₀ B k zero one k (k + one) (k + one) hk_add1 h0k_k1)
      (matEq_trans (matHadamard_congr_matEq h21eq (matEq_refl _ one k))
        (matEq_symm (matHadamard_subMat M B k zero one k (k + one) (k + one) hk_add1 h0k_k1)))
  have hProdSym : Γ ⊢[PRAAx] symmetric
      (matHadamard (subMat M zero zero k k) (subMat B zero zero k k) k k) k :=
    symmetric_matHadamard _ _ k h11symM hB11sym
  have hProdPos : Γ ⊢[PRAAx] positivePivots
      (matHadamard (subMat M zero zero k k) (subMat B zero zero k k) k k) k :=
    positivePivots_matHadamard _ _ k h11symM h11posM hB11sym hB11pos
  have hH11sym : Γ ⊢[PRAAx] symmetric (subMat H zero zero k k) k :=
    symmetric_congr_matEq (matEq_symm hH11_sub) hProdSym
  have hH11pos : Γ ⊢[PRAAx] positivePivots (subMat H zero zero k k) k :=
    positivePivots_congr_matEq (matEq_symm hH11_sub) hProdPos
  have hH11nz : Γ ⊢[PRAAx] nonzero (determinant (subMat H zero zero k k) k) :=
    symmetric_positive_nonzero _ k hH11sym hH11pos
  have hH0_11nz : Γ ⊢[PRAAx] nonzero (determinant (subMat H₀ zero zero k k) k) :=
    nonzero_of_rationalEq hH11nz (determinant_congr_matEq _ _ k hH11_match)
  have hSchurLift := quadForm_schurLift H₀ k one (identityMat one) hH0sym hH0_11nz
  have hS0nn : Γ ⊢[PRAAx] rationalLE scalarZero (cell (blockSchur H₀ k one) zero zero) :=
    rationalLE_of_rationalEq_right
      (rationalEq_trans hSchurLift (quadForm_one_by_one_id (blockSchur H₀ k one)))
      (posSemiDef_at (v := schurLiftVec H₀ k one (identityMat one)) hH0psd)
  have hT_eq : Γ ⊢[PRAAx] rationalEq
      (cell (matMul (matMul (subMat H₀ k zero one k) (ratInv (subMat H₀ zero zero k k) k) one k k)
        (subMat H₀ zero k k one) one k one) zero zero)
      (cell (matMul (matMul (subMat H k zero one k) (ratInv (subMat H zero zero k k) k) one k k)
        (subMat H zero k k one) one k one) zero zero) := by
    have hInv := ratInv_congr_matEq hH11_match hH0_11nz
    have hMul := matMul_congr_matEq (matMul_congr_matEq hH21_match hInv) hH12_match
    exact matEq_at hMul zero_lt_one zero_lt_one
  have hk_lt : Γ ⊢[PRAAx] lt k (k + one) := lt_congr (ipra_add_zero k) (.eqRefl _) (ipra_add_lt_add_left (a := k) zero_lt_one)
  have h22_H : Γ ⊢[PRAAx] rationalEq (cell (subMat H k k one one) zero zero) (cell H k k) :=
    rationalEq_of_eq ((subMat_at H k k one one zero zero zero_lt_one zero_lt_one).eqTrans
      (cell_congr (.eqRefl H) (ipra_add_zero k) (ipra_add_zero k)))
  have h22_H0 : Γ ⊢[PRAAx] rationalEq (cell (subMat H₀ k k one one) zero zero) (cell H₀ k k) :=
    rationalEq_of_eq ((subMat_at H₀ k k one one zero zero zero_lt_one zero_lt_one).eqTrans
      (cell_congr (.eqRefl H₀) (ipra_add_zero k) (ipra_add_zero k)))
  have hCellH : Γ ⊢[PRAAx] rationalEq (cell H k k) (add (cell H₀ k k) (multiply s (cell B k k))) := by
    have c1 := matHadamard_at M B (k + one) (k + one) k k hk_lt hk_lt
    have c2 := matHadamard_at M₀ B (k + one) (k + one) k k hk_lt hk_lt
    have mMul : Γ ⊢[PRAAx] rationalEq (multiply (cell M k k) (cell B k k))
        (multiply (add (cell M₀ k k) s) (cell B k k)) :=
      rationalEq_multiply_congr hkkEq (rationalEq_refl _)
    have hDist : Γ ⊢[PRAAx] multiply (add (cell M₀ k k) s) (cell B k k) ≐
        add (multiply (cell M₀ k k) (cell B k k)) (multiply s (cell B k k)) :=
      (multiply_commutative _ _).eqTrans ((multiply_add (cell B k k) _ _).eqTrans
        (add_congr (multiply_commutative _ _) (multiply_commutative _ _)))
    have c3 := rationalEq_add_congr (rationalEq_of_eq c2.eqSymm) (rationalEq_refl (multiply s (cell B k k)))
    exact rationalEq_trans (rationalEq_of_eq c1) (rationalEq_trans mMul
      (rationalEq_trans (rationalEq_of_eq hDist) c3))
  have hSchurH : Γ ⊢[PRAAx] rationalEq (cell (blockSchur H k one) zero zero)
      (subtract (cell H k k) (cell (matMul (matMul (subMat H k zero one k)
        (ratInv (subMat H zero zero k k) k) one k k) (subMat H zero k k one) one k one) zero zero)) := by
    unfold blockSchur
    exact rationalEq_trans (rationalEq_of_eq (matSub_at _ _ one one zero zero zero_lt_one zero_lt_one))
      (RationalDivision.rationalEq_subtract_congr h22_H (rationalEq_refl _))
  have hSchurH0 : Γ ⊢[PRAAx] rationalEq (cell (blockSchur H₀ k one) zero zero)
      (subtract (cell H₀ k k) (cell (matMul (matMul (subMat H₀ k zero one k)
        (ratInv (subMat H₀ zero zero k k) k) one k k) (subMat H₀ zero k k one) one k one) zero zero)) := by
    unfold blockSchur
    exact rationalEq_trans (rationalEq_of_eq (matSub_at _ _ one one zero zero zero_lt_one zero_lt_one))
      (RationalDivision.rationalEq_subtract_congr h22_H0 (rationalEq_refl _))
  have hRel : Γ ⊢[PRAAx] rationalEq (cell (blockSchur H k one) zero zero)
      (add (cell (blockSchur H₀ k one) zero zero) (multiply s (cell B k k))) := by
    have s1 := RationalDivision.rationalEq_subtract_congr hCellH (rationalEq_symm hT_eq)
    have s2 : Γ ⊢[PRAAx] _ := rationalEq_subtract_add_left (cell H₀ k k) (multiply s (cell B k k))
      (cell (matMul (matMul (subMat H₀ k zero one k) (ratInv (subMat H₀ zero zero k k) k) one k k)
        (subMat H₀ zero k k one) one k one) zero zero)
    have s3 := rationalEq_add_congr (rationalEq_symm hSchurH0) (rationalEq_refl (multiply s (cell B k k)))
    exact rationalEq_trans hSchurH (rationalEq_trans s1 (rationalEq_trans s2 s3))
  have hLeCell : Γ ⊢[PRAAx] rationalLE (multiply s (cell B k k)) (cell (blockSchur H k one) zero zero) :=
    rationalLE_of_rationalEq (rationalEq_add_zero_left _) (rationalEq_symm hRel)
      (rationalLE_add_nonneg hS0nn (reflexive _))
  exact rationalLE_of_rationalEq_right (rationalEq_symm (determinant_one (blockSchur H k one))) hLeCell

/-- **Oppenheim's Inequality (diagonal-product strengthening)**:
for symmetric SPD `A` and `B` of dimension `m`, `det(A) · ∏ B_{i,i} ≤ det(A ∘ B)`. -/
theorem oppenheim_det_ge_det_diagProd (A B m : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPosA : Γ ⊢[PRAAx] positivePivots A m)
    (hSymB : Γ ⊢[PRAAx] symmetric B m) (hPosB : Γ ⊢[PRAAx] positivePivots B m) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant A m) (diagProd B m))
      (determinant (matHadamard A B m m) m) := by
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m
  let P : Fm PTm (n + 1) := le (var 0) m₁ ⟶
    (rationalLE scalarZero (diagProd B₁ (var 0)) ⋏
      rationalLE
        (multiply (determinant (subMat A₁ zero zero (var 0) (var 0)) (var 0)) (diagProd B₁ (var 0)))
        (determinant (subMat (matHadamard A₁ B₁ m₁ m₁) zero zero (var 0) (var 0)) (var 0)))
  have hAll : Γ ⊢[PRAAx] P.subst (Syn.inst m) := (PRA.qfInd (Γ := Γ) P ⟨trivial, ⟨trivial, trivial⟩⟩
    (by
      simp only [P, A₁, B₁, m₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_rationalLE,
        subst_scalarZero, subst_multiply, subst_determinant, subst_subMat, subst_matHadamard,
        subst_diagProd, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI (.andI ?_ ?_)
      · exact rationalLE_of_rationalEq_right (rationalEq_of_eq (diagProd_zero B).eqSymm)
          (positive_nonneg (positive_of_rationalEq (positive_determinant_of_positivePivots _ zero
            (symmetric_identityMat zero) (positivePivots_identityMat zero))
            (determinant_identityMat zero)))
      · have hL : (le zero m :: Γ) ⊢[PRAAx] _ := rationalEq_trans
          (rationalEq_multiply_congr (determinant_zero (subMat A zero zero zero zero))
            (rationalEq_of_eq (diagProd_zero B)))
          (rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne))
            (rationalEq_recode scalarOne))
        have hR : (le zero m :: Γ) ⊢[PRAAx] _ := determinant_zero (subMat (matHadamard A B m m) zero zero zero zero)
        exact rationalLE_of_rationalEq (rationalEq_symm hL) (rationalEq_symm hR) (reflexive scalarOne))
    (by
      simp only [P, A₁, B₁, m₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_rationalLE,
        subst_scalarZero, subst_multiply, subst_determinant, subst_subMat, subst_matHadamard,
        subst_diagProd, PTm.subst_zero, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let Δ := le (succ k) m₁ :: P :: Γ.map Fm.shift
      have hkSucc : Δ ⊢[PRAAx] le (succ k) m₁ := Prf.hyp0
      have hk_lt : Δ ⊢[PRAAx] lt k m₁ := hkSucc
      have hk_le : Δ ⊢[PRAAx] le k m₁ := le_of_lt hk_lt
      have hk1 : Δ ⊢[PRAAx] le (k + one) m₁ :=
        le_congr (ipra_add_one_eq_succ k).eqSymm (.eqRefl m₁) hkSucc
      have hSymA₁ : Δ ⊢[PRAAx] symmetric A₁ m₁ := by
        simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSymA.shift.wk.wk
      have hPosA₁ : Δ ⊢[PRAAx] positivePivots A₁ m₁ := by
        simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPosA.shift.wk.wk
      have hSymB₁ : Δ ⊢[PRAAx] symmetric B₁ m₁ := by
        simpa only [Δ, B₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSymB.shift.wk.wk
      have hPosB₁ : Δ ⊢[PRAAx] positivePivots B₁ m₁ := by
        simpa only [Δ, B₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPosB.shift.wk.wk
      have hIH := Prf.hyp1.impE hk_le
      have hProdNN : Δ ⊢[PRAAx] rationalLE scalarZero (diagProd B₁ k) := hIH.andE₁
      have hIHdet := hIH.andE₂
      have hBkkPos := (pd_diag_positive B₁ m₁ k hSymB₁ hPosB₁ hk_lt).andE₁
      have hNextNN : Δ ⊢[PRAAx] rationalLE scalarZero (diagProd B₁ (succ k)) :=
        rationalLE_of_rationalEq_right (rationalEq_of_eq (diagProd_succ B₁ k).eqSymm)
          (RationalNonnegativeFiniteSums.product_nonnegative _ _ hProdNN (positive_nonneg hBkkPos))
      have h0k1 : Δ ⊢[PRAAx] le (zero + (k + one)) m₁ :=
        le_congr (ipra_zero_add _).eqSymm (.eqRefl m₁) hk1
      have h0k_k1 : Δ ⊢[PRAAx] le (zero + k) (k + one) :=
        le_congr (ipra_zero_add k).eqSymm (.eqRefl _) (ipra_le_add_right k one)
      let Ak1 := subMat A₁ zero zero (k + one) (k + one)
      let Bk1 := subMat B₁ zero zero (k + one) (k + one)
      let H := matHadamard Ak1 Bk1 (k + one) (k + one)
      let A11 := subMat Ak1 zero zero k k
      let B11 := subMat Bk1 zero zero k k
      let H11 := subMat H zero zero k k
      have hAk1sym := symmetric_principal_subMat h0k1 hSymA₁
      have hAk1pos := positivePivots_principal_subMat A₁ zero (k + one) m₁ h0k1 hSymA₁ hPosA₁
      have hBk1sym := symmetric_principal_subMat h0k1 hSymB₁
      have hBk1pos := positivePivots_principal_subMat B₁ zero (k + one) m₁ h0k1 hSymB₁ hPosB₁
      have hA11sym := symmetric_principal_subMat h0k_k1 hAk1sym
      have hA11pos := positivePivots_principal_subMat Ak1 zero k (k + one) h0k_k1 hAk1sym hAk1pos
      have hA11nz := symmetric_positive_nonzero A11 k hA11sym hA11pos
      let s := cell (blockSchur Ak1 k one) zero zero
      have hDetAk1 := rationalEq_trans (determinant_blockSchur Ak1 k one hA11nz)
        (rationalEq_multiply_congr (rationalEq_refl _) (determinant_one _))
      have hsPos : Δ ⊢[PRAAx] positive s :=
        positive_right_of_mul_pos
          (positive_of_rationalEq (positive_determinant_of_positivePivots Ak1 (k + one) hAk1sym hAk1pos)
            hDetAk1)
          (positive_determinant_of_positivePivots A11 k hA11sym hA11pos)
      have hSchurLower := schur_add_bottom_right_det Ak1 Bk1 k hAk1sym hA11sym hA11pos hBk1sym hBk1pos
      have hkk_lt : Δ ⊢[PRAAx] lt k (k + one) :=
        lt_congr (ipra_add_zero k) (.eqRefl _) (ipra_add_lt_add_left (a := k) zero_lt_one)
      have hBk1kk : Δ ⊢[PRAAx] cell Bk1 k k ≐ cell B₁ k k :=
        (subMat_at B₁ zero zero (k + one) (k + one) k k hkk_lt hkk_lt).eqTrans
          (cell_congr (.eqRefl B₁) (ipra_zero_add k) (ipra_zero_add k))
      have hS_B : Δ ⊢[PRAAx] rationalLE (multiply s (cell B₁ k k))
          (determinant (blockSchur H k one) one) :=
        rationalLE_of_rationalEq_left (rationalEq_of_eq (multiply_congr (.eqRefl s) hBk1kk)) hSchurLower
      have hA11_nest : Δ ⊢[PRAAx] _ := matEq_subMat_zero_nested A₁ (k + one) k (ipra_le_add_right k one)
      have hB11_nest : Δ ⊢[PRAAx] _ := matEq_subMat_zero_nested B₁ (k + one) k (ipra_le_add_right k one)
      have h0k : Δ ⊢[PRAAx] le (zero + k) m₁ := le_congr (ipra_zero_add k).eqSymm (.eqRefl m₁) hk_le
      have hH11_sub := matHadamard_subMat Ak1 Bk1 zero zero k k (k + one) (k + one) h0k_k1 h0k_k1
      have hH11_nest := matEq_trans (matHadamard_subMat A₁ B₁ zero zero k k m₁ m₁ h0k h0k)
        (matEq_trans (matHadamard_congr_matEq (matEq_symm hA11_nest) (matEq_symm hB11_nest))
          (matEq_symm hH11_sub))
      have hIH' : Δ ⊢[PRAAx] rationalLE (multiply (determinant A11 k) (diagProd B₁ k)) (determinant H11 k) :=
        rationalLE_of_rationalEq
          (rationalEq_multiply_congr (rationalEq_symm (determinant_congr_matEq _ _ k hA11_nest))
            (rationalEq_refl _))
          (determinant_congr_matEq _ _ k hH11_nest) hIHdet
      have hProdPos1 : Δ ⊢[PRAAx] rationalLE scalarZero (multiply (determinant A11 k) (diagProd B₁ k)) :=
        RationalNonnegativeFiniteSums.product_nonnegative _ _
          (positive_nonneg (positive_determinant_of_positivePivots A11 k hA11sym hA11pos)) hProdNN
      have hProdPos2 : Δ ⊢[PRAAx] rationalLE scalarZero (multiply s (cell B₁ k k)) :=
        positive_nonneg (positive_mul hsPos hBkkPos)
      have hMul := rationalLE_mul_nonneg hProdPos1 hProdPos2 hIH' hS_B
      have hB11sym := symmetric_principal_subMat h0k_k1 hBk1sym
      have hB11pos := positivePivots_principal_subMat Bk1 zero k (k + one) h0k_k1 hBk1sym hBk1pos
      have hH11sym := symmetric_congr_matEq (matEq_symm hH11_sub)
        (symmetric_matHadamard A11 B11 k hA11sym hB11sym)
      have hH11pos := positivePivots_congr_matEq (matEq_symm hH11_sub)
        (positivePivots_matHadamard A11 B11 k hA11sym hA11pos hB11sym hB11pos)
      have hDetH := determinant_blockSchur H k one (symmetric_positive_nonzero H11 k hH11sym hH11pos)
      have hLHS_rearr : Δ ⊢[PRAAx] rationalEq
          (multiply (multiply (determinant A11 k) (diagProd B₁ k)) (multiply s (cell B₁ k k)))
          (multiply (determinant Ak1 (k + one)) (diagProd B₁ (succ k))) := by
        have p1 : Δ ⊢[PRAAx] _ := (multiply_associative (determinant A11 k) (diagProd B₁ k) (multiply s (cell B₁ k k))).eqTrans
          ((multiply_congr (.eqRefl _) ((multiply_associative (diagProd B₁ k) s (cell B₁ k k)).eqSymm.eqTrans
            ((multiply_congr (multiply_commutative (diagProd B₁ k) s) (.eqRefl _)).eqTrans
              (multiply_associative s (diagProd B₁ k) (cell B₁ k k))))).eqTrans
            (multiply_associative (determinant A11 k) s (multiply (diagProd B₁ k) (cell B₁ k k))).eqSymm)
        exact rationalEq_trans (rationalEq_of_eq p1)
          (rationalEq_multiply_congr (rationalEq_symm hDetAk1)
            (rationalEq_of_eq (diagProd_succ B₁ k).eqSymm))
      have hHk1_det : Δ ⊢[PRAAx] rationalEq
          (determinant (subMat (matHadamard A₁ B₁ m₁ m₁) zero zero (succ k) (succ k)) (succ k))
          (determinant H (k + one)) :=
        rationalEq_trans
          (rationalEq_of_eq (determinant_congr
            (subMat_congr (.eqRefl _) (.eqRefl zero) (.eqRefl zero)
              (ipra_add_one_eq_succ k).eqSymm (ipra_add_one_eq_succ k).eqSymm)
            (ipra_add_one_eq_succ k).eqSymm))
          (determinant_congr_matEq _ _ (k + one) (matHadamard_subMat A₁ B₁ zero zero (k + one) (k + one) m₁ m₁ h0k1 h0k1))
      have hAk1_det : Δ ⊢[PRAAx] rationalEq
          (determinant (subMat A₁ zero zero (succ k) (succ k)) (succ k))
          (determinant Ak1 (k + one)) :=
        rationalEq_of_eq (determinant_congr
          (subMat_congr (.eqRefl _) (.eqRefl zero) (.eqRefl zero)
            (ipra_add_one_eq_succ k).eqSymm (ipra_add_one_eq_succ k).eqSymm)
          (ipra_add_one_eq_succ k).eqSymm)
      have hNextLe := rationalLE_of_rationalEq
        (rationalEq_trans hLHS_rearr (rationalEq_multiply_congr (rationalEq_symm hAk1_det) (rationalEq_refl _)))
        (rationalEq_trans (rationalEq_symm hDetH) (rationalEq_symm hHk1_det)) hMul
      exact .andI hNextNN hNextLe)).allE m
  have hAll' : Γ ⊢[PRAAx] le m m ⟶
      (rationalLE scalarZero (diagProd B m) ⋏
       rationalLE (multiply (determinant (subMat A zero zero m m) m) (diagProd B m))
         (determinant (subMat (matHadamard A B m m) zero zero m m) m)) := by
    simpa only [P, A₁, B₁, m₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_rationalLE,
      subst_scalarZero, subst_multiply, subst_determinant, subst_subMat, subst_matHadamard,
      subst_diagProd, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll
  have hm := (hAll'.impE (le_refl (Γ := Γ) m)).andE₂
  exact rationalLE_of_rationalEq
    (rationalEq_multiply_congr (determinant_congr_matEq _ _ m (subMat_full A m m)) (rationalEq_refl _))
    (determinant_congr_matEq _ _ m (subMat_full (matHadamard A B m m) m m)) hm

/-- **Symmetric form of Oppenheim's inequality**: `(∏ A_{i,i}) · det(B) ≤ det(A ∘ B)`. -/
theorem oppenheim_det_ge_diagProd_det (A B m : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPosA : Γ ⊢[PRAAx] positivePivots A m)
    (hSymB : Γ ⊢[PRAAx] symmetric B m) (hPosB : Γ ⊢[PRAAx] positivePivots B m) :
    Γ ⊢[PRAAx] rationalLE (multiply (diagProd A m) (determinant B m))
      (determinant (matHadamard A B m m) m) :=
  rationalLE_of_rationalEq (rationalEq_of_eq (multiply_commutative (determinant B m) (diagProd A m)))
    (determinant_congr_matEq _ _ m (matHadamard_comm B A m m))
    (oppenheim_det_ge_det_diagProd B A m hSymB hPosB hSymA hPosA)

/-- **Oppenheim's determinant product bound**: for symmetric SPD `A` and `B`,
`det(A) · det(B) ≤ det(A ∘ B)`. -/
theorem oppenheim_det_ge_det_mul_det (A B m : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPosA : Γ ⊢[PRAAx] positivePivots A m)
    (hSymB : Γ ⊢[PRAAx] symmetric B m) (hPosB : Γ ⊢[PRAAx] positivePivots B m) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant A m) (determinant B m))
      (determinant (matHadamard A B m m) m) :=
  transitive
    (rationalLE_mul_pos_left (positive_determinant_of_positivePivots A m hSymA hPosA)
      (hadamard_det_le_diag_prod B m hSymB hPosB))
    (oppenheim_det_ge_det_diagProd A B m hSymA hPosA hSymB hPosB)

/-! ## Section 4: Kronecker PSD Closure & Loewner Monotonicity -/

private theorem posSemiDef_matKron_posDef_left (A B m₁ m₂ : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m₁) (hPosA : Γ ⊢[PRAAx] positivePivots A m₁)
    (hSymB : Γ ⊢[PRAAx] symmetric B m₂) (hPSDB : Γ ⊢[PRAAx] posSemiDef B m₂) :
    Γ ⊢[PRAAx] posSemiDef (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  unfold posSemiDef
  refine .allI ?_
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁' := Syn.shift m₁; let m₂' := Syn.shift m₂
  let v : PTm (n + 1) := var 0
  let Δ := Γ.map Fm.shift
  have hSymA₁ : Δ ⊢[PRAAx] symmetric A₁ m₁' := by
    simpa only [Δ, A₁, m₁', Fm.shift, Syn.shift, subst_symmetric] using hSymA.shift
  have hPosA₁ : Δ ⊢[PRAAx] positivePivots A₁ m₁' := by
    simpa only [Δ, A₁, m₁', Fm.shift, Syn.shift, subst_positivePivots] using hPosA.shift
  have hSymB₁ : Δ ⊢[PRAAx] symmetric B₁ m₂' := by
    simpa only [Δ, B₁, m₂', Fm.shift, Syn.shift, subst_symmetric] using hSymB.shift
  have hPSDB₁ : Δ ⊢[PRAAx] posSemiDef B₁ m₂' := by
    simpa only [Δ, B₁, m₂', Fm.shift, Syn.shift, subst_posSemiDef] using hPSDB.shift
  let K_AB := matKron A₁ B₁ m₁' m₁' m₂' m₂'
  let K_AI := matKron A₁ (identityMat m₂') m₁' m₁' m₂' m₂'
  let a := quadForm K_AB v (m₁' * m₂')
  let c := quadForm K_AI v (m₁' * m₂')
  have hKAIpos : Δ ⊢[PRAAx] positivePivots K_AI (m₁' * m₂') :=
    positivePivots_matKron A₁ (identityMat m₂') m₁' m₂' hSymA₁ hPosA₁
      (symmetric_identityMat m₂') (positivePivots_identityMat m₂')
  have hc : Δ ⊢[PRAAx] rationalLE scalarZero c :=
    posSemiDef_at (v := v) (posSemiDef_of_positivePivots K_AI (m₁' * m₂')
      (symmetric_matKron A₁ (identityMat m₂') m₁' m₂' hSymA₁ (symmetric_identityMat m₂')) hKAIpos)
  have hElim := nonneg_of_add_pos_mul_nonneg (a := a) (c := c) hc (fun ε hEps => by
    let Δ' := positive (negative a) :: Δ
    let B_eps := matAdd B₁ (scaleMat ε (identityMat m₂') m₂' m₂') m₂' m₂'
    have hEpsSym : Δ' ⊢[PRAAx] symmetric (scaleMat ε (identityMat m₂') m₂' m₂') m₂' :=
      symmetric_scaleMat ε (identityMat m₂') m₂' (symmetric_identityMat m₂')
    have hEpsPos : Δ' ⊢[PRAAx] positivePivots (scaleMat ε (identityMat m₂') m₂' m₂') m₂' :=
      positivePivots_scaleMat ε (identityMat m₂') m₂' hEps
        (symmetric_identityMat m₂') (positivePivots_identityMat m₂')
    have hBepsSym := symmetric_matAdd B₁ _ m₂' hSymB₁.wk hEpsSym
    have hBepsPos := positivePivots_congr_matEq
      (matAdd_comm (scaleMat ε (identityMat m₂') m₂' m₂') B₁ m₂' m₂')
      (positivePivots_matAdd_psd (scaleMat ε (identityMat m₂') m₂' m₂') B₁ m₂'
        hEpsSym hEpsPos hSymB₁.wk hPSDB₁.wk)
    have hKronPos := positivePivots_matKron A₁ B_eps m₁' m₂' hSymA₁.wk hPosA₁.wk hBepsSym hBepsPos
    have hKronSym := symmetric_matKron A₁ B_eps m₁' m₂' hSymA₁.wk hBepsSym
    have hQnonneg := posSemiDef_at (v := v)
      (posSemiDef_of_positivePivots (matKron A₁ B_eps m₁' m₁' m₂' m₂') (m₁' * m₂') hKronSym hKronPos)
    have hMatEq : Δ' ⊢[PRAAx] matEq (matKron A₁ B_eps m₁' m₁' m₂' m₂')
        (matAdd K_AB (scaleMat ε K_AI (m₁' * m₂') (m₁' * m₂')) (m₁' * m₂') (m₁' * m₂'))
        (m₁' * m₂') (m₁' * m₂') :=
      matEq_trans (matKron_add_right A₁ B₁ (scaleMat ε (identityMat m₂') m₂' m₂') m₁' m₁' m₂' m₂')
        (matAdd_congr_matEq (matEq_refl K_AB _ _) (matKron_scale_right ε A₁ (identityMat m₂') m₁' m₁' m₂' m₂'))
    have hQeq := rationalEq_trans (quadForm_congr_matEq (u := v) hMatEq)
      (rationalEq_trans (quadForm_matAdd_metric K_AB (scaleMat ε K_AI _ _) v (m₁' * m₂'))
        (rationalEq_add_congr (rationalEq_refl a) (quadForm_scaleMat ε K_AI v (m₁' * m₂'))))
    exact rationalLE_of_rationalEq_right hQeq hQnonneg)
  simpa only [Δ, K_AB, a, A₁, B₁, m₁', m₂', v, Syn.shift,
    RationalKroneckerProduct.subst_matKron, PTm.subst_mul] using hElim

/-- **Kronecker Product PSD Closure**: for symmetric PSD `A` (`m₁ × m₁`) and symmetric PSD
`B` (`m₂ × m₂`), `A ⊗ B` is symmetric PSD (`(m₁ * m₂) × (m₁ * m₂)`). -/
theorem posSemiDef_matKron (A B m₁ m₂ : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m₁) (hPSDA : Γ ⊢[PRAAx] posSemiDef A m₁)
    (hSymB : Γ ⊢[PRAAx] symmetric B m₂) (hPSDB : Γ ⊢[PRAAx] posSemiDef B m₂) :
    Γ ⊢[PRAAx] posSemiDef (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  unfold posSemiDef
  refine .allI ?_
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁' := Syn.shift m₁; let m₂' := Syn.shift m₂
  let v : PTm (n + 1) := var 0
  let Δ := Γ.map Fm.shift
  have hSymA₁ : Δ ⊢[PRAAx] symmetric A₁ m₁' := by
    simpa only [Δ, A₁, m₁', Fm.shift, Syn.shift, subst_symmetric] using hSymA.shift
  have hPSDA₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁' := by
    simpa only [Δ, A₁, m₁', Fm.shift, Syn.shift, subst_posSemiDef] using hPSDA.shift
  have hSymB₁ : Δ ⊢[PRAAx] symmetric B₁ m₂' := by
    simpa only [Δ, B₁, m₂', Fm.shift, Syn.shift, subst_symmetric] using hSymB.shift
  have hPSDB₁ : Δ ⊢[PRAAx] posSemiDef B₁ m₂' := by
    simpa only [Δ, B₁, m₂', Fm.shift, Syn.shift, subst_posSemiDef] using hPSDB.shift
  let K_AB := matKron A₁ B₁ m₁' m₁' m₂' m₂'
  let K_IB := matKron (identityMat m₁') B₁ m₁' m₁' m₂' m₂'
  let a := quadForm K_AB v (m₁' * m₂')
  let c := quadForm K_IB v (m₁' * m₂')
  have hc : Δ ⊢[PRAAx] rationalLE scalarZero c :=
    posSemiDef_at (v := v) (posSemiDef_matKron_posDef_left (identityMat m₁') B₁ m₁' m₂'
      (symmetric_identityMat m₁') (positivePivots_identityMat m₁') hSymB₁ hPSDB₁)
  have hElim := nonneg_of_add_pos_mul_nonneg (a := a) (c := c) hc (fun ε hEps => by
    let Δ' := positive (negative a) :: Δ
    let A_eps := matAdd A₁ (scaleMat ε (identityMat m₁') m₁' m₁') m₁' m₁'
    have hEpsSym : Δ' ⊢[PRAAx] symmetric (scaleMat ε (identityMat m₁') m₁' m₁') m₁' :=
      symmetric_scaleMat ε (identityMat m₁') m₁' (symmetric_identityMat m₁')
    have hEpsPos : Δ' ⊢[PRAAx] positivePivots (scaleMat ε (identityMat m₁') m₁' m₁') m₁' :=
      positivePivots_scaleMat ε (identityMat m₁') m₁' hEps
        (symmetric_identityMat m₁') (positivePivots_identityMat m₁')
    have hAepsSym := symmetric_matAdd A₁ _ m₁' hSymA₁.wk hEpsSym
    have hAepsPos := positivePivots_congr_matEq
      (matAdd_comm (scaleMat ε (identityMat m₁') m₁' m₁') A₁ m₁' m₁')
      (positivePivots_matAdd_psd (scaleMat ε (identityMat m₁') m₁' m₁') A₁ m₁'
        hEpsSym hEpsPos hSymA₁.wk hPSDA₁.wk)
    have hKronPSD := posSemiDef_matKron_posDef_left A_eps B₁ m₁' m₂'
      hAepsSym hAepsPos hSymB₁.wk hPSDB₁.wk
    have hQnonneg := posSemiDef_at (v := v) hKronPSD
    have hMatEq : Δ' ⊢[PRAAx] matEq (matKron A_eps B₁ m₁' m₁' m₂' m₂')
        (matAdd K_AB (scaleMat ε K_IB (m₁' * m₂') (m₁' * m₂')) (m₁' * m₂') (m₁' * m₂'))
        (m₁' * m₂') (m₁' * m₂') :=
      matEq_trans (matKron_add_left A₁ (scaleMat ε (identityMat m₁') m₁' m₁') B₁ m₁' m₁' m₂' m₂')
        (matAdd_congr_matEq (matEq_refl K_AB _ _) (matKron_scale_left ε (identityMat m₁') B₁ m₁' m₁' m₂' m₂'))
    have hQeq := rationalEq_trans (quadForm_congr_matEq (u := v) hMatEq)
      (rationalEq_trans (quadForm_matAdd_metric K_AB (scaleMat ε K_IB _ _) v (m₁' * m₂'))
        (rationalEq_add_congr (rationalEq_refl a) (quadForm_scaleMat ε K_IB v (m₁' * m₂'))))
    exact rationalLE_of_rationalEq_right hQeq hQnonneg)
  simpa only [Δ, K_AB, a, A₁, B₁, m₁', m₂', v, Syn.shift,
    RationalKroneckerProduct.subst_matKron, PTm.subst_mul] using hElim

/-- Left Loewner monotonicity of the Kronecker product:
`A ⪯ B` (symmetric) and `0 ⪯ C` (symmetric) ⇒ `A ⊗ C ⪯ B ⊗ C`. -/
theorem loewnerLe_matKron_left (A B C m₁ m₂ : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m₁) (hSymB : Γ ⊢[PRAAx] symmetric B m₁)
    (hSymC : Γ ⊢[PRAAx] symmetric C m₂) (hPSDC : Γ ⊢[PRAAx] posSemiDef C m₂)
    (hLe : Γ ⊢[PRAAx] loewnerLe A B m₁) :
    Γ ⊢[PRAAx] loewnerLe (matKron A C m₁ m₁ m₂ m₂) (matKron B C m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  have hDiffSym := symmetric_matSub B A m₁ hSymB hSymA
  have hDiffPSD := (loewnerLe_iff_posSemiDef_matSub A B m₁).iffMp hLe
  have hKronPSD := posSemiDef_matKron (matSub B A m₁ m₁) C m₁ m₂ hDiffSym hDiffPSD hSymC hPSDC
  exact loewnerLe_of_matSub_posSemiDef _ _ (m₁ * m₂)
    (posSemiDef_congr_matEq (matKron_sub_left B A C m₁ m₁ m₂ m₂) hKronPSD)

/-- Right Loewner monotonicity of the Kronecker product:
`0 ⪯ A` (symmetric) and `B ⪯ C` (symmetric) ⇒ `A ⊗ B ⪯ A ⊗ C`. -/
theorem loewnerLe_matKron_right (A B C m₁ m₂ : PTm n)
    (hSymA : Γ ⊢[PRAAx] symmetric A m₁) (hPSDA : Γ ⊢[PRAAx] posSemiDef A m₁)
    (hSymB : Γ ⊢[PRAAx] symmetric B m₂) (hSymC : Γ ⊢[PRAAx] symmetric C m₂)
    (hLe : Γ ⊢[PRAAx] loewnerLe B C m₂) :
    Γ ⊢[PRAAx] loewnerLe (matKron A B m₁ m₁ m₂ m₂) (matKron A C m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  have hDiffSym := symmetric_matSub C B m₂ hSymC hSymB
  have hDiffPSD := (loewnerLe_iff_posSemiDef_matSub B C m₂).iffMp hLe
  have hKronPSD := posSemiDef_matKron A (matSub C B m₂ m₂) m₁ m₂ hSymA hPSDA hDiffSym hDiffPSD
  exact loewnerLe_of_matSub_posSemiDef _ _ (m₁ * m₂)
    (posSemiDef_congr_matEq (matKron_sub_right A C B m₁ m₁ m₂ m₂) hKronPSD)

/-- Two-sided Loewner monotonicity of the Kronecker product:
`0 ⪯ A₁ ⪯ B₁` and `0 ⪯ A₂ ⪯ B₂` ⇒ `A₁ ⊗ A₂ ⪯ B₁ ⊗ B₂`. -/
theorem loewnerLe_matKron (A₁ B₁ A₂ B₂ m₁ m₂ : PTm n)
    (hSymA₁ : Γ ⊢[PRAAx] symmetric A₁ m₁) (hPSDA₁ : Γ ⊢[PRAAx] posSemiDef A₁ m₁)
    (hSymB₁ : Γ ⊢[PRAAx] symmetric B₁ m₁)
    (hSymA₂ : Γ ⊢[PRAAx] symmetric A₂ m₂) (hPSDA₂ : Γ ⊢[PRAAx] posSemiDef A₂ m₂)
    (hSymB₂ : Γ ⊢[PRAAx] symmetric B₂ m₂)
    (h1 : Γ ⊢[PRAAx] loewnerLe A₁ B₁ m₁) (h2 : Γ ⊢[PRAAx] loewnerLe A₂ B₂ m₂) :
    Γ ⊢[PRAAx] loewnerLe (matKron A₁ A₂ m₁ m₁ m₂ m₂) (matKron B₁ B₂ m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  have hPSDB₁ : Γ ⊢[PRAAx] posSemiDef B₁ m₁ := by
    unfold posSemiDef
    refine .allI ?_
    let A₁' := Syn.shift A₁; let B₁' := Syn.shift B₁; let m₁' := Syn.shift m₁
    have hA₁' : (Γ.map Fm.shift) ⊢[PRAAx] posSemiDef A₁' m₁' := by
      simpa only [A₁', m₁', Fm.shift, Syn.shift, subst_posSemiDef] using hPSDA₁.shift
    have h1' : (Γ.map Fm.shift) ⊢[PRAAx] loewnerLe A₁' B₁' m₁' := by
      simpa only [A₁', B₁', m₁', Fm.shift, Syn.shift, subst_loewnerLe] using h1.shift
    exact transitive (posSemiDef_at (v := var 0) hA₁') (loewnerLe_at (v := var 0) h1')
  exact loewnerLe_trans (loewnerLe_matKron_left A₁ B₁ A₂ m₁ m₂ hSymA₁ hSymB₁ hSymA₂ hPSDA₂ h1)
    (loewnerLe_matKron_right B₁ A₂ B₂ m₁ m₂ hSymB₁ hPSDB₁ hSymA₂ hSymB₂ h2)

/-! ## Section 5: `∗`-Algebra Trace-Form Spectral & Box Corollaries -/

private theorem succ_pred_of_one_le {m : PTm n} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] m ≐ succ (pred m) := by
  refine .orE (zero_or_succ m) ?_ Prf.hyp0
  have h01 : ((m ≐ zero) :: Γ) ⊢[PRAAx] le one zero :=
    le_congr (.eqRefl one) Prf.hyp0 hm.wk
  exact .botE _ (lt_irrefl zero _ h01)

private theorem loewnerLe_congr_dim {A B m₁ m₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hLe : Γ ⊢[PRAAx] loewnerLe A B m₁) :
    Γ ⊢[PRAAx] loewnerLe A B m₂ := by
  ipra_eqSubsts (loewnerLe (var 1) (var 2) (var 0) : Fm PTm 3) with [hm, .eqRefl A, .eqRefl B] from hLe
    using [subst_loewnerLe]

private theorem scaleMat_congr_full {s s' A A' M M' N N' : PTm n}
    (hs : Γ ⊢[PRAAx] s ≐ s') (hA : Γ ⊢[PRAAx] A ≐ A')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] scaleMat s A M N ≐ scaleMat s' A' M' N' := by
  ipra_congr (scaleMat (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hs, hA, hM, hN] using [subst_scaleMat]

private theorem identityMat_congr {m₁ m₂ : PTm n} (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] identityMat m₁ ≐ identityMat m₂ := by
  ipra_congr (identityMat (var 0) : PTm 1) with [hm] using [subst_identityMat]

private theorem matTrace_congr_all {A A' m m' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] matTrace A m ≐ matTrace A' m' := by
  ipra_congr (matTrace (var 0) (var 1) : PTm 2) with [hA, hm] using [subst_matTrace]

private theorem power_congr_all {a a' k k' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] power a k ≐ power a' k' := by
  ipra_congr (power (var 0) (var 1) : PTm 2) with [ha, hk] using [subst_power]

private theorem natCode_congr_all {a a' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] natCode a ≐ natCode a' := by
  ipra_congr (natCode (var 0) : PTm 1) with [ha] using [subst_natCode]

private theorem rayleigh_lower_det_trace_of_pos (A m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hSym : Γ ⊢[PRAAx] symmetric A m)
    (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] loewnerLe
      (scaleMat (divide (determinant A m) (multiply (natCode m) (power (matTrace A m) (pred m))))
        (identityMat m) m m)
      A m := by
  have hmS := succ_pred_of_one_le hm
  have hS := rayleigh_lower_det_trace A (pred m)
    (symmetric_congr_dim hmS hSym) (positivePivots_congr_dim hmS hPos)
  have eScal : Γ ⊢[PRAAx] divide (determinant A (succ (pred m)))
      (multiply (natCode (succ (pred m))) (power (matTrace A (succ (pred m))) (pred m))) ≐
      divide (determinant A m) (multiply (natCode m) (power (matTrace A m) (pred m))) :=
    divide_congr (determinant_congr (.eqRefl A) hmS.eqSymm)
      (multiply_congr (natCode_congr_all hmS.eqSymm)
        (power_congr_all (matTrace_congr_all (.eqRefl A) hmS.eqSymm) (.eqRefl (pred m))))
  have eSc : Γ ⊢[PRAAx]
      scaleMat (divide (determinant A (succ (pred m)))
        (multiply (natCode (succ (pred m))) (power (matTrace A (succ (pred m))) (pred m))))
        (identityMat (succ (pred m))) (succ (pred m)) (succ (pred m)) ≐
      scaleMat (divide (determinant A m) (multiply (natCode m) (power (matTrace A m) (pred m))))
        (identityMat m) m m :=
    scaleMat_congr_full eScal (identityMat_congr hmS.eqSymm) hmS.eqSymm hmS.eqSymm
  exact loewnerLe_congr_matEq (matEq_of_eq (M := m) (N := m) eSc) (matEq_refl A m m)
    (loewnerLe_congr_dim hmS.eqSymm hS)

/-- **Trace-form determinant AM–GM bound**:
`(v h)^{v h} · det(T)^v · det(G) ≤ tr(H₀(G))^{v h}` for symmetric SPD `H₀(G) = traceForm T G v h`. -/
theorem traceForm_det_le_trace_amgm (T G v h : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v * h))
    (hPos : Γ ⊢[PRAAx] positivePivots (traceForm T G v h) (v * h)) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (power (natCode (v * h)) (v * h))
        (multiply (power (determinant T h) v) (determinant G (v * h))))
      (power (matTrace (traceForm T G v h) (v * h)) (v * h)) :=
  rationalLE_of_rationalEq_left
    (rationalEq_multiply_congr (rationalEq_refl _) (determinant_traceForm T G v h))
    (det_le_trace_amgm (traceForm T G v h) (v * h) hSym hPos)

/-- **Trace-form Rayleigh lower spectral bound**:
`(det(T)^v det(G)) / ((vh) · tr(H₀(G))^{vh - 1}) · I_{vh} ⪯ traceForm T G v h`. -/
theorem traceForm_rayleigh_lower_det_trace (T G v h : PTm n)
    (hv : Γ ⊢[PRAAx] le one v) (hh : Γ ⊢[PRAAx] le one h)
    (hSym : Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v * h))
    (hPos : Γ ⊢[PRAAx] positivePivots (traceForm T G v h) (v * h)) :
    let H₀ := traceForm T G v h
    let c := divide (multiply (power (determinant T h) v) (determinant G (v * h)))
      (multiply (natCode (v * h)) (power (matTrace H₀ (v * h)) (pred (v * h))))
    Γ ⊢[PRAAx] loewnerLe (scaleMat c (identityMat (v * h)) (v * h) (v * h)) H₀ (v * h) := by
  intro H₀ c
  have hvh : Γ ⊢[PRAAx] le one (v * h) := one_le_mul_of_one_le hv hh
  have hLow := rayleigh_lower_det_trace_of_pos H₀ (v * h) hvh hSym hPos
  have hDet : Γ ⊢[PRAAx] rationalEq (determinant H₀ (v * h))
      (multiply (power (determinant T h) v) (determinant G (v * h))) :=
    determinant_traceForm T G v h
  have hTrPos : Γ ⊢[PRAAx] positive (matTrace H₀ (v * h)) :=
    posDef_trace_pos hvh hSym hPos
  have hDenPos : Γ ⊢[PRAAx] positive
      (multiply (natCode (v * h)) (power (matTrace H₀ (v * h)) (pred (v * h)))) :=
    positive_mul (positive_natCode_of_pos hvh)
      (positive_power (matTrace H₀ (v * h)) (pred (v * h)) hTrPos)
  have hScalEq := divide_rationalEq_congr (positive_nonzero hDenPos) hDet (rationalEq_refl _)
  have hMat : Γ ⊢[PRAAx] matEq
      (scaleMat (divide (determinant H₀ (v * h))
        (multiply (natCode (v * h)) (power (matTrace H₀ (v * h)) (pred (v * h)))))
        (identityMat (v * h)) (v * h) (v * h))
      (scaleMat c (identityMat (v * h)) (v * h) (v * h)) (v * h) (v * h) :=
    matEq_of_eq (M := v * h) (N := v * h)
      (scaleMat_congr_full hScalEq (.eqRefl _) (.eqRefl _) (.eqRefl _))
  exact loewnerLe_congr_matEq hMat (matEq_refl H₀ (v * h) (v * h)) hLow

/-- **Trace-form inverse-trace upper bound**:
`tr((traceForm T G v h)⁻¹) ≤ ((vh) · tr(H₀)^{vh - 1}) / (det(T)^v · det(G))`
for symmetric SPD `H₀ = traceForm T G v h` with `1 ≤ v, h`. -/
theorem traceForm_ratInv_trace_le_det_trace (T G v h : PTm n)
    (hv : Γ ⊢[PRAAx] le one v) (hh : Γ ⊢[PRAAx] le one h)
    (hSym : Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v * h))
    (hPos : Γ ⊢[PRAAx] positivePivots (traceForm T G v h) (v * h)) :
    let H₀ := traceForm T G v h
    Γ ⊢[PRAAx] rationalLE (matTrace (ratInv H₀ (v * h)) (v * h))
      (divide (multiply (natCode (v * h)) (power (matTrace H₀ (v * h)) (pred (v * h))))
        (multiply (power (determinant T h) v) (determinant G (v * h)))) := by
  intro H₀
  have hvh : Γ ⊢[PRAAx] le one (v * h) := one_le_mul_of_one_le hv hh
  have hmS := succ_pred_of_one_le hvh
  have hSymS := symmetric_congr_dim hmS hSym
  have hPosS := positivePivots_congr_dim hmS hPos
  have hBnd := ratInv_trace_le_mul_trace_pow_div_det H₀ (pred (v * h)) hSymS hPosS
  have eInv : Γ ⊢[PRAAx] ratInv H₀ (succ (pred (v * h))) ≐ ratInv H₀ (v * h) := by
    ipra_congr (ratInv (var 0) (var 1) : PTm 2) with [.eqRefl H₀, hmS.eqSymm] using [subst_ratInv]
  have hLHS : Γ ⊢[PRAAx] rationalEq
      (matTrace (ratInv H₀ (succ (pred (v * h)))) (succ (pred (v * h))))
      (matTrace (ratInv H₀ (v * h)) (v * h)) :=
    rationalEq_of_eq (matTrace_congr_all eInv hmS.eqSymm)
  have hDet : Γ ⊢[PRAAx] rationalEq (determinant H₀ (succ (pred (v * h))))
      (multiply (power (determinant T h) v) (determinant G (v * h))) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl H₀) hmS.eqSymm))
      (determinant_traceForm T G v h)
  have hNum : Γ ⊢[PRAAx]
      multiply (natCode (succ (pred (v * h)))) (power (matTrace H₀ (succ (pred (v * h)))) (pred (v * h))) ≐
      multiply (natCode (v * h)) (power (matTrace H₀ (v * h)) (pred (v * h))) :=
    multiply_congr (natCode_congr_all hmS.eqSymm)
      (power_congr_all (matTrace_congr_all (.eqRefl H₀) hmS.eqSymm) (.eqRefl (pred (v * h))))
  have hDetPos : Γ ⊢[PRAAx] positive (determinant H₀ (succ (pred (v * h)))) :=
    positive_determinant_of_positivePivots H₀ (succ (pred (v * h))) hSymS hPosS
  have hRHS : Γ ⊢[PRAAx] rationalEq
      (divide (multiply (natCode (succ (pred (v * h)))) (power (matTrace H₀ (succ (pred (v * h)))) (pred (v * h))))
        (determinant H₀ (succ (pred (v * h)))))
      (divide (multiply (natCode (v * h)) (power (matTrace H₀ (v * h)) (pred (v * h))))
        (multiply (power (determinant T h) v) (determinant G (v * h)))) :=
    rationalEq_of_eq (divide_rationalEq_congr (positive_nonzero hDetPos) (rationalEq_of_eq hNum) hDet)
  exact rationalLE_of_rationalEq_right hRHS (rationalLE_of_rationalEq_left hLHS hBnd)

/-- **Trace-form change-of-basis entry bound**:
`(det(T)^v · det(G)) · U_{i,k}² ≤ tr(H₀(G))^{vh - 1} · (Uᵀ H₀(G) U)_{k,k}`
for symmetric SPD `H₀(G) = traceForm T G v h` with `1 ≤ v, h`, `i < vh`, `k < r`. -/
theorem traceForm_changeOfBasis_entry_sq_le_det_trace (T G U v h r i k : PTm n)
    (hv : Γ ⊢[PRAAx] le one v) (hh : Γ ⊢[PRAAx] le one h)
    (hi : Γ ⊢[PRAAx] lt i (v * h)) (hk : Γ ⊢[PRAAx] lt k r)
    (hSym : Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v * h))
    (hPos : Γ ⊢[PRAAx] positivePivots (traceForm T G v h) (v * h)) :
    let H₀ := traceForm T G v h
    Γ ⊢[PRAAx] rationalLE
      (multiply (multiply (power (determinant T h) v) (determinant G (v * h)))
        (multiply (cell U i k) (cell U i k)))
      (multiply (power (matTrace H₀ (v * h)) (pred (v * h)))
        (cell (metricGram H₀ U (v * h) r) k k)) := by
  intro H₀
  have hmS := succ_pred_of_one_le (one_le_mul_of_one_le hv hh)
  have hBnd := changeOfBasis_entry_sq_le_det_trace H₀ U (pred (v * h)) r i k
    (lt_congr (.eqRefl i) hmS hi) hk
    (symmetric_congr_dim hmS hSym) (positivePivots_congr_dim hmS hPos)
  have hDet : Γ ⊢[PRAAx] rationalEq (determinant H₀ (succ (pred (v * h))))
      (multiply (power (determinant T h) v) (determinant G (v * h))) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl H₀) hmS.eqSymm))
      (determinant_traceForm T G v h)
  have hLHS : Γ ⊢[PRAAx] rationalEq
      (multiply (determinant H₀ (succ (pred (v * h)))) (multiply (cell U i k) (cell U i k)))
      (multiply (multiply (power (determinant T h) v) (determinant G (v * h)))
        (multiply (cell U i k) (cell U i k))) :=
    rationalEq_multiply_congr hDet (rationalEq_refl _)
  have eGram : Γ ⊢[PRAAx] metricGram H₀ U (succ (pred (v * h))) r ≐ metricGram H₀ U (v * h) r := by
    ipra_congr (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl H₀, .eqRefl U, hmS.eqSymm, .eqRefl r] using [subst_metricGram]
  have hCell : Γ ⊢[PRAAx] cell (metricGram H₀ U (succ (pred (v * h))) r) k k ≐
      cell (metricGram H₀ U (v * h) r) k k :=
    cell_congr eGram (.eqRefl k) (.eqRefl k)
  have hRHS := rationalEq_of_eq (multiply_congr
    (power_congr_all (matTrace_congr_all (.eqRefl H₀) hmS.eqSymm) (.eqRefl (pred (v * h))))
    hCell)
  exact rationalLE_of_rationalEq_right hRHS (rationalLE_of_rationalEq_left hLHS hBnd)

/-- **Weighted trace-metric Rayleigh lower spectral bound**:
`(det(diag(w))^h det(T)^v) / ((vh) · tr(weightedTraceMetric w T v h)^{vh - 1}) · I_{vh} ⪯ weightedTraceMetric w T v h`. -/
theorem weightedTraceMetric_rayleigh_lower_det_trace (w T v h : PTm n)
    (hv : Γ ⊢[PRAAx] le one v) (hh : Γ ⊢[PRAAx] le one h)
    (hw : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift v) ⟶ positive (entry (Syn.shift w) (var 0))))
    (hTsym : Γ ⊢[PRAAx] symmetric T h) (hTpos : Γ ⊢[PRAAx] positivePivots T h) :
    let W := weightedTraceMetric w T v h
    let c := divide (multiply (power (determinant (diagMat v w) v) h) (power (determinant T h) v))
      (multiply (natCode (v * h)) (power (matTrace W (v * h)) (pred (v * h))))
    Γ ⊢[PRAAx] loewnerLe (scaleMat c (identityMat (v * h)) (v * h) (v * h)) W (v * h) := by
  intro W c
  have hvh : Γ ⊢[PRAAx] le one (v * h) := one_le_mul_of_one_le hv hh
  have hWsym : Γ ⊢[PRAAx] symmetric W (v * h) :=
    symmetric_matKron (diagMat v w) T v h (symmetric_diagMat v w) hTsym
  have hWpos : Γ ⊢[PRAAx] positivePivots W (v * h) :=
    positivePivots_weightedTraceMetric w T v h hw hTsym hTpos
  have hLow := rayleigh_lower_det_trace_of_pos W (v * h) hvh hWsym hWpos
  have hDet : Γ ⊢[PRAAx] rationalEq (determinant W (v * h))
      (multiply (power (determinant (diagMat v w) v) h) (power (determinant T h) v)) :=
    determinant_weightedTraceMetric w T v h
  have hTrPos : Γ ⊢[PRAAx] positive (matTrace W (v * h)) :=
    posDef_trace_pos hvh hWsym hWpos
  have hDenPos : Γ ⊢[PRAAx] positive
      (multiply (natCode (v * h)) (power (matTrace W (v * h)) (pred (v * h)))) :=
    positive_mul (positive_natCode_of_pos hvh)
      (positive_power (matTrace W (v * h)) (pred (v * h)) hTrPos)
  have hScalEq := divide_rationalEq_congr (positive_nonzero hDenPos) hDet (rationalEq_refl _)
  have hMat : Γ ⊢[PRAAx] matEq
      (scaleMat (divide (determinant W (v * h))
        (multiply (natCode (v * h)) (power (matTrace W (v * h)) (pred (v * h)))))
        (identityMat (v * h)) (v * h) (v * h))
      (scaleMat c (identityMat (v * h)) (v * h) (v * h)) (v * h) (v * h) :=
    matEq_of_eq (M := v * h) (N := v * h)
      (scaleMat_congr_full hScalEq (.eqRefl _) (.eqRefl _) (.eqRefl _))
  exact loewnerLe_congr_matEq hMat (matEq_refl W (v * h) (v * h)) hLow

/-! ## Section 6: Axiom Audit -/

#print axioms matHadamard_congr
#print axioms matHadamard_at
#print axioms matHadamard_congr_matEq
#print axioms matHadamard_comm
#print axioms matHadamard_assoc
#print axioms matHadamard_add_left
#print axioms matHadamard_add_right
#print axioms matHadamard_neg_left
#print axioms matHadamard_sub_left
#print axioms matHadamard_sub_right
#print axioms matHadamard_scale_left
#print axioms matHadamard_scale_right
#print axioms matHadamard_zero_left
#print axioms matHadamard_zero_right
#print axioms transpose_matHadamard
#print axioms symmetric_matHadamard
#print axioms matHadamard_subMat
#print axioms matHadamard_diag_entry
#print axioms matHadamard_rank1
#print axioms posSemiDef_matHadamard_rank1
#print axioms posSemiDef_matHadamard_of_posDef_left
#print axioms posSemiDef_matHadamard
#print axioms positivePivots_matHadamard
#print axioms loewnerLe_matHadamard_left
#print axioms loewnerLe_matHadamard_right
#print axioms loewnerLe_matHadamard
#print axioms oppenheim_det_ge_det_diagProd
#print axioms oppenheim_det_ge_diagProd_det
#print axioms oppenheim_det_ge_det_mul_det
#print axioms posSemiDef_matKron
#print axioms loewnerLe_matKron_left
#print axioms loewnerLe_matKron_right
#print axioms loewnerLe_matKron
#print axioms traceForm_det_le_trace_amgm
#print axioms traceForm_rayleigh_lower_det_trace
#print axioms traceForm_ratInv_trace_le_det_trace
#print axioms traceForm_changeOfBasis_entry_sq_le_det_trace
#print axioms weightedTraceMetric_rayleigh_lower_det_trace

end LeanProofs.IPRA.Analysis.RationalSchurProductAndOppenheim

