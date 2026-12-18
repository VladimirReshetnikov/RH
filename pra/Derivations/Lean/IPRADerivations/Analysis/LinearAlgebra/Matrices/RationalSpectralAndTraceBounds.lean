import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.Inequalities.Weighted.WeightedAMGM

/-!
# Spectral, Trace, Rayleigh, Change-of-Basis, and Trace–Determinant AM–GM Bounds

General rational linear algebra module (outside `GRH/`) proving:

1. **Section 1 — Rational Positivity Dichotomy, Epsilon Elimination & PSD/SPD Trace Calculus**:
   - `nonneg_or_neg_pos`, `not_nonneg_of_neg_pos`, `nonneg_of_add_pos_mul_nonneg`: rational
     trichotomy and exact epsilon-perturbation elimination (passing from `A + ε I ≻ 0` to `A ⪰ 0`).
   - `posSemiDef_diag_nonneg`, `posSemiDef_trace_nonneg`, `posDef_trace_pos`,
     `diag_le_trace_of_posSemiDef`.
   - `trace_mul_posDef_posSemiDef_nonneg`, `trace_mul_posSemiDef_nonneg`: `0 ≤ tr(A B)` for PSD `A, B`.
   - `loewnerLe_trace_mul_le` and `loewnerLe_trace_sq_le` (`0 ⪯ C ⪯ D → tr(C²) ≤ tr(D²)`).
   - `posDef_le_trace_id`, `posSemiDef_le_trace_id` (`0 ⪯ A ⪯ tr(A) I`),
     `quadForm_le_trace_normSq`, and `trace_mul_le_mul_trace` (`tr(A B) ≤ tr(A) tr(B)`).
2. **Section 2 — Swap Conjugation, Inverse-Diagonal Schur Formula, and Hadamard Trace Bounds**:
   - `transpose_swapMat`, `swapMat_nonzero_det`, `swapMat_det_sq_eq_one`, and swap-conjugation
     laws (`swapMat_conj_positivePivots`, `swapMat_conj_det`, `swapMat_conj_trace`,
     `swapMat_conj_ratInv`, `swapMat_conj_at`, `ratInv_swapMat_conj_at`).
   - `ratInv_last_diag_eq_det_div`: exact identity `(M⁻¹)_{m,m} = det(M₁₁) / det(M)`.
   - `hadamard_det_le_diag_prod`, `det_le_trace_pow`: `det(A) ≤ ∏ A_{k,k} ≤ tr(A)^m`.
   - `ratInv_diag_le_trace_pow_div_det_mul`, `ratInv_diag_le_trace_pow_div_det`,
     `ratInv_trace_le_mul_trace_pow_div_det_mul`, `ratInv_trace_le_mul_trace_pow_div_det`.
3. **Section 3 — Rayleigh Lower Floor, Change-of-Basis Box, and Rational `m`-Variable AM–GM**:
   - `rayleigh_lower_inv_trace` (`tr(A⁻¹)⁻¹ I ⪯ A`), `rayleigh_lower_det_trace`
     (`det(A) / (m · tr(A)^{m-1}) I ⪯ A`), `rayleigh_lower_det_trace_vec`, `rayleigh_sandwich_det_trace`.
   - `colVec` and bounded change-of-basis / lattice-isometry box estimates
     (`changeOfBasis_col_norm_le_inv_trace`, `changeOfBasis_col_norm_le_det_trace`,
      `changeOfBasis_entry_sq_le_inv_diag`, `changeOfBasis_entry_sq_le_det_trace`,
      `changeOfBasis_frobenius_le_det_trace`).
   - `rational_amgm_one_step`, `rational_amgm_list` (`m^m · ∏ f_i ≤ (∑ f_i)^m`),
     `det_le_trace_amgm` (`m^m · det(A) ≤ tr(A)^m`), and `ratInv_diag_le_trace_amgm_div_det`.
4. **Section 4 — Axiom Audit**.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalSpectralAndTraceBounds

open_ipra
open LeanProofs.IPRA
  (one two inst2 subst_inst2 congrInst2 subst_repl_shift pw pw_zero pw_succ pw_one
   monus_self one_mul zero_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_sq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_nonnegative
  natCode_add natCode_multiply natCode_order add_monotone)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE
  rationalLE_congr rationalEq_congr reflexive transitive antisymm eq_le)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative add_associative
  multiply_commutative multiply_associative multiply_add multiply_negative negative_involution
  positive_product)
open RationalArithmetic (add multiply negative recode represents subst_represents
  subst_add subst_multiply subst_negative order_of_representations
  add_guard multiply_guard negative_guard recode_guard
  add_value multiply_value negative_value product_denominator_positive)
open RationalDivision (subtract subst_subtract subtract_congr reciprocal subst_reciprocal reciprocal_congr
  divide subst_divide divide_congr positive subst_positive
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  recode_eq_of_rationalEq rationalEq_add_congr rationalEq_multiply_congr
  rationalEq_negative_congr rationalEq_subtract_congr
  add_rationalEq_congr multiply_rationalEq_congr divide_rationalEq_congr
  add_zero_left add_zero_right add_subtract_cancel add_subtract_cancel_left
  subtract_self multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
  multiply_reciprocal_left multiply_reciprocal_right divide_self divide_zero_left
  multiply_divide_cancel divide_multiply_right positive_nonzero positive_represents)
open RationalFiniteSum (sum subst_sum term sum_ext termwiseEq)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne
  scalar_zero_represents)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNonnegativeFiniteSums (sum_nonnegative entry_le_sum product_nonnegative prefix_le)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalNormalForm (wellFormed normalize_fixed_point denominator_positive)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq not_nonzero_of_rationalEq_zero)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ powerF)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalMatrixAlgebra (cell_congr identityMat subst_identityMat identityMat_at
  identityMat_diag identityMat_off diagMat subst_diagMat matEq subst_matEq matEq_intro matEq_at
  matEq_refl matEq_symm matEq_trans matEq_of_eq matMul subst_matMul matMul_cell_embedding
  matMul_congr matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left matMul_id_right
  matMul_diag_left matMul_diag_right determinant_congr determinant_congr_matEq determinant_matMul
  determinant_identityMat)
open RationalBlockMatrices (subMat subst_subMat subMat_at
  hcatMat subst_hcatMat hcatMat_left hcatMat_right
  vcatMat subst_vcatMat vcatMat_top vcatMat_bot
  blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg matNeg_at
  matNeg_congr_matEq matAdd subst_matAdd matAdd_at matAdd_congr_matEq matAdd_zero_left
  matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc matMul_zero_left matMul_zero_right
  transpose_zeroMat transpose_identityMat matEq_vcatMat matEq_hcatMat matMul_vcat_left
  matMul_hcat_vcat blockLowerTri subst_blockLowerTri blockLowerTri_br blockUpperTri subst_blockUpperTri
  determinant_blockLowerTri determinant_blockUpperTri determinant_transpose)
open RationalElementaryMatrices (swapIdx subst_swapIdx swapIdx_congr swapIdx_r swapIdx_s swapIdx_other
  swapIdx_lt swapIdx_invol swapMat subst_swapMat swapMat_at swapMat_hit swapMat_miss
  matMul_swap_left)
open RationalLocalDefect (matEq_subMat matEq_subMat_vcat_bot matEq_subMat_hcat_right matEq_vcat_subMat
  matMul_subMat_rows matMul_subMat_cols)
open RationalLocalExceptional (matMul_add_right matMul_add_left matNeg_eq_scaleMat matMul_neg_left
  matMul_neg_right scaleMat_add scaleMat_neg)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one determinant_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalBlockSchur (blk subst_blk blk_at blk_congr_matEq blockSchur subst_blockSchur
  blockSchur_congr_matEq determinant_blockSchur matMul_blockLowerTri_schur
  swapMat_mul_self determinant_swapMat_ne swapMat_self matEq_vcat_hcat_subMat)
open RationalLiftChainExchange (ratProd subst_ratProd ratProd_zero ratProd_succ ratProd_congr
  nonzero_right_of_multiply nonzero_left_of_multiply metricGram_congr_matEq)
open RationalSymmetricFactorization (symmetric subst_symmetric symmetric_at
  positivePivots subst_positivePivots positive_pivots_nonzero
  pivotWeight pivotScale unitFactor
  scaledFactor subst_scaledFactor pivot_weight_at pivot_scale_at
  positive_pivots_weights positive_pivots_factor_nonzero symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq
  matSub_zero_right matSub_self matAdd_sub_cancel matMul_sub_left matMul_sub_right
  diagSumBody inst2_diagSumBody matTrace matTrace_congr matTrace_congr_matEq subst_matTrace
  matTrace_well_formed matTrace_zero matTrace_id matTrace_add matTrace_scale matTrace_neg
  matTrace_sub matTrace_transpose matTrace_mul_cyclic
  metricGram subst_metricGram metricGram_symmetric)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right
  ratInv_congr_matEq ratInv_symmetric ratInv_matMul ratInv_transpose
  symmetric_to_matEq_transpose symmetric_of_matEq_transpose
  pd_factor_matEq pd_metric_isDiag pd_metric_diag_nonzero
  positive_nonneg positive_reciprocal positive_mul metric_eq_diagMat
  rationalLE_of_rationalEq rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right
  rationalLE_add_nonneg rationalLE_mul_nonneg
  bilinearForm subst_bilinearForm quadForm subst_quadForm stdBasisVec subst_stdBasisVec
  dotForm subst_dotForm short_vector_coord_box_bound pd_diag_positive
  metric_cauchy_schwarz)
open RationalOrthogonalBasis (positive_of_rationalEq positive_of_le_pos positive_left_of_mul_pos
  positive_congr symmetric_congr_matEq positivePivots_congr_matEq)
open RationalPositiveDefiniteEquivalence (posSemiDef subst_posSemiDef posDef subst_posDef
  loewnerLe subst_loewnerLe posSemiDef_at posDef_at loewnerLe_at
  bilinearForm_symm quadForm_congr_matEq quadForm_metricGram quadForm_stdBasisVec
  quadForm_zero_vec quadForm_matAdd_metric quadForm_matSub_metric quadForm_scaleMat
  symmetric_principal_subMat symmetric_scaleMat symmetric_matAdd symmetric_matSub
  posDef_of_positivePivots posDef_iff_positivePivots posSemiDef_of_positivePivots
  posSemiDef_of_posDef positivePivots_scaleMat positivePivots_matAdd_psd
  positivePivots_identityMat positivePivots_principal_subMat positivePivots_ratInv
  positivePivots_metricGram_of_inj)
open RationalLoewnerAndFischer (determinant_one positive_power rationalLE_mul_pos_left
  rationalLE_cancel_pos_left loewnerLe_refl loewnerLe_trans loewnerLe_iff_posSemiDef_matSub
  loewnerLe_congr_matEq loewnerLe_scaleMat loewnerLe_add loewnerLe_metricGram loewnerLe_ratInv
  positivePivots_of_loewnerLe positive_determinant_of_positivePivots
  blockDetBody inst2_blockDetBody diagBlockDetProd subst_diagBlockDetProd diagBlockDetProd_zero
  diagBlockDetProd_succ block_hadamard_inequality)
open RationalGramDiagonal (metric subst_metric weightList weight_read subst_weightList positiveWeights)
open LeanProofs.IPRA.Analysis.WeightedAMGM (one_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Small Syntax, Rational, and Matrix Helpers -/

@[simp] private theorem subst_zero' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (zero : PTm k) = (zero : PTm l) := by
  simp [PTm.subst_zero]

@[simp] private theorem subst_one' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (one : PTm k) = (one : PTm l) := by
  simp [one, PTm.subst_succ, PTm.subst_zero]

@[simp] private theorem subst_two' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (two : PTm k) = (two : PTm l) := by
  simp [two, one, PTm.subst_succ, PTm.subst_zero]

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a := zero_add a
private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a := add_zero a
private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) := le_add_right a b
private theorem ipra_add_one_eq_succ (a : PTm n) : Γ ⊢[PRAAx] a + one ≐ succ a :=
  (add_succ a zero).eqTrans (congrSucc (add_zero a))
private theorem ipra_zero_lt_one : Γ ⊢[PRAAx] lt zero one := le_refl one
private theorem ipra_lt_succ (m : PTm n) : Γ ⊢[PRAAx] lt m (succ m) := le_refl (succ m)
private theorem ipra_monus_self (m : PTm n) : Γ ⊢[PRAAx] monus m m ≐ zero := monus_self m
private theorem symmetric_identityMat (m : PTm n) : Γ ⊢[PRAAx] symmetric (identityMat m) m :=
  symmetric_of_matEq_transpose (transpose_identityMat m)

private theorem ipra_add_lt_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt (a + b) (a + c) := by
  have hd := natEq (eq_add_of_le h)
  refine le_of_eq_add (d := monus c (succ b)) ?_
  apply deriveNat
  simp only [Q.mk_add, Q.mk_succ, map_add, map_one] at hd ⊢
  linear_combination hd

private theorem ipra_add_monus_lt {p q i : PTm n} (hpi : Γ ⊢[PRAAx] le p i)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) : Γ ⊢[PRAAx] lt (PTm.monus i p) q :=
  RationalPrimeValuationOrder.le_of_add_le_add_left (le_congr ((add_succ p (PTm.monus i p)).eqTrans
    (congrSucc (eq_add_of_le hpi).eqSymm)).eqSymm (.eqRefl (p + q)) hi)

private theorem ipra_mul_one (a : PTm n) : Γ ⊢[PRAAx] a * one ≐ a := by
  apply deriveNat
  simp only [one, Q.mk_mul, Q.mk_succ, Q.mk_zero, map_mul, map_add, map_zero, map_one]
  ring

private theorem ipra_add_mul_right (a b c : PTm n) :
    Γ ⊢[PRAAx] (a + b) * c ≐ a * c + b * c := by
  apply deriveNat
  simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
  ring

private theorem ipra_lt_one_eq_zero {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) : Γ ⊢[PRAAx] a ≐ zero :=
  le_antisymm (Order.le_of_lt_succ h) (zero_le a)

private theorem subMat_congr {A A' r0 r0' c0 c0' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r0 ≐ r0') (hc : Γ ⊢[PRAAx] c0 ≐ c0')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0' c0' M' N' := by
  ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hA, hr, hc, hM, hN] using [subst_subMat]

private theorem matEq_subMat_subMat {A r0 c0 M0 N0 r1 c1 M N : PTm n}
    (hM : Γ ⊢[PRAAx] le (r1 + M) M0) (hN : Γ ⊢[PRAAx] le (c1 + N) N0) :
    Γ ⊢[PRAAx] matEq (subMat (subMat A r0 c0 M0 N0) r1 c1 M N)
      (subMat A (r0 + r1) (c0 + c1) M N) M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let r0₂ := Syn.shift (Syn.shift r0); let c0₂ := Syn.shift (Syn.shift c0)
  let M0₂ := Syn.shift (Syn.shift M0); let N0₂ := Syn.shift (Syn.shift N0)
  let r1₂ := Syn.shift (Syn.shift r1); let c1₂ := Syn.shift (Syn.shift c1)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j N₂ :: lt i M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] le (r1₂ + M₂) M0₂ := by
    simpa only [Δ, r1₂, M₂, M0₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] le (c1₂ + N₂) N0₂ := by
    simpa only [Δ, c1₂, N₂, N0₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hN.shift.shift.wk.wk
  have hiM0 : Δ ⊢[PRAAx] lt (r1₂ + i) M0₂ := lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hM₂
  have hjN0 : Δ ⊢[PRAAx] lt (c1₂ + j) N0₂ := lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp0) hN₂
  have e1 := (subMat_at (subMat A₂ r0₂ c0₂ M0₂ N0₂) r1₂ c1₂ M₂ N₂ i j Prf.hyp1 Prf.hyp0).eqTrans
    (subMat_at A₂ r0₂ c0₂ M0₂ N0₂ (r1₂ + i) (c1₂ + j) hiM0 hjN0)
  have e2 : Δ ⊢[PRAAx] cell (subMat A₂ (r0₂ + r1₂) (c0₂ + c1₂) M₂ N₂) i j ≐
      cell A₂ (r0₂ + (r1₂ + i)) (c0₂ + (c1₂ + j)) :=
    (subMat_at A₂ (r0₂ + r1₂) (c0₂ + c1₂) M₂ N₂ i j Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl A₂) (add_assoc r0₂ r1₂ i) (add_assoc c0₂ c1₂ j))
  simpa only [Δ, A₂, r0₂, c0₂, M0₂, N0₂, r1₂, c1₂, M₂, N₂, i, j, Syn.shift, subst_subMat,
    PTm.subst_add] using rationalEq_of_eq (e1.eqTrans e2.eqSymm)

private theorem power_congr_term {a a' k k' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] power a k ≐ power a' k' :=
  congrAp2 powerF hk ha

private theorem power_congr_rat {a b : PTm n} (k : PTm n) (hab : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] rationalEq (power a k) (power b k) := by
  let P : Fm PTm (n + 1) := rationalEq (power (Syn.shift a) (var 0)) (power (Syn.shift b) (var 0))
  have hqf : P.QF := trivial
  have hAll := (PRA.qfInd (Γ := Γ) P hqf
    (by
      simp only [P, subst_rationalEq, subst_power, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      exact rationalEq_of_eq ((power_zero a).eqTrans (power_zero b).eqSymm))
    (by
      simp only [P, subst_rationalEq, subst_power, PTm.subst_succ, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      let Δ := P :: Γ.map Fm.shift
      have ha : Δ ⊢[PRAAx] _ := power_succ (Γ := Δ) (Syn.shift a) (var 0)
      have hb : Δ ⊢[PRAAx] _ := power_succ (Γ := Δ) (Syn.shift b) (var 0)
      have hab₁ : Δ ⊢[PRAAx] rationalEq (Syn.shift a) (Syn.shift b) := by
        simpa only [Δ, Fm.shift, subst_rationalEq, Syn.shift] using hab.shift.wk
      exact rationalEq_trans (rationalEq_of_eq ha)
        (rationalEq_trans (rationalEq_multiply_congr Prf.hyp0 hab₁) (rationalEq_of_eq hb.eqSymm)))).allE k
  simpa only [P, subst_rationalEq, subst_power, Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll

private theorem ratEq_power_one (m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (power (scalarOne : PTm n) m) scalarOne := by
  let P : Fm PTm (n + 1) := rationalEq (power scalarOne (var 0)) scalarOne
  have hqf : P.QF := trivial
  have hAll := (PRA.qfInd (Γ := Γ) P hqf
    (by
      simp only [P, subst_rationalEq, subst_power, subst_scalarOne, Syn.subst_var, Syn.inst_zero]
      exact rationalEq_of_eq (power_zero scalarOne))
    (by
      simp only [P, subst_rationalEq, subst_power, subst_scalarOne, PTm.subst_succ, Syn.subst_var,
        Syn.repl_zero]
      let Δ := P :: Γ.map Fm.shift
      have hs : Δ ⊢[PRAAx] power scalarOne (succ (var 0)) ≐
          multiply (power scalarOne (var 0)) scalarOne := power_succ scalarOne (var 0)
      exact rationalEq_trans (rationalEq_of_eq hs)
        (rationalEq_trans (rationalEq_multiply_congr Prf.hyp0 (rationalEq_refl scalarOne))
          (rationalEq_trans (rationalEq_of_eq (multiply_one_right scalarOne)) (rationalEq_recode scalarOne))))).allE m
  simpa only [P, subst_rationalEq, subst_power, subst_scalarOne, Syn.subst_var, Syn.inst_zero] using hAll

private theorem scalar_one_positive : Γ ⊢[PRAAx] positive (scalarOne : PTm n) := by
  have hr : Γ ⊢[PRAAx] RationalArithmetic.represents (scalarOne : PTm n) (ZT.ofNat one) one :=
    normalize_preserves_value (ZT.ofNat one) one (le_refl one)
  have he := ZT.toZ_eq hr
  have hNat : Γ ⊢[PRAAx] (numeratorOf (scalarOne : PTm n)).pos ≐
      (numeratorOf (scalarOne : PTm n)).neg + one * denominatorOf (scalarOne : PTm n) := by
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at he
    simp only [ZT.toZ] at he
    apply deriveNat
    simp only [Q.mk_add, Q.mk_mul, Q.mk_one, map_add, map_mul, map_one]
    linear_combination -he
  have hP := denominator_positive (Γ := Γ) (scalarOne : PTm n)
  ipra_le sl hP with natEq hNat

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  positive_nonzero scalar_one_positive

private theorem scalarZero_eq_integerCode_zero :
    Γ ⊢[PRAAx] (scalarZero : PTm n) ≐ RationalIntegerNormalization.integerCode (ZT.natLit 0) :=
  RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.natLit 0) one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_ofNat, ZT.toZ_mul, ZT.toZ_natLit, Q.mk_zero, Q.mk_one, map_zero, map_one]; ring))

private theorem sum_zero_eq_scalarZero (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] sum f zero x ≐ scalarZero :=
  (RationalFiniteSum.sum_zero f x).eqTrans scalarZero_eq_integerCode_zero.eqSymm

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

private theorem positive_add_nonneg {a b : PTm n}
    (ha : Γ ⊢[PRAAx] positive a) (hb : Γ ⊢[PRAAx] rationalLE scalarZero b) :
    Γ ⊢[PRAAx] positive (add a b) :=
  positive_of_le_pos ha
    (rationalLE_of_rationalEq_left
      (rationalEq_trans (rationalEq_of_eq (add_zero_right a)) (rationalEq_recode a))
      (rationalLE_add_nonneg (reflexive a) hb))

private theorem positive_add_nonneg_left {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hb : Γ ⊢[PRAAx] positive b) :
    Γ ⊢[PRAAx] positive (add a b) :=
  positive_of_rationalEq (positive_add_nonneg hb ha) (rationalEq_of_eq (add_commutative b a))

private theorem rationalLE_zero_of_nonneg_num {a : PTm n}
    (h : Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos) :
    Γ ⊢[PRAAx] rationalLE scalarZero a := by
  refine order_of_representations scalarZero a (ZT.ofNat zero) (numeratorOf a) one (denominatorOf a)
    (natCode_represents zero) (represents_self a) (le_refl one) (denominator_positive a) ?_
  have hd : Γ ⊢[PRAAx] (numeratorOf a).pos ≐
      (numeratorOf a).neg + monus (numeratorOf a).pos (numeratorOf a).neg := eq_add_of_le h
  apply zle_of_toZ (monus (numeratorOf a).pos (numeratorOf a).neg)
  have hnd := natEq hd
  simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_zero, Q.mk_one, map_zero, map_one]
  simp only [ZT.toZ]
  simp only [Q.mk_add, map_add] at hnd
  linear_combination -hnd

private theorem nonneg_num_of_rationalLE_zero {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE scalarZero a) :
    Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos :=
  GaussianRationalL1.nonnegative_of_lower scalarZero a
    (GaussianRationalL1.nonnegative_of_representation scalarZero zero one (le_refl one)
      (natCode_represents zero))
    h

private theorem nonneg_part_represents {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE scalarZero a) :
    let m := monus (numeratorOf a).pos (numeratorOf a).neg
    Γ ⊢[PRAAx] represents a (ZT.ofNat m) (denominatorOf a) := by
  intro m
  have hle := nonneg_num_of_rationalLE_zero h
  have hd : Γ ⊢[PRAAx] (numeratorOf a).pos ≐ (numeratorOf a).neg + m := eq_add_of_le hle
  have hnd := natEq hd
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [ZT.toZ]
  simp only [Q.mk_add, map_add] at hnd
  linear_combination -Groth.ι (Q.mk Γ (denominatorOf a)) * hnd

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem rationalEq_mul_one_left (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply scalarOne a) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_left a)) (rationalEq_recode a)

private theorem rationalEq_mul_one_right (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply a scalarOne) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a)

private theorem rationalEq_add_zero_left (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add scalarZero a) a :=
  rationalEq_trans (rationalEq_of_eq (add_zero_left a)) (rationalEq_recode a)

private theorem rationalEq_add_zero_right (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add a scalarZero) a :=
  rationalEq_trans (rationalEq_of_eq (add_zero_right a)) (rationalEq_recode a)

private theorem rationalEq_mul_zero_left {a : PTm n} (b : PTm n)
    (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr ha (rationalEq_refl b))
    (rationalEq_of_eq (multiply_zero_left b))

private theorem rationalEq_mul_zero_right (a : PTm n) {b : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl a) hb)
    (rationalEq_of_eq (multiply_zero_right a))

private theorem matTrace_one (X : PTm n) :
    Γ ⊢[PRAAx] rationalEq (matTrace X one) (cell X zero zero) := by
  have h1 : Γ ⊢[PRAAx] matTrace X one ≐ add (sum diagSumBody zero X) (cell X zero zero) := by
    simpa only [matTrace, RationalFiniteSum.term, inst2_diagSumBody] using
      RationalFiniteSum.sum_succ (Γ := Γ) diagSumBody zero X
  have h2 : Γ ⊢[PRAAx] add (sum diagSumBody zero X) (cell X zero zero) ≐
      add scalarZero (cell X zero zero) :=
    add_congr (sum_zero_eq_scalarZero diagSumBody X) (.eqRefl _)
  exact rationalEq_trans (rationalEq_of_eq (h1.eqTrans h2)) (rationalEq_add_zero_left _)

private theorem rational_power_nonneg {a : PTm n} (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (k : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (power a k) := by
  let P : Fm PTm (n + 1) := rationalLE scalarZero (power (Syn.shift a) (var 0))
  have hqf : P.QF := trivial
  have hAll := (PRA.qfInd (Γ := Γ) P hqf
    (by
      simp only [P, subst_rationalLE, subst_scalarZero, subst_power, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift]
      exact rationalLE_of_rationalEq_right (rationalEq_of_eq (power_zero a).eqSymm)
        (positive_nonneg scalar_one_positive))
    (by
      simp only [P, subst_rationalLE, subst_scalarZero, subst_power, PTm.subst_succ,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      let Δ := P :: Γ.map Fm.shift
      have ha₁ : Δ ⊢[PRAAx] rationalLE scalarZero (Syn.shift a) := by
        simpa only [Δ, Fm.shift, Syn.shift, subst_rationalLE, subst_scalarZero] using ha.shift.wk
      exact rationalLE_of_rationalEq_right (rationalEq_of_eq (power_succ (Syn.shift a) (var 0)).eqSymm)
        (product_nonnegative _ _ Prf.hyp0 ha₁))).allE k
  simpa only [P, subst_rationalLE, subst_scalarZero, subst_power, Syn.subst_var, Syn.inst_zero,
    subst_inst_shift] using hAll

private theorem rational_power_monotone {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hab : Γ ⊢[PRAAx] rationalLE a b) (k : PTm n) :
    Γ ⊢[PRAAx] rationalLE (power a k) (power b k) := by
  let P : Fm PTm (n + 1) := rationalLE (power (Syn.shift a) (var 0)) (power (Syn.shift b) (var 0))
  have hqf : P.QF := trivial
  have hAll := (PRA.qfInd (Γ := Γ) P hqf
    (by
      simp only [P, subst_rationalLE, subst_power, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      exact rationalLE_of_rationalEq (rationalEq_of_eq (power_zero a).eqSymm)
        (rationalEq_of_eq (power_zero b).eqSymm) (reflexive scalarOne))
    (by
      simp only [P, subst_rationalLE, subst_power, PTm.subst_succ, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      let Δ := P :: Γ.map Fm.shift
      have ha₁ : Δ ⊢[PRAAx] rationalLE scalarZero (Syn.shift a) := by
        simpa only [Δ, Fm.shift, Syn.shift, subst_rationalLE, subst_scalarZero] using ha.shift.wk
      have hab₁ : Δ ⊢[PRAAx] rationalLE (Syn.shift a) (Syn.shift b) := by
        simpa only [Δ, Fm.shift, Syn.shift, subst_rationalLE] using hab.shift.wk
      have ihNN : Δ ⊢[PRAAx] rationalLE scalarZero (power (Syn.shift a) (var 0)) :=
        rational_power_nonneg ha₁ (var 0)
      exact rationalLE_of_rationalEq
        (rationalEq_of_eq (power_succ (Syn.shift a) (var 0)).eqSymm)
        (rationalEq_of_eq (power_succ (Syn.shift b) (var 0)).eqSymm)
        (rationalLE_mul_nonneg ihNN ha₁ Prf.hyp0 hab₁))).allE k
  simpa only [P, subst_rationalLE, subst_power, Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll

private theorem sum_rationalLE_of_termwise (f₁ f₂ : PTm 2) (m x₁ x₂ : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (term f₁ (var 0) (Syn.shift x₁)) (term f₂ (var 0) (Syn.shift x₂)))) :
    Γ ⊢[PRAAx] rationalLE (sum f₁ m x₁) (sum f₂ m x₂) := by
  let m₁ := Syn.shift m; let x₁' := Syn.shift x₁; let x₂' := Syn.shift x₂
  let P : Fm PTm (n + 1) := le (var 0) m₁ ⟶ rationalLE (sum f₁ (var 0) x₁') (sum f₂ (var 0) x₂')
  have hqf : P.QF := ⟨trivial, trivial⟩
  have hAll := (PRA.qfInd (Γ := Γ) P hqf
    (by
      simp only [P, m₁, x₁', x₂', Fm.subst_imp, subst_le, subst_rationalLE, subst_sum,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      exact rationalLE_of_rationalEq (rationalEq_of_eq (sum_zero_eq_scalarZero f₁ x₁).eqSymm)
        (rationalEq_of_eq (sum_zero_eq_scalarZero f₂ x₂).eqSymm) (reflexive scalarZero))
    (by
      simp only [P, m₁, x₁', x₂', Fm.subst_imp, subst_le, subst_rationalLE, subst_sum,
        PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let Δ := le (succ k) m₁ :: P :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
      have hkle : Δ ⊢[PRAAx] le k m₁ := le_of_lt hk
      have ih : Δ ⊢[PRAAx] rationalLE (sum f₁ k x₁') (sum f₂ k x₂') := Prf.hyp1.impE hkle
      have h_step : Δ ⊢[PRAAx] rationalLE (term f₁ k x₁') (term f₂ k x₂') := by
        have ha := h.allOpen
        simp only [RationalFiniteSum.term, Fm.subst_imp, subst_lt, subst_rationalLE, subst_inst2,
          Syn.subst_var, Syn.up_zero, Foundations.BoundedFormulas.subst_up_shift'] at ha
        exact ha.wk.wk.impE hk
      have e1 : Δ ⊢[PRAAx] sum f₁ (succ k) x₁' ≐ add (sum f₁ k x₁') (term f₁ k x₁') :=
        RationalFiniteSum.sum_succ f₁ k x₁'
      have e2 : Δ ⊢[PRAAx] sum f₂ (succ k) x₂' ≐ add (sum f₂ k x₂') (term f₂ k x₂') :=
        RationalFiniteSum.sum_succ f₂ k x₂'
      exact rationalLE_of_rationalEq (rationalEq_of_eq e1.eqSymm) (rationalEq_of_eq e2.eqSymm)
        (rationalLE_add_nonneg ih h_step))).allE m
  have hAll' : Γ ⊢[PRAAx] le m m ⟶ rationalLE (sum f₁ m x₁) (sum f₂ m x₂) := by
    simpa only [P, m₁, x₁', x₂', Fm.subst_imp, subst_le, subst_rationalLE, subst_sum,
      Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll
  exact hAll'.impE (le_refl (Γ := Γ) m)

private theorem matEq_scale_zero_right (c M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat c (zeroMat M N) M N) (zeroMat M N) M N := by
  refine matEq_intro _ _ M N ?_
  let c₂ := Syn.shift (Syn.shift c); let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j N₂ :: lt i M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 : Δ ⊢[PRAAx] cell (scaleMat c₂ (zeroMat M₂ N₂) M₂ N₂) i j ≐ multiply c₂ scalarZero :=
    (scaleMat_at c₂ (zeroMat M₂ N₂) M₂ N₂ i j Prf.hyp1 Prf.hyp0).eqTrans
      (multiply_congr (.eqRefl c₂) (zeroMat_at M₂ N₂ i j Prf.hyp1 Prf.hyp0))
  have h2 : Δ ⊢[PRAAx] multiply c₂ scalarZero ≐ cell (zeroMat M₂ N₂) i j :=
    (multiply_zero_right c₂).eqTrans (zeroMat_at M₂ N₂ i j Prf.hyp1 Prf.hyp0).eqSymm
  simpa only [Δ, c₂, M₂, N₂, i, j, Syn.shift, subst_scaleMat, subst_zeroMat] using
    rationalEq_of_eq (h1.eqTrans h2)

/-! ## Section 1: Rational Positivity Dichotomy, Epsilon Elimination & PSD/SPD Trace Calculus -/

private theorem positive_negative_of_lt {a : PTm n}
    (h : Γ ⊢[PRAAx] lt (numeratorOf a).pos (numeratorOf a).neg) :
    Γ ⊢[PRAAx] positive (negative a) := by
  have hrep := negative_value (Γ := Γ) a
  have hD := denominator_positive (Γ := Γ) (negative a)
  let u := numeratorOf a
  let un := numeratorOf (negative a)
  let gap := one + monus u.neg (succ u.pos)
  have hNat : Γ ⊢[PRAAx] un.pos * denominatorOf a ≐
      un.neg * denominatorOf a + gap * denominatorOf (negative a) := by
    have he := ZT.toZ_eq hrep
    have hgap := natEq (eq_add_of_le h)
    simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul] at he
    simp only [ZT.toZ, Q.mk_add, Q.mk_succ, map_add, map_one] at he hgap
    apply deriveNat
    simp only [gap, un, u, one, ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_succ, Q.mk_zero,
      map_add, map_mul, map_zero, map_one] at he hgap ⊢
    linear_combination -he + Groth.ι (Q.mk Γ (denominatorOf (negative a))) * hgap
  have hPos : Γ ⊢[PRAAx] le one (gap * denominatorOf (negative a)) :=
    positive_product (le_add_right one (monus u.neg (succ u.pos))) hD
  have hStrict : Γ ⊢[PRAAx] lt (un.neg * denominatorOf a) (un.pos * denominatorOf a) := by
    ipra_le sl hPos with natEq hNat
  refine .orE (lt_or_le un.neg un.pos) Prf.hyp0 ?_
  have hLe : (le un.pos un.neg :: Γ) ⊢[PRAAx] le (un.pos * denominatorOf a) (un.neg * denominatorOf a) := by
    ipra_le sl Prf.hyp0 * 𝔞 (denominatorOf a)
  exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hLe hStrict.wk))

/-- Exact rational trichotomy: every rational satisfies `0 ≤ a` or `0 < -a`. -/
theorem nonneg_or_neg_pos (a : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero a ⋎ positive (negative a) :=
  .orE (lt_or_le (numeratorOf a).pos (numeratorOf a).neg)
    (.orI₂ (positive_negative_of_lt Prf.hyp0))
    (.orI₁ (rationalLE_zero_of_nonneg_num Prf.hyp0))

/-- Contradiction between `0 < -x` and `0 ≤ x`. -/
theorem not_nonneg_of_neg_pos {φ : Fm PTm n} {x : PTm n}
    (hx : Γ ⊢[PRAAx] positive (negative x)) (hle : Γ ⊢[PRAAx] rationalLE scalarZero x) :
    Γ ⊢[PRAAx] φ := by
  have hPosSum : Γ ⊢[PRAAx] positive (add (negative x) x) := positive_add_nonneg hx hle
  have hZero : Γ ⊢[PRAAx] rationalEq (add (negative x) x) scalarZero :=
    rationalEq_of_eq ((add_commutative (negative x) x).eqTrans (subtract_self x))
  have hNZ := positive_nonzero (positive_of_rationalEq hPosSum hZero)
  exact not_nonzero_of_rationalEq_zero (rationalEq_refl scalarZero) hNZ

/-- **Exact rational epsilon-limit elimination**: if `0 ≤ c` and `0 ≤ a + ε c` for every
strictly positive rational `ε > 0` (even assuming `0 < -a`), then `0 ≤ a`. -/
theorem nonneg_of_add_pos_mul_nonneg {a c : PTm n}
    (hc : Γ ⊢[PRAAx] rationalLE scalarZero c)
    (h : ∀ ε : PTm n, ((positive (negative a) :: Γ) ⊢[PRAAx] positive ε) →
      ((positive (negative a) :: Γ) ⊢[PRAAx] rationalLE scalarZero (add a (multiply ε c)))) :
    Γ ⊢[PRAAx] rationalLE scalarZero a := by
  refine .orE (nonneg_or_neg_pos a) Prf.hyp0 ?_
  let Δ := positive (negative a) :: Γ
  let m := add c scalarOne
  let ε := divide (negative a) m
  have hmPos : Δ ⊢[PRAAx] positive m := positive_add_nonneg_left hc.wk scalar_one_positive
  have hmNZ : Δ ⊢[PRAAx] nonzero m := positive_nonzero hmPos
  have hEpsPos : Δ ⊢[PRAAx] positive ε := positive_mul Prf.hyp0 (positive_reciprocal hmPos)
  have hPert := h ε hEpsPos
  have hScaled : Δ ⊢[PRAAx] rationalLE scalarZero (multiply m (add a (multiply ε c))) :=
    rationalLE_of_rationalEq_left (rationalEq_of_eq (multiply_zero_right m))
      (rationalLE_mul_pos_left hmPos hPert)
  have hDist : Δ ⊢[PRAAx] rationalEq (multiply m (add a (multiply ε c)))
      (add (multiply m a) (multiply (multiply m ε) c)) :=
    rationalEq_of_eq ((multiply_add m a (multiply ε c)).eqTrans
      (add_congr (.eqRefl _) (multiply_associative m ε c).eqSymm))
  have hmEps : Δ ⊢[PRAAx] rationalEq (multiply m ε) (negative a) :=
    rationalEq_trans (rationalEq_of_eq ((multiply_commutative _ _).eqTrans
      (multiply_divide_cancel (negative a) m hmNZ))) (rationalEq_recode (negative a))
  have hMa : Δ ⊢[PRAAx] rationalEq (multiply m a) (add (multiply c a) a) :=
    rationalEq_trans (rationalEq_of_eq ((multiply_commutative m a).eqTrans
      ((multiply_add a c scalarOne).eqTrans (add_congr (multiply_commutative a c) (multiply_one_right a)))))
      (rationalEq_add_congr (rationalEq_refl _) (rationalEq_recode a))
  have hNegCa : Δ ⊢[PRAAx] rationalEq (multiply (multiply m ε) c) (negative (multiply c a)) :=
    rationalEq_trans (rationalEq_multiply_congr hmEps (rationalEq_refl c))
      (rationalEq_of_eq ((multiply_commutative (negative a) c).eqTrans (multiply_negative c a)))
  have hSimpl : Δ ⊢[PRAAx] rationalEq (multiply m (add a (multiply ε c))) a := by
    refine rationalEq_trans hDist (rationalEq_trans (rationalEq_add_congr hMa hNegCa) ?_)
    have hAssoc : Δ ⊢[PRAAx] add (add (multiply c a) a) (negative (multiply c a)) ≐
        add a (add (multiply c a) (negative (multiply c a))) :=
      (add_associative (multiply c a) a (negative (multiply c a))).eqTrans
        ((add_congr (.eqRefl _) (add_commutative a _)).eqTrans
          ((add_associative _ _ _).eqSymm.eqTrans (add_commutative _ a)))
    exact rationalEq_trans (rationalEq_of_eq hAssoc)
      (rationalEq_trans (rationalEq_add_congr (rationalEq_refl a) (rationalEq_of_eq (subtract_self _)))
        (rationalEq_add_zero_right a))
  exact not_nonneg_of_neg_pos (x := a) Prf.hyp0 (rationalLE_of_rationalEq_right hSimpl hScaled)

/-- PSD predicate respects matrix congruence `matEq A B m m`. -/
theorem posSemiDef_congr_matEq {A B m : PTm n}
    (hAB : Γ ⊢[PRAAx] matEq A B m m) (hA : Γ ⊢[PRAAx] posSemiDef A m) :
    Γ ⊢[PRAAx] posSemiDef B m := by
  unfold posSemiDef
  refine .allI ?_
  have hAB₁ : (Γ.map Fm.shift) ⊢[PRAAx] matEq (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_matEq] using hAB.shift
  have hA₁ : (Γ.map Fm.shift) ⊢[PRAAx] posSemiDef (Syn.shift A) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_posSemiDef] using hA.shift
  exact rationalLE_of_rationalEq_right (quadForm_congr_matEq (u := var 0) hAB₁)
    (posSemiDef_at (v := var 0) hA₁)

/-- Congruent Gram pullback of a PSD matrix `H` along any `m × u` matrix `V` is PSD. -/
theorem posSemiDef_metricGram (H V m u : PTm n)
    (hH : Γ ⊢[PRAAx] posSemiDef H m) :
    Γ ⊢[PRAAx] posSemiDef (metricGram H V m u) u := by
  unfold posSemiDef
  refine .allI ?_
  let H₁ := Syn.shift H; let V₁ := Syn.shift V; let m₁ := Syn.shift m; let u₁ := Syn.shift u
  have hH₁ : (Γ.map Fm.shift) ⊢[PRAAx] posSemiDef H₁ m₁ := by
    simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hH.shift
  have hEq : (Γ.map Fm.shift) ⊢[PRAAx]
      rationalEq (quadForm H₁ (matMul V₁ (var 0) m₁ u₁ one) m₁) (quadForm (metricGram H₁ V₁ m₁ u₁) (var 0) u₁) :=
    rationalEq_symm (quadForm_metricGram H₁ V₁ (var 0) m₁ u₁)
  simpa only [H₁, V₁, m₁, u₁, Syn.shift, subst_metricGram] using
    rationalLE_of_rationalEq_right hEq (posSemiDef_at (v := matMul V₁ (var 0) m₁ u₁ one) hH₁)

/-- Diagonal entries of a PSD matrix are nonnegative. -/
theorem posSemiDef_diag_nonneg {A m i : PTm n}
    (hPSD : Γ ⊢[PRAAx] posSemiDef A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (cell A i i) :=
  rationalLE_of_rationalEq_right (quadForm_stdBasisVec A m i hi)
    (posSemiDef_at (v := stdBasisVec m i) hPSD)

/-- The trace of a PSD matrix is nonnegative. -/
theorem posSemiDef_trace_nonneg {A m : PTm n} (hPSD : Γ ⊢[PRAAx] posSemiDef A m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace A m) := by
  apply sum_nonnegative
  unfold nonnegativeRows
  refine .allI (.impI ?_)
  let A₁ := Syn.shift A; let m₁ := Syn.shift m
  let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
  have hPSD₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSD.shift.wk
  simpa only [RationalFiniteSum.term, inst2_diagSumBody, Δ, A₁, RationalConvexSecants.nonnegative,
    natCode, scalarZero] using
    posSemiDef_diag_nonneg hPSD₁ (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) m₁)

/-- For `1 ≤ m`, the trace of a symmetric matrix with positive Schur pivots is strictly positive. -/
theorem posDef_trace_pos {A m : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] positive (matTrace A m) := by
  have hDiag0 : Γ ⊢[PRAAx] positive (cell A zero zero) := (pd_diag_positive A m zero hSym hPos hm).andE₁
  have hPSD := posSemiDef_of_positivePivots A m hSym hPos
  have hRows : Γ ⊢[PRAAx] nonnegativeRows diagSumBody m A := by
    unfold nonnegativeRows
    refine .allI (.impI ?_)
    let A₁ := Syn.shift A; let m₁ := Syn.shift m
    let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hPSD₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁ := by
      simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSD.shift.wk
    simpa only [RationalFiniteSum.term, inst2_diagSumBody, Δ, A₁, RationalConvexSecants.nonnegative,
      natCode, scalarZero] using
      posSemiDef_diag_nonneg hPSD₁ (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) m₁)
  have hLe : Γ ⊢[PRAAx] rationalLE (cell A zero zero) (matTrace A m) := by
    simpa only [matTrace, inst2_diagSumBody] using entry_le_sum diagSumBody zero m A hm hRows
  exact positive_of_le_pos hDiag0 hLe

/-- Each diagonal entry of a PSD matrix is at most its trace. -/
theorem diag_le_trace_of_posSemiDef {A m i : PTm n}
    (hPSD : Γ ⊢[PRAAx] posSemiDef A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (cell A i i) (matTrace A m) := by
  have hRows : Γ ⊢[PRAAx] nonnegativeRows diagSumBody m A := by
    unfold nonnegativeRows
    refine .allI (.impI ?_)
    let A₁ := Syn.shift A; let m₁ := Syn.shift m
    let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hPSD₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁ := by
      simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSD.shift.wk
    simpa only [RationalFiniteSum.term, inst2_diagSumBody, Δ, A₁, RationalConvexSecants.nonnegative,
      natCode, scalarZero] using
      posSemiDef_diag_nonneg hPSD₁ (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) m₁)
  simpa only [matTrace, inst2_diagSumBody] using entry_le_sum diagSumBody i m A hi hRows

private theorem weight_at_positive (H m k : PTm n) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] positive (entry (weightList pivotWeight m (pairT H m)) k) := by
  have hPW := positive_pivots_weights H m hPos
  have hkPW : Γ ⊢[PRAAx] le one (inst2 pivotWeight k (pairT H m)) := by
    have hallE : Γ ⊢[PRAAx] lt k m ⟶ le one (inst2 pivotWeight k (pairT H m)) := by
      simpa only [positiveWeights, Fm.subst_imp, subst_lt, subst_le, subst_inst2, subst_one',
        subst_pairT, Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hPW.allE k
    exact hallE.impE hk
  exact positive_congr (weight_read pivotWeight m (pairT H m) k hk).eqSymm
    (positive_natCode_of_pos hkPW)

/-- If `A` is symmetric with positive Schur pivots and `B` is PSD, then `0 ≤ tr(A B)`. -/
theorem trace_mul_posDef_posSemiDef_nonneg {A B m : PTm n}
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPosA : Γ ⊢[PRAAx] positivePivots A m)
    (hPSDB : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul A B m m m) m) := by
  let L := scaledFactor A m
  let D := metric pivotWeight m (pairT A m)
  let W := weightList pivotWeight m (pairT A m)
  let V := transpose L m m
  let M := metricGram B V m m
  have hFac := pd_factor_matEq A m hSymA hPosA
  have hFac2 : Γ ⊢[PRAAx] matEq A (matMul V (matMul D L m m m) m m m) m m :=
    matEq_trans hFac (matMul_assoc V D L m m m m)
  have hAB : Γ ⊢[PRAAx] matEq (matMul A B m m m)
      (matMul V (matMul (matMul D L m m m) B m m m) m m m) m m :=
    matEq_trans (matMul_congr_left B m m m hFac2) (matMul_assoc V (matMul D L m m m) B m m m m)
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul V (matMul (matMul D L m m m) B m m m) m m m) m ≐
      matTrace (matMul (matMul (matMul D L m m m) B m m m) V m m m) m :=
    matTrace_mul_cyclic V (matMul (matMul D L m m m) B m m m) m m
  have hM_eq : Γ ⊢[PRAAx] matEq (matMul (matMul (matMul D L m m m) B m m m) V m m m)
      (matMul D M m m m) m m := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul D L m m m) B V m m m m
    have a2 : Γ ⊢[PRAAx] _ := matMul_assoc D L (matMul B V m m m) m m m m
    have a3 : Γ ⊢[PRAAx] matEq (matMul L (matMul B V m m m) m m m) M m m :=
      matEq_trans (matMul_congr_left (matMul B V m m m) m m m (matEq_symm (transpose_transpose L m m)))
        (matEq_symm (matMul_assoc (transpose V m m) B V m m m m))
    exact matEq_trans a1 (matEq_trans a2 (matMul_congr_right D m m m a3))
  have hTrEq : Γ ⊢[PRAAx] matTrace (matMul A B m m m) m ≐ matTrace (matMul (diagMat m W) M m m m) m :=
    (matTrace_congr_matEq hAB).eqTrans
      (hCyc.eqTrans (matTrace_congr_matEq (matEq_trans hM_eq
        (matMul_congr_left M m m m (metric_eq_diagMat pivotWeight m (pairT A m))))))
  refine rationalLE_of_rationalEq_right (rationalEq_of_eq hTrEq.eqSymm) ?_
  apply sum_nonnegative
  unfold nonnegativeRows
  refine .allI (.impI ?_)
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m
  let W₁ := weightList pivotWeight m₁ (pairT A₁ m₁)
  let V₁ := transpose (scaledFactor A₁ m₁) m₁ m₁
  let M₁ := metricGram B₁ V₁ m₁ m₁
  let k : PTm (n + 1) := var 0
  let Δ := lt k m₁ :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
  have hPosA₁ : Δ ⊢[PRAAx] positivePivots A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPosA.shift.wk
  have hPSDB₁ : Δ ⊢[PRAAx] posSemiDef B₁ m₁ := by
    simpa only [Δ, B₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSDB.shift.wk
  have hDiag : Δ ⊢[PRAAx] rationalEq (cell (matMul (diagMat m₁ W₁) M₁ m₁ m₁ m₁) k k)
      (multiply (entry W₁ k) (cell M₁ k k)) :=
    matMul_diag_left W₁ M₁ m₁ m₁ k k hk hk
  have hWpos : Δ ⊢[PRAAx] rationalLE scalarZero (entry W₁ k) :=
    positive_nonneg (weight_at_positive A₁ m₁ k hPosA₁ hk)
  have hMnn : Δ ⊢[PRAAx] rationalLE scalarZero (cell M₁ k k) := by
    have q1 := quadForm_stdBasisVec M₁ m₁ k hk
    have q2 : Δ ⊢[PRAAx] _ := quadForm_metricGram B₁ V₁ (stdBasisVec m₁ k) m₁ m₁
    exact rationalLE_of_rationalEq_right (rationalEq_trans (rationalEq_symm q2) q1)
      (posSemiDef_at (v := matMul V₁ (stdBasisVec m₁ k) m₁ m₁ one) hPSDB₁)
  have hs : Δ ⊢[PRAAx] term diagSumBody k (Syn.shift (matMul (diagMat m W) M m m m)) ≐
      cell (matMul (diagMat m₁ W₁) M₁ m₁ m₁ m₁) k k := by
    rw [RationalFiniteSum.term, inst2_diagSumBody]
    simp only [M₁, V₁, W₁, M, V, W, L, A₁, B₁, m₁, Syn.shift, subst_matMul, subst_diagMat,
      subst_weightList, subst_metricGram, subst_transpose, subst_scaledFactor, subst_pairT]
    exact .eqRefl _
  exact rationalLE_of_rationalEq_right (rationalEq_trans (rationalEq_symm hDiag) (rationalEq_of_eq hs.eqSymm))
    (product_nonnegative _ _ hWpos hMnn)

/-- If `A` and `B` are symmetric and PSD, then `0 ≤ tr(A B)`. -/
theorem trace_mul_posSemiDef_nonneg {A B m : PTm n}
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPSDA : Γ ⊢[PRAAx] posSemiDef A m)
    (hPSDB : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul A B m m m) m) := by
  refine nonneg_of_add_pos_mul_nonneg (posSemiDef_trace_nonneg hPSDB) ?_
  intro ε hEps
  let Δ := positive (negative (matTrace (matMul A B m m m) m)) :: Γ
  let Aε := matAdd A (scaleMat ε (identityMat m) m m) m m
  have hEpsI_sym : Δ ⊢[PRAAx] symmetric (scaleMat ε (identityMat m) m m) m :=
    symmetric_scaleMat ε (identityMat m) m (symmetric_identityMat m)
  have hEpsI_pos : Δ ⊢[PRAAx] positivePivots (scaleMat ε (identityMat m) m m) m :=
    positivePivots_scaleMat ε (identityMat m) m hEps (symmetric_identityMat m) (positivePivots_identityMat m)
  have hAε_sym : Δ ⊢[PRAAx] symmetric Aε m := symmetric_matAdd A _ m hSymA.wk hEpsI_sym
  have hAε_pos : Δ ⊢[PRAAx] positivePivots Aε m :=
    positivePivots_matAdd_psd (scaleMat ε (identityMat m) m m) A m hEpsI_sym hEpsI_pos hSymA.wk hPSDA.wk
      |> positivePivots_congr_matEq (matAdd_comm (scaleMat ε (identityMat m) m m) A m m)
  have hPosTr : Δ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul Aε B m m m) m) :=
    trace_mul_posDef_posSemiDef_nonneg hAε_sym hAε_pos hPSDB.wk
  have hMulEq : Δ ⊢[PRAAx] matEq (matMul Aε B m m m)
      (matAdd (matMul A B m m m) (scaleMat ε B m m) m m) m m := by
    have p1 : Δ ⊢[PRAAx] matEq (matMul Aε B m m m)
        (matAdd (matMul A B m m m) (matMul (scaleMat ε (identityMat m) m m) B m m m) m m) m m :=
      matMul_add_left A (scaleMat ε (identityMat m) m m) B m m m
    have p2 : Δ ⊢[PRAAx] matEq (matMul (scaleMat ε (identityMat m) m m) B m m m)
        (scaleMat ε B m m) m m :=
      matEq_trans (scaleMat_mul_right ε (identityMat m) B m m m)
        (scaleMat_congr_matEq (rationalEq_refl ε) (matMul_id_left B m m))
    exact matEq_trans p1 (matAdd_congr_matEq (matEq_refl _ m m) p2)
  have hTrEq : Δ ⊢[PRAAx] matTrace (matMul Aε B m m m) m ≐
      add (matTrace (matMul A B m m m) m) (multiply ε (matTrace B m)) :=
    (matTrace_congr_matEq hMulEq).eqTrans
      ((matTrace_add _ _ m).eqTrans (add_congr (.eqRefl _) (matTrace_scale ε B m)))
  exact rationalLE_of_rationalEq_right (rationalEq_of_eq hTrEq) hPosTr

/-- Trace monotonicity against multiplication by a symmetric PSD matrix: if `0 ⪯ A` and `B ⪯ C`,
then `tr(A B) ≤ tr(A C)`. -/
theorem loewnerLe_trace_mul_le {A B C m : PTm n}
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPSDA : Γ ⊢[PRAAx] posSemiDef A m)
    (_hSymB : Γ ⊢[PRAAx] symmetric B m) (_hSymC : Γ ⊢[PRAAx] symmetric C m)
    (hBC : Γ ⊢[PRAAx] loewnerLe B C m) :
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul A B m m m) m) (matTrace (matMul A C m m m) m) := by
  have hDiffPSD := (loewnerLe_iff_posSemiDef_matSub B C m).iffMp hBC
  have hPosTr := trace_mul_posSemiDef_nonneg hSymA hPSDA hDiffPSD
  have hMulEq : Γ ⊢[PRAAx] matEq (matMul A (matSub C B m m) m m m)
      (matSub (matMul A C m m m) (matMul A B m m m) m m) m m := matMul_sub_right A C B m m m
  have hSubNN : Γ ⊢[PRAAx] rationalLE scalarZero
      (subtract (matTrace (matMul A C m m m) m) (matTrace (matMul A B m m m) m)) :=
    rationalLE_of_rationalEq_right
      (rationalEq_of_eq ((matTrace_congr_matEq hMulEq).eqTrans (matTrace_sub _ _ m)))
      hPosTr
  have hAdd := add_monotone _ _ _ _ hSubNN (reflexive (matTrace (matMul A B m m m) m))
  exact rationalLE_of_rationalEq (rationalEq_add_zero_left _)
    (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel _ _)) (rationalEq_recode _)) hAdd

/-- **Loewner square-trace monotonicity (`0 ⪯ C ⪯ D → tr(C²) ≤ tr(D²)`)**:
explicitly cited in `sections/rh_global.tex` §2.2 line 141. -/
theorem loewnerLe_trace_sq_le {C D m : PTm n}
    (hSymC : Γ ⊢[PRAAx] symmetric C m) (hSymD : Γ ⊢[PRAAx] symmetric D m)
    (hPSDC : Γ ⊢[PRAAx] posSemiDef C m) (hCD : Γ ⊢[PRAAx] loewnerLe C D m) :
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul C C m m m) m) (matTrace (matMul D D m m m) m) := by
  have hPSDD : Γ ⊢[PRAAx] posSemiDef D m := by
    unfold posSemiDef
    refine .allI ?_
    let C₁ := Syn.shift C; let D₁ := Syn.shift D; let m₁ := Syn.shift m
    have hPSDC₁ : (Γ.map Fm.shift) ⊢[PRAAx] posSemiDef C₁ m₁ := by
      simpa only [C₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSDC.shift
    have hCD₁ : (Γ.map Fm.shift) ⊢[PRAAx] loewnerLe C₁ D₁ m₁ := by
      simpa only [C₁, D₁, m₁, Fm.shift, Syn.shift, subst_loewnerLe] using hCD.shift
    exact transitive (posSemiDef_at (v := var 0) hPSDC₁) (loewnerLe_at (v := var 0) hCD₁)
  have h1 := loewnerLe_trace_mul_le hSymC hPSDC hSymC hSymD hCD
  have h2 := loewnerLe_trace_mul_le hSymD hPSDD hSymC hSymD hCD
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul C D m m m) m ≐ matTrace (matMul D C m m m) m :=
    matTrace_mul_cyclic C D m m
  exact transitive h1 (rationalLE_congr hCyc.eqSymm (.eqRefl _) h2)

private theorem transpose_row_slice (L k m : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] matEq (transpose (subMat L k zero one m) one m)
      (subMat (transpose L m m) zero k m one) m one := by
  refine matEq_intro _ _ m one ?_
  let L₂ := Syn.shift (Syn.shift L); let k₂ := Syn.shift (Syn.shift k); let m₂ := Syn.shift (Syn.shift m)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c one :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hk₂ : Δ ⊢[PRAAx] lt k₂ m₂ := by
    simpa only [Δ, k₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hk.shift.shift.wk.wk
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := ipra_lt_one_eq_zero Prf.hyp0
  have e1 : Δ ⊢[PRAAx] cell (transpose (subMat L₂ k₂ zero one m₂) one m₂) r c ≐ cell L₂ (k₂ + c) (zero + r) :=
    (transpose_lookup (subMat L₂ k₂ zero one m₂) one m₂ r c Prf.hyp1 Prf.hyp0).eqTrans
      (subMat_at L₂ k₂ zero one m₂ c r Prf.hyp0 Prf.hyp1)
  have e2 : Δ ⊢[PRAAx] cell (subMat (transpose L₂ m₂ m₂) zero k₂ m₂ one) r c ≐ cell L₂ (k₂ + c) (zero + r) :=
    (subMat_at (transpose L₂ m₂ m₂) zero k₂ m₂ one r c Prf.hyp1 Prf.hyp0).eqTrans
      (transpose_lookup L₂ m₂ m₂ (zero + r) (k₂ + c)
        (lt_congr (ipra_zero_add r).eqSymm (.eqRefl m₂) Prf.hyp1)
        (lt_congr (congrAdd (.eqRefl k₂) hc0).eqSymm (.eqRefl m₂)
          (lt_congr (ipra_add_zero k₂).eqSymm (.eqRefl m₂) hk₂)))
  simpa only [Δ, L₂, k₂, m₂, r, c, Syn.shift, subst_transpose, subst_subMat, subst_zero',
    subst_one'] using rationalEq_of_eq (e1.eqTrans e2.eqSymm)

/-- **Positive-definite trace domination (`A ⪯ tr(A) I`)**. -/
theorem posDef_le_trace_id {A m : PTm n}
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] loewnerLe A (scaleMat (matTrace A m) (identityMat m) m m) m := by
  unfold loewnerLe
  refine .allI ?_
  let A₁ := Syn.shift A; let m₁ := Syn.shift m
  let v : PTm (n + 1) := var 0
  let Δ := Γ.map Fm.shift
  have hSym₁ : Δ ⊢[PRAAx] symmetric A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPos₁ : Δ ⊢[PRAAx] positivePivots A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
  let L := scaledFactor A₁ m₁
  let D := metric pivotWeight m₁ (pairT A₁ m₁)
  let W := weightList pivotWeight m₁ (pairT A₁ m₁)
  let u := matMul L v m₁ m₁ one
  let uSq := matMul u (transpose u m₁ one) m₁ one m₁
  let LLT := matMul L (transpose L m₁ m₁) m₁ m₁ m₁
  let nv := quadForm (identityMat m₁) v m₁
  have hFac := pd_factor_matEq A₁ m₁ hSym₁ hPos₁
  have hQ_eq : Δ ⊢[PRAAx] rationalEq (quadForm A₁ v m₁) (quadForm D u m₁) :=
    rationalEq_trans (quadForm_congr_matEq (u := v) hFac) (quadForm_metricGram D L v m₁ m₁)
  -- Express `quadForm D u m₁` as `matTrace (matMul D uSq m₁ m₁ m₁) m₁`
  have hQF_trace : Δ ⊢[PRAAx] rationalEq (quadForm D u m₁) (matTrace (matMul D uSq m₁ m₁ m₁) m₁) := by
    let B₁ := matMul (transpose u m₁ one) (matMul D u m₁ m₁ one) one m₁ one
    let B₂ := matMul (matMul D u m₁ m₁ one) (transpose u m₁ one) m₁ one m₁
    have q1 : Δ ⊢[PRAAx] rationalEq (quadForm D u m₁) (cell B₁ zero zero) :=
      matEq_at (matMul_assoc (transpose u m₁ one) D u one m₁ m₁ one) ipra_zero_lt_one ipra_zero_lt_one
    have t1 : Δ ⊢[PRAAx] rationalEq (cell B₁ zero zero) (matTrace B₁ one) := rationalEq_symm (matTrace_one B₁)
    have t2 : Δ ⊢[PRAAx] rationalEq (matTrace B₁ one) (matTrace B₂ m₁) :=
      rationalEq_of_eq (matTrace_mul_cyclic (transpose u m₁ one) (matMul D u m₁ m₁ one) one m₁)
    have bEq : Δ ⊢[PRAAx] matEq B₂ (matMul D uSq m₁ m₁ m₁) m₁ m₁ :=
      matMul_assoc D u (transpose u m₁ one) m₁ m₁ one m₁
    exact rationalEq_trans q1 (rationalEq_trans t1 (rationalEq_trans t2 (rationalEq_of_eq (matTrace_congr_matEq bEq))))
  -- Express `nv * tr(A₁)` as `matTrace (matMul D (scaleMat nv LLT m₁ m₁) m₁ m₁ m₁) m₁`
  have hTr_A : Δ ⊢[PRAAx] matTrace A₁ m₁ ≐ matTrace (matMul D LLT m₁ m₁ m₁) m₁ := by
    have hFacR : Δ ⊢[PRAAx] matEq A₁ (matMul (transpose L m₁ m₁) (matMul D L m₁ m₁ m₁) m₁ m₁ m₁) m₁ m₁ :=
      matEq_trans hFac (matMul_assoc (transpose L m₁ m₁) D L m₁ m₁ m₁ m₁)
    have e1 : Δ ⊢[PRAAx] matTrace A₁ m₁ ≐ matTrace (matMul (transpose L m₁ m₁) (matMul D L m₁ m₁ m₁) m₁ m₁ m₁) m₁ :=
      matTrace_congr_matEq hFacR
    have e2 : Δ ⊢[PRAAx] matTrace (matMul (transpose L m₁ m₁) (matMul D L m₁ m₁ m₁) m₁ m₁ m₁) m₁ ≐
        matTrace (matMul (matMul D L m₁ m₁ m₁) (transpose L m₁ m₁) m₁ m₁ m₁) m₁ :=
      matTrace_mul_cyclic (transpose L m₁ m₁) (matMul D L m₁ m₁ m₁) m₁ m₁
    have e3 : Δ ⊢[PRAAx] _ := matTrace_congr_matEq (matMul_assoc D L (transpose L m₁ m₁) m₁ m₁ m₁ m₁)
    exact e1.eqTrans (e2.eqTrans e3)
  have hRHS_trace : Δ ⊢[PRAAx] rationalEq (multiply nv (matTrace A₁ m₁))
      (matTrace (matMul D (scaleMat nv LLT m₁ m₁) m₁ m₁ m₁) m₁) := by
    have s1 := multiply_congr (.eqRefl nv) hTr_A
    have s2 : Δ ⊢[PRAAx] _ := matTrace_scale nv (matMul D LLT m₁ m₁ m₁) m₁
    have s3 : Δ ⊢[PRAAx] _ := matTrace_congr_matEq (matEq_symm (scaleMat_mul_left nv D LLT m₁ m₁ m₁))
    exact rationalEq_of_eq (s1.eqTrans (s2.eqSymm.eqTrans s3))
  have hDiag_eq : Δ ⊢[PRAAx] matEq D (diagMat m₁ W) m₁ m₁ := metric_eq_diagMat pivotWeight m₁ (pairT A₁ m₁)
  have hTrL := matTrace_congr_matEq (matMul_congr_left uSq m₁ m₁ m₁ hDiag_eq)
  have hTrR := matTrace_congr_matEq (matMul_congr_left (scaleMat nv LLT m₁ m₁) m₁ m₁ m₁ hDiag_eq)
  -- Pointwise at `k < m₁`: `W_k * u_k² ≤ W_k * (nv * LLT_{k,k})`
  have hPointwise : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
      rationalLE (term diagSumBody (var 0) (Syn.shift (matMul (diagMat m₁ W) uSq m₁ m₁ m₁)))
        (term diagSumBody (var 0) (Syn.shift (matMul (diagMat m₁ W) (scaleMat nv LLT m₁ m₁) m₁ m₁ m₁)))) := by
    refine .allI (.impI ?_)
    let k : PTm (n + 2) := var 0
    let Δ₂ := lt k (Syn.shift m₁) :: Δ.map Fm.shift
    let m₂ := Syn.shift m₁; let A₂ := Syn.shift A₁; let v₂ := Syn.shift v
    let L₂ := scaledFactor A₂ m₂; let W₂ := weightList pivotWeight m₂ (pairT A₂ m₂)
    let u₂ := matMul L₂ v₂ m₂ m₂ one; let uSq₂ := matMul u₂ (transpose u₂ m₂ one) m₂ one m₂
    let LLT₂ := matMul L₂ (transpose L₂ m₂ m₂) m₂ m₂ m₂; let nv₂ := quadForm (identityMat m₂) v₂ m₂
    have hk : Δ₂ ⊢[PRAAx] lt k m₂ := Prf.hyp0
    have hPos₂ : Δ₂ ⊢[PRAAx] positivePivots A₂ m₂ := by
      simpa only [Δ₂, A₂, m₂, Fm.shift, Syn.shift, subst_positivePivots] using hPos₁.shift.wk
    -- Cauchy-Schwarz in `identityMat m₂` for `rowVec := transpose (subMat L₂ k zero one m₂) one m₂` and `v₂`
    let rowSlice := subMat L₂ k zero one m₂
    let rowVec := transpose rowSlice one m₂
    have hCS : Δ₂ ⊢[PRAAx] _ := (metric_cauchy_schwarz (identityMat m₂) rowVec v₂ m₂
      (symmetric_identityMat m₂) (positivePivots_identityMat m₂)).andE₂.andE₂
    have hk1 : Δ₂ ⊢[PRAAx] le (k + one) m₂ := le_congr (ipra_add_one_eq_succ k).eqSymm (.eqRefl m₂) hk
    have hU_cell : Δ₂ ⊢[PRAAx] rationalEq (bilinearForm (identityMat m₂) rowVec v₂ m₂) (cell u₂ k zero) := by
      unfold bilinearForm
      have b1 : Δ₂ ⊢[PRAAx] matEq (matMul (transpose rowVec m₂ one) (identityMat m₂) one m₂ m₂) rowSlice one m₂ :=
        matEq_trans (matMul_congr_left (identityMat m₂) one m₂ m₂ (transpose_transpose rowSlice one m₂))
          (matMul_id_right rowSlice one m₂)
      have b2 : Δ₂ ⊢[PRAAx] matEq (matMul rowSlice v₂ one m₂ one) (subMat u₂ k zero one one) one one :=
        matMul_subMat_rows L₂ v₂ k one m₂ m₂ one hk1
      have b3 := matEq_at (matEq_trans (matMul_congr_left v₂ one m₂ one b1) b2) ipra_zero_lt_one ipra_zero_lt_one
      have b4 : Δ₂ ⊢[PRAAx] _ := (subMat_at u₂ k zero one one zero zero ipra_zero_lt_one ipra_zero_lt_one).eqTrans
        (cell_congr (.eqRefl u₂) (ipra_add_zero k) (ipra_zero_add zero))
      exact rationalEq_trans b3 (rationalEq_of_eq b4)
    have hRow_norm : Δ₂ ⊢[PRAAx] rationalEq (quadForm (identityMat m₂) rowVec m₂) (cell LLT₂ k k) := by
      unfold quadForm bilinearForm
      have b1 : Δ₂ ⊢[PRAAx] matEq (matMul (transpose rowVec m₂ one) (identityMat m₂) one m₂ m₂) rowSlice one m₂ :=
        matEq_trans (matMul_congr_left (identityMat m₂) one m₂ m₂ (transpose_transpose rowSlice one m₂))
          (matMul_id_right rowSlice one m₂)
      have b2 : Δ₂ ⊢[PRAAx] matEq rowVec (subMat (transpose L₂ m₂ m₂) zero k m₂ one) m₂ one :=
        transpose_row_slice L₂ k m₂ hk
      have b3 : Δ₂ ⊢[PRAAx] matEq (matMul rowSlice (subMat (transpose L₂ m₂ m₂) zero k m₂ one) one m₂ one)
          (subMat LLT₂ k k one one) one one := by
        have r1 := matMul_subMat_rows L₂ (subMat (transpose L₂ m₂ m₂) zero k m₂ one) k one m₂ m₂ one hk1
        have r2 := matMul_subMat_cols L₂ (transpose L₂ m₂ m₂) m₂ m₂ k one m₂ hk1
        have h01 : Δ₂ ⊢[PRAAx] le (zero + one) one :=
          le_congr (ipra_zero_add one).eqSymm (.eqRefl one) (le_refl one)
        have r3 := matEq_subMat (r0 := k) (c0 := zero) (M := one) (N := one) hk1 h01 r2
        have r4 := matEq_subMat_subMat (A := LLT₂) (r0 := zero) (c0 := k) (M0 := m₂) (N0 := one)
          (r1 := k) (c1 := zero) (M := one) (N := one) hk1 h01
        have r5 : Δ₂ ⊢[PRAAx] _ := matEq_of_eq (M := one) (N := one)
          (subMat_congr (.eqRefl LLT₂) (ipra_zero_add k) (ipra_add_zero k) (.eqRefl one) (.eqRefl one))
        exact matEq_trans r1 (matEq_trans r3 (matEq_trans r4 r5))
      have b4 := matEq_at (matEq_trans (matMul_congr_matEq b1 b2) b3) ipra_zero_lt_one ipra_zero_lt_one
      have b5 : Δ₂ ⊢[PRAAx] _ := (subMat_at LLT₂ k k one one zero zero ipra_zero_lt_one ipra_zero_lt_one).eqTrans
        (cell_congr (.eqRefl LLT₂) (ipra_add_zero k) (ipra_add_zero k))
      exact rationalEq_trans b4 (rationalEq_of_eq b5)
    have huSq_cell : Δ₂ ⊢[PRAAx] rationalEq (cell uSq₂ k k) (multiply (cell u₂ k zero) (cell u₂ k zero)) := by
      have c1 : Δ₂ ⊢[PRAAx] matEq (subMat uSq₂ k k one one)
          (matMul (subMat u₂ k zero one one) (subMat (transpose u₂ m₂ one) zero k one one) one one one) one one := by
        have p1 := matMul_subMat_rows u₂ (subMat (transpose u₂ m₂ one) zero k one one) k one m₂ one one hk1
        have p2 := matMul_subMat_cols u₂ (transpose u₂ m₂ one) m₂ one k one m₂ hk1
        have h01 : Δ₂ ⊢[PRAAx] le (zero + one) one :=
          le_congr (ipra_zero_add one).eqSymm (.eqRefl one) (le_refl one)
        have p3 := matEq_subMat (r0 := k) (c0 := zero) (M := one) (N := one) hk1 h01 p2
        have p4 := matEq_subMat_subMat (A := uSq₂) (r0 := zero) (c0 := k) (M0 := m₂) (N0 := one)
          (r1 := k) (c1 := zero) (M := one) (N := one) hk1 h01
        have p5 : Δ₂ ⊢[PRAAx] _ := matEq_of_eq (M := one) (N := one)
          (subMat_congr (.eqRefl uSq₂) (ipra_zero_add k) (ipra_add_zero k) (.eqRefl one) (.eqRefl one))
        exact matEq_symm (matEq_trans p1 (matEq_trans p3 (matEq_trans p4 p5)))
      have d1 : Δ₂ ⊢[PRAAx] _ := rationalEq_trans (determinant_one _)
        (rationalEq_of_eq ((subMat_at uSq₂ k k one one zero zero ipra_zero_lt_one ipra_zero_lt_one).eqTrans
          (cell_congr (.eqRefl uSq₂) (ipra_add_zero k) (ipra_add_zero k))))
      have d2 := rationalEq_trans (determinant_congr_matEq _ _ one c1)
        (determinant_matMul (subMat u₂ k zero one one) (subMat (transpose u₂ m₂ one) zero k one one) one)
      have d3 : Δ₂ ⊢[PRAAx] rationalEq (determinant (subMat u₂ k zero one one) one) (cell u₂ k zero) :=
        rationalEq_trans (determinant_one _)
          (rationalEq_of_eq ((subMat_at u₂ k zero one one zero zero ipra_zero_lt_one ipra_zero_lt_one).eqTrans
            (cell_congr (.eqRefl u₂) (ipra_add_zero k) (ipra_zero_add zero))))
      have hz1 : Δ₂ ⊢[PRAAx] lt (zero + zero) one :=
        lt_congr (ipra_zero_add zero).eqSymm (.eqRefl one) ipra_zero_lt_one
      have d4 : Δ₂ ⊢[PRAAx] rationalEq (determinant (subMat (transpose u₂ m₂ one) zero k one one) one) (cell u₂ k zero) :=
        rationalEq_trans (determinant_one _)
          (rationalEq_of_eq (((subMat_at (transpose u₂ m₂ one) zero k one one zero zero ipra_zero_lt_one ipra_zero_lt_one).eqTrans
            (transpose_lookup u₂ m₂ one (zero + zero) (k + zero) hz1 (lt_congr (ipra_add_zero k).eqSymm (.eqRefl m₂) hk))).eqTrans
            (cell_congr (.eqRefl u₂) (ipra_add_zero k) (ipra_zero_add zero))))
      exact rationalEq_trans (rationalEq_symm d1) (rationalEq_trans d2 (rationalEq_multiply_congr d3 d4))
    have hCS' : Δ₂ ⊢[PRAAx] rationalLE (cell uSq₂ k k) (multiply (cell LLT₂ k k) nv₂) :=
      rationalLE_of_rationalEq
        (rationalEq_trans (rationalEq_multiply_congr hU_cell hU_cell) (rationalEq_symm huSq_cell))
        (rationalEq_multiply_congr hRow_norm (rationalEq_refl nv₂)) hCS
    have hWpos := weight_at_positive A₂ m₂ k hPos₂ hk
    have hMul := rationalLE_mul_pos_left hWpos hCS'
    have hLHS := matMul_diag_left W₂ uSq₂ m₂ m₂ k k hk hk
    have hRHS := rationalEq_trans
      (matMul_diag_left W₂ (scaleMat nv₂ LLT₂ m₂ m₂) m₂ m₂ k k hk hk)
      (rationalEq_multiply_congr (rationalEq_refl (entry W₂ k))
        (rationalEq_trans (rationalEq_of_eq ((scaleMat_at nv₂ LLT₂ m₂ m₂ k k hk hk).eqTrans
          (multiply_commutative nv₂ (cell LLT₂ k k)))) (rationalEq_refl _)))
    have hTermL : Δ₂ ⊢[PRAAx] term diagSumBody k (Syn.shift (matMul (diagMat m₁ W) uSq m₁ m₁ m₁)) ≐
        cell (matMul (diagMat m₂ W₂) uSq₂ m₂ m₂ m₂) k k := by
      rw [RationalFiniteSum.term, inst2_diagSumBody]
      simp only [uSq₂, u₂, L₂, W₂, A₂, m₂, v₂, uSq, u, L, W, A₁, m₁, Syn.shift, subst_matMul,
        subst_diagMat, subst_weightList, subst_transpose, subst_scaledFactor, subst_pairT,
        subst_one']
      exact .eqRefl _
    have hTermR : Δ₂ ⊢[PRAAx] term diagSumBody k (Syn.shift (matMul (diagMat m₁ W) (scaleMat nv LLT m₁ m₁) m₁ m₁ m₁)) ≐
        cell (matMul (diagMat m₂ W₂) (scaleMat nv₂ LLT₂ m₂ m₂) m₂ m₂ m₂) k k := by
      rw [RationalFiniteSum.term, inst2_diagSumBody]
      simp only [LLT₂, nv₂, L₂, W₂, A₂, m₂, v₂, LLT, nv, L, W, A₁, m₁, Syn.shift, subst_matMul,
        subst_diagMat, subst_scaleMat, subst_quadForm, subst_identityMat, subst_weightList,
        subst_transpose, subst_scaledFactor, subst_pairT]
      exact .eqRefl _
    exact rationalLE_of_rationalEq
      (rationalEq_trans (rationalEq_symm hLHS) (rationalEq_of_eq hTermL.eqSymm))
      (rationalEq_trans (rationalEq_symm hRHS) (rationalEq_of_eq hTermR.eqSymm)) hMul
  have hSumLe := sum_rationalLE_of_termwise diagSumBody diagSumBody m₁ _ _ hPointwise
  have hGoal1 : Δ ⊢[PRAAx] rationalLE (quadForm A₁ v m₁) (multiply nv (matTrace A₁ m₁)) :=
    rationalLE_of_rationalEq
      (rationalEq_trans (rationalEq_of_eq hTrL.eqSymm) (rationalEq_symm (rationalEq_trans hQ_eq hQF_trace)))
      (rationalEq_trans (rationalEq_of_eq hTrR.eqSymm) (rationalEq_symm hRHS_trace))
      hSumLe
  have hGoal2 : Δ ⊢[PRAAx] rationalEq (multiply nv (matTrace A₁ m₁))
      (quadForm (scaleMat (matTrace A₁ m₁) (identityMat m₁) m₁ m₁) v m₁) :=
    rationalEq_trans (rationalEq_of_eq (multiply_commutative nv (matTrace A₁ m₁)))
      (rationalEq_symm (quadForm_scaleMat (matTrace A₁ m₁) (identityMat m₁) v m₁))
  simpa only [A₁, m₁, Syn.shift, subst_scaleMat, subst_matTrace, subst_identityMat] using
    rationalLE_of_rationalEq_right hGoal2 hGoal1

/-- **PSD trace domination (`0 ⪯ A ⪯ tr(A) I`)** via epsilon-limit elimination from
`posDef_le_trace_id`. -/
theorem posSemiDef_le_trace_id {A m : PTm n}
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPSD : Γ ⊢[PRAAx] posSemiDef A m) :
    Γ ⊢[PRAAx] loewnerLe A (scaleMat (matTrace A m) (identityMat m) m m) m := by
  unfold loewnerLe
  refine .allI ?_
  let A₁ := Syn.shift A; let m₁ := Syn.shift m
  let v : PTm (n + 1) := var 0
  let Δ := Γ.map Fm.shift
  have hSym₁ : Δ ⊢[PRAAx] symmetric A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPSD₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSD.shift
  let nv := quadForm (identityMat m₁) v m₁
  let lhs := quadForm A₁ v m₁
  let rhs := multiply (matTrace A₁ m₁) nv
  let gap := add rhs (negative lhs)
  have hCnn : Δ ⊢[PRAAx] rationalLE scalarZero (multiply (natCode m₁) nv) :=
    product_nonnegative _ _ (rationalLE_zero_of_nonneg_num (natCode_nonnegative m₁))
      (posSemiDef_at (posSemiDef_of_positivePivots (identityMat m₁) m₁ (symmetric_identityMat m₁)
        (positivePivots_identityMat m₁)) (v := v))
  have hGapNN : Δ ⊢[PRAAx] rationalLE scalarZero gap := by
    refine nonneg_of_add_pos_mul_nonneg hCnn ?_
    intro ε hEps
    let Δ' := positive (negative gap) :: Δ
    let Aε := matAdd A₁ (scaleMat ε (identityMat m₁) m₁ m₁) m₁ m₁
    have hEpsSym : Δ' ⊢[PRAAx] symmetric (scaleMat ε (identityMat m₁) m₁ m₁) m₁ :=
      symmetric_scaleMat ε (identityMat m₁) m₁ (symmetric_identityMat m₁)
    have hEpsPos : Δ' ⊢[PRAAx] positivePivots (scaleMat ε (identityMat m₁) m₁ m₁) m₁ :=
      positivePivots_scaleMat ε (identityMat m₁) m₁ hEps (symmetric_identityMat m₁) (positivePivots_identityMat m₁)
    have hAε_sym : Δ' ⊢[PRAAx] symmetric Aε m₁ := symmetric_matAdd A₁ _ m₁ hSym₁.wk hEpsSym
    have hAε_pos : Δ' ⊢[PRAAx] positivePivots Aε m₁ :=
      positivePivots_matAdd_psd _ A₁ m₁ hEpsSym hEpsPos hSym₁.wk hPSD₁.wk
        |> positivePivots_congr_matEq (matAdd_comm _ A₁ m₁ m₁)
    have hDom := loewnerLe_at (v := v) (posDef_le_trace_id hAε_sym hAε_pos)
    have hLHS : Δ' ⊢[PRAAx] rationalEq (quadForm Aε v m₁) (add lhs (multiply ε nv)) :=
      quadForm_matAdd_metric A₁ (scaleMat ε (identityMat m₁) m₁ m₁) v m₁
        |> (fun hq => rationalEq_trans hq (rationalEq_add_congr (rationalEq_refl lhs) (quadForm_scaleMat ε (identityMat m₁) v m₁)))
    have hTr : Δ' ⊢[PRAAx] matTrace Aε m₁ ≐ add (matTrace A₁ m₁) (multiply ε (natCode m₁)) :=
      (matTrace_add A₁ (scaleMat ε (identityMat m₁) m₁ m₁) m₁).eqTrans
        (add_congr (.eqRefl _) ((matTrace_scale ε (identityMat m₁) m₁).eqTrans
          (multiply_congr (.eqRefl ε) (matTrace_id m₁))))
    have hRHS : Δ' ⊢[PRAAx] rationalEq (quadForm (scaleMat (matTrace Aε m₁) (identityMat m₁) m₁ m₁) v m₁)
        (add rhs (multiply ε (multiply (natCode m₁) nv))) := by
      have q1 : Δ' ⊢[PRAAx] rationalEq (quadForm (scaleMat (matTrace Aε m₁) (identityMat m₁) m₁ m₁) v m₁)
          (multiply (matTrace Aε m₁) nv) :=
        quadForm_scaleMat (matTrace Aε m₁) (identityMat m₁) v m₁
      have q2 : Δ' ⊢[PRAAx] rationalEq (multiply (matTrace Aε m₁) nv)
          (multiply (add (matTrace A₁ m₁) (multiply ε (natCode m₁))) nv) :=
        rationalEq_of_eq (multiply_congr hTr (.eqRefl nv))
      have q3 : Δ' ⊢[PRAAx] rationalEq (multiply (add (matTrace A₁ m₁) (multiply ε (natCode m₁))) nv)
          (add rhs (multiply ε (multiply (natCode m₁) nv))) :=
        rationalEq_of_eq ((multiply_commutative (Γ := Δ') (add (matTrace A₁ m₁) (multiply ε (natCode m₁))) nv).eqTrans
          ((multiply_add (Γ := Δ') nv (matTrace A₁ m₁) (multiply ε (natCode m₁))).eqTrans
            (add_congr (multiply_commutative (Γ := Δ') nv (matTrace A₁ m₁))
              ((multiply_commutative (Γ := Δ') nv (multiply ε (natCode m₁))).eqTrans
                (multiply_associative (Γ := Δ') ε (natCode m₁) nv)))))
      exact rationalEq_trans q1 (rationalEq_trans q2 q3)
    have hIneq : Δ' ⊢[PRAAx] rationalLE (add lhs (multiply ε nv))
        (add rhs (multiply ε (multiply (natCode m₁) nv))) :=
      rationalLE_of_rationalEq hLHS hRHS hDom
    have hEnV : Δ' ⊢[PRAAx] rationalLE scalarZero (multiply ε nv) :=
      product_nonnegative _ _ (positive_nonneg hEps)
        (posSemiDef_at (posSemiDef_of_positivePivots (identityMat m₁) m₁ (symmetric_identityMat m₁)
          (positivePivots_identityMat m₁)) (v := v))
    have hStep1 : Δ' ⊢[PRAAx] rationalLE lhs (add rhs (multiply ε (multiply (natCode m₁) nv))) :=
      transitive (rationalLE_of_rationalEq_left (rationalEq_add_zero_right lhs)
        (rationalLE_add_nonneg (reflexive lhs) hEnV)) hIneq
    have hStep2 := rationalLE_add_nonneg hStep1 (reflexive (negative lhs))
    have hL0 : Δ' ⊢[PRAAx] rationalEq (add lhs (negative lhs)) scalarZero :=
      rationalEq_of_eq (subtract_self lhs)
    let tail := multiply ε (multiply (natCode m₁) nv)
    have hR0 : Δ' ⊢[PRAAx] rationalEq (add (add rhs tail) (negative lhs)) (add gap tail) :=
      rationalEq_of_eq ((add_associative (Γ := Δ') rhs tail (negative lhs)).eqTrans
        ((add_congr (.eqRefl rhs) (add_commutative (Γ := Δ') tail (negative lhs))).eqTrans
          (add_associative (Γ := Δ') rhs (negative lhs) tail).eqSymm))
    exact rationalLE_of_rationalEq hL0 hR0 hStep2
  have hFinal1 : Δ ⊢[PRAAx] rationalLE lhs rhs :=
    rationalLE_of_rationalEq (rationalEq_add_zero_right lhs)
      (rationalEq_trans (rationalEq_of_eq ((add_commutative (Γ := Δ) lhs gap).eqTrans
        ((add_associative (Γ := Δ) rhs (negative lhs) lhs).eqTrans
          ((add_congr (.eqRefl rhs) ((add_commutative (Γ := Δ) (negative lhs) lhs).eqTrans
            (subtract_self lhs))).eqTrans (add_zero_right rhs)))))
        (rationalEq_recode rhs))
      (rationalLE_add_nonneg (reflexive lhs) hGapNN)
  have hFinal2 : Δ ⊢[PRAAx] rationalEq rhs
      (quadForm (scaleMat (matTrace A₁ m₁) (identityMat m₁) m₁ m₁) v m₁) :=
    rationalEq_symm (quadForm_scaleMat (matTrace A₁ m₁) (identityMat m₁) v m₁)
  simpa only [A₁, m₁, lhs, Syn.shift, subst_scaleMat, subst_matTrace, subst_identityMat] using
    rationalLE_of_rationalEq_right hFinal2 hFinal1

/-- Vector form of trace domination: `vᵀ A v ≤ tr(A) · (vᵀ v)` for symmetric PSD `A`. -/
theorem quadForm_le_trace_normSq {A v m : PTm n}
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPSD : Γ ⊢[PRAAx] posSemiDef A m) :
    Γ ⊢[PRAAx] rationalLE (quadForm A v m) (multiply (matTrace A m) (quadForm (identityMat m) v m)) :=
  rationalLE_of_rationalEq_right (quadForm_scaleMat (matTrace A m) (identityMat m) v m)
    (loewnerLe_at (v := v) (posSemiDef_le_trace_id hSym hPSD))

/-- **Trace submultiplicativity (`tr(A B) ≤ tr(A) tr(B)`)** for symmetric PSD matrices. -/
theorem trace_mul_le_mul_trace {A B m : PTm n}
    (hSymA : Γ ⊢[PRAAx] symmetric A m) (hPSDA : Γ ⊢[PRAAx] posSemiDef A m)
    (hSymB : Γ ⊢[PRAAx] symmetric B m) (hPSDB : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul A B m m m) m) (multiply (matTrace A m) (matTrace B m)) := by
  have hBdom := posSemiDef_le_trace_id hSymB hPSDB
  have hSymBI : Γ ⊢[PRAAx] symmetric (scaleMat (matTrace B m) (identityMat m) m m) m :=
    symmetric_scaleMat (matTrace B m) (identityMat m) m (symmetric_identityMat m)
  have hTrLe := loewnerLe_trace_mul_le hSymA hPSDA hSymB hSymBI hBdom
  have hMulId : Γ ⊢[PRAAx] matTrace (matMul A (scaleMat (matTrace B m) (identityMat m) m m) m m m) m ≐
      multiply (matTrace A m) (matTrace B m) :=
    (matTrace_congr_matEq (matEq_trans (scaleMat_mul_left (matTrace B m) A (identityMat m) m m m)
      (scaleMat_congr_matEq (rationalEq_refl (matTrace B m)) (matMul_id_right A m m)))).eqTrans
      ((matTrace_scale (matTrace B m) A m).eqTrans (multiply_commutative (matTrace B m) (matTrace A m)))
  exact rationalLE_congr (.eqRefl _) hMulId hTrLe

/-! ## Section 2: Swap Conjugation, Inverse-Diagonal Schur Formula, and Hadamard Trace Bounds -/

/-- `swapMat m r s` is symmetric (`(swapMat m r s)ᵀ = swapMat m r s`). -/
theorem transpose_swapMat (m r s : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (swapMat m r s) m m) (swapMat m r s) m m := by
  refine matEq_intro _ _ m m ?_
  let m₂ := Syn.shift (Syn.shift m); let r₂ := Syn.shift (Syn.shift r); let s₂ := Syn.shift (Syn.shift s)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp0
  have eq : Δ ⊢[PRAAx] cell (transpose (swapMat m₂ r₂ s₂) m₂ m₂) i j ≐ cell (swapMat m₂ r₂ s₂) i j := by
    refine .orE (eq_or_ne (swapIdx r₂ s₂ i) j) ?_ ?_
    · have hji : ((swapIdx r₂ s₂ i ≐ j) :: Δ) ⊢[PRAAx] swapIdx r₂ s₂ j ≐ i :=
        (swapIdx_congr (.eqRefl r₂) (.eqRefl s₂) Prf.hyp0.eqSymm).eqTrans (swapIdx_invol r₂ s₂ i)
      exact (transpose_lookup (swapMat m₂ r₂ s₂) m₂ m₂ i j hi.wk hj.wk).eqTrans
        ((swapMat_hit m₂ r₂ s₂ j i hj.wk hi.wk hji).eqTrans
          (swapMat_hit m₂ r₂ s₂ i j hi.wk hj.wk Prf.hyp0).eqSymm)
    · have hne : (neg (swapIdx r₂ s₂ i ≐ j) :: Δ) ⊢[PRAAx] neg (swapIdx r₂ s₂ j ≐ i) :=
        .impI (Prf.hyp1.impE (((swapIdx_invol (Γ := (swapIdx r₂ s₂ j ≐ i) :: neg (swapIdx r₂ s₂ i ≐ j) :: Δ)
          r₂ s₂ j).eqSymm.eqTrans (swapIdx_congr (.eqRefl r₂) (.eqRefl s₂) Prf.hyp0)).eqSymm))
      exact (transpose_lookup (swapMat m₂ r₂ s₂) m₂ m₂ i j hi.wk hj.wk).eqTrans
        ((swapMat_miss m₂ r₂ s₂ j i hj.wk hi.wk hne).eqTrans
          (swapMat_miss m₂ r₂ s₂ i j hi.wk hj.wk Prf.hyp0).eqSymm)
  simpa only [Δ, m₂, r₂, s₂, i, j, Syn.shift, subst_transpose, subst_swapMat] using rationalEq_of_eq eq

/-- `(det (swapMat m r s))² = 1` when `r, s < m`. -/
theorem swapMat_det_sq_eq_one (m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant (swapMat m r s) m) (determinant (swapMat m r s) m)) scalarOne :=
  rationalEq_trans (rationalEq_symm (determinant_matMul (swapMat m r s) (swapMat m r s) m))
    (rationalEq_trans (determinant_congr_matEq _ _ m (swapMat_mul_self m r s hr hs))
      (determinant_identityMat m))

/-- `swapMat m r s` is nonsingular when `r, s < m`. -/
theorem swapMat_nonzero_det (m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] nonzero (determinant (swapMat m r s) m) :=
  nonzero_left_of_multiply (nonzero_of_rationalEq scalar_one_nonzero (swapMat_det_sq_eq_one m r s hr hs))

theorem swapMat_conj_positivePivots (A m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m)
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] positivePivots (metricGram A (swapMat m r s) m m) m := by
  refine positivePivots_metricGram_of_inj A (swapMat m r s) m m hSym hPos (.allI (.impI ?_))
  let v : PTm (n + 1) := var 0
  let P₁ := swapMat (Syn.shift m) (Syn.shift r) (Syn.shift s)
  let m₁ := Syn.shift m
  let Δ := RationalOrthogonalBasis.vecZero (matMul P₁ v m₁ m₁ one) m₁ :: Γ.map Fm.shift
  have hr₁ : Δ ⊢[PRAAx] lt (Syn.shift r) m₁ := by
    simpa only [Δ, m₁, Fm.shift, Syn.shift, subst_lt] using hr.shift.wk
  have hs₁ : Δ ⊢[PRAAx] lt (Syn.shift s) m₁ := by
    simpa only [Δ, m₁, Fm.shift, Syn.shift, subst_lt] using hs.shift.wk
  have hz0 : Δ ⊢[PRAAx] matEq (matMul P₁ v m₁ m₁ one) (zeroMat m₁ one) m₁ one :=
    RationalPositiveDefiniteEquivalence.matEq_zeroMat_of_vecZero (Prf.hyp0 : Δ ⊢[PRAAx] _)
  have hv1 : Δ ⊢[PRAAx] matEq v (matMul (identityMat m₁) v m₁ m₁ one) m₁ one :=
    matEq_symm (matMul_id_left v m₁ one)
  have hv2 : Δ ⊢[PRAAx] matEq (matMul (identityMat m₁) v m₁ m₁ one)
      (matMul (matMul P₁ P₁ m₁ m₁ m₁) v m₁ m₁ one) m₁ one :=
    matMul_congr_left v m₁ m₁ one (matEq_symm (swapMat_mul_self m₁ (Syn.shift r) (Syn.shift s) hr₁ hs₁))
  have hv3 : Δ ⊢[PRAAx] matEq (matMul (matMul P₁ P₁ m₁ m₁ m₁) v m₁ m₁ one)
      (matMul P₁ (matMul P₁ v m₁ m₁ one) m₁ m₁ one) m₁ one :=
    matMul_assoc P₁ P₁ v m₁ m₁ m₁ one
  have hv4 : Δ ⊢[PRAAx] matEq (matMul P₁ (matMul P₁ v m₁ m₁ one) m₁ m₁ one) (zeroMat m₁ one) m₁ one :=
    matEq_trans (matMul_congr_right P₁ m₁ m₁ one hz0) (matMul_zero_right m₁ m₁ one P₁)
  have hv0 : Δ ⊢[PRAAx] matEq v (zeroMat m₁ one) m₁ one :=
    matEq_trans hv1 (matEq_trans hv2 (matEq_trans hv3 hv4))
  simpa only [Δ, P₁, m₁, v, Syn.shift, subst_swapMat] using
    RationalPositiveDefiniteEquivalence.vecZero_congr_matEq (matEq_symm hv0)
      (RationalPositiveDefiniteEquivalence.vecZero_zeroMat m₁)

theorem swapMat_conj_det (A m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram A (swapMat m r s) m m) m) (determinant A m) := by
  let P := swapMat m r s
  have d1 : Γ ⊢[PRAAx] _ := determinant_matMul (matMul (transpose P m m) A m m m) P m
  have d2 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr
    (determinant_matMul (transpose P m m) A m) (rationalEq_refl (determinant P m))
  have d3 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr
    (rationalEq_multiply_congr (determinant_transpose P m) (rationalEq_refl (determinant A m)))
    (rationalEq_refl (determinant P m))
  have hAssoc : Γ ⊢[PRAAx] rationalEq (multiply (multiply (determinant P m) (determinant A m)) (determinant P m))
      (multiply (multiply (determinant P m) (determinant P m)) (determinant A m)) :=
    rationalEq_of_eq ((multiply_associative _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) (multiply_commutative _ _)).eqTrans
        (multiply_associative _ _ _).eqSymm))
  exact rationalEq_trans d1 (rationalEq_trans d2 (rationalEq_trans d3
    (rationalEq_trans hAssoc (rationalEq_trans
      (rationalEq_multiply_congr (swapMat_det_sq_eq_one m r s hr hs) (rationalEq_refl _))
      (rationalEq_mul_one_left _)))))

theorem swapMat_conj_trace (A m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] matTrace (metricGram A (swapMat m r s) m m) m ≐ matTrace A m := by
  let P := swapMat m r s
  have c1 : Γ ⊢[PRAAx] _ := matTrace_mul_cyclic (transpose P m m) (matMul A P m m m) m m
  have a1 : Γ ⊢[PRAAx] matEq (metricGram A P m m) (matMul (transpose P m m) (matMul A P m m m) m m m) m m :=
    matMul_assoc (transpose P m m) A P m m m m
  have a2 : Γ ⊢[PRAAx] matEq (matMul (matMul A P m m m) (transpose P m m) m m m) A m m :=
    matEq_trans (matMul_assoc A P (transpose P m m) m m m m)
      (matEq_trans (matMul_congr_right A m m m
        (matEq_trans (matMul_congr_right P m m m (transpose_swapMat m r s)) (swapMat_mul_self m r s hr hs)))
        (matMul_id_right A m m))
  exact (matTrace_congr_matEq a1).eqTrans (c1.eqTrans (matTrace_congr_matEq a2))

theorem swapMat_conj_ratInv (A m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) (hAnz : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (ratInv (metricGram A (swapMat m r s) m m) m)
      (metricGram (ratInv A m) (swapMat m r s) m m) m m := by
  let P := swapMat m r s
  have hPnz := swapMat_nonzero_det m r s hr hs
  have hPTnz := nonzero_of_rationalEq hPnz (determinant_transpose P m)
  have hPinv : Γ ⊢[PRAAx] matEq (ratInv P m) P m m := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left (ratInv P m) m m)
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left (ratInv P m) m m m (matEq_symm (swapMat_mul_self m r s hr hs))
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc P P (ratInv P m) m m m m
    have p4 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right P m m m (ratInv_mul_right P m hPnz)) (matMul_id_right P m m)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))
  have hPTinv : Γ ⊢[PRAAx] matEq (ratInv (transpose P m m) m) (transpose P m m) m m :=
    matEq_trans (ratInv_congr_matEq (transpose_swapMat m r s) hPTnz)
      (matEq_trans hPinv (matEq_symm (transpose_swapMat m r s)))
  have hAPnz := nonzero_of_rationalEq
    (RationalPrimeValuation.value_multiply two (determinant A m) (determinant P m)
      prime_two hAnz hPnz).andE₁
    (determinant_matMul A P m)
  have hInv1 := ratInv_matMul (transpose P m m) (matMul A P m m m) m hPTnz hAPnz
  have hInv2 := ratInv_matMul A P m hAnz hPnz
  have hEq0 := matEq_trans
    (matMul_congr_left (ratInv (transpose P m m) m) m m m hInv2)
    (matMul_congr_matEq (matMul_congr_left (ratInv A m) m m m hPinv) hPTinv)
  have hSymP : Γ ⊢[PRAAx] _ := transpose_swapMat m r s
  have hFin2 : Γ ⊢[PRAAx] matEq (matMul (matMul P (ratInv A m) m m m) (transpose P m m) m m m)
      (metricGram (ratInv A m) P m m) m m :=
    matMul_congr_matEq
      (matMul_congr_left (ratInv A m) m m m (matEq_symm hSymP))
      hSymP
  exact matEq_trans (ratInv_congr_matEq (matMul_assoc (transpose P m m) A P m m m m)
      (nonzero_of_rationalEq hAnz (swapMat_conj_det A m r s hr hs)))
    (matEq_trans hInv1 (matEq_trans hEq0 hFin2))

theorem swapMat_conj_at (A m r s i j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (metricGram A (swapMat m r s) m m) i j)
      (cell A (swapIdx r s i) (swapIdx r s j)) := by
  let P := swapMat m r s
  -- Evaluate `(P * (A * P))_{i,j}` via `matMul_swap_left` twice (left and via transpose on right)!
  have eL : Γ ⊢[PRAAx] rationalEq (cell (metricGram A P m m) i j)
      (cell (matMul A P m m m) (swapIdx r s i) j) := by
    have hAssoc := matEq_at (matEq_trans (matMul_assoc (transpose P m m) A P m m m m)
      (matMul_congr_left (matMul A P m m m) m m m (transpose_swapMat m r s))) hi hj
    exact rationalEq_trans hAssoc (matMul_swap_left (matMul A P m m m) m m r s i j hr hs hi hj)
  have eR : Γ ⊢[PRAAx] rationalEq (cell (matMul A P m m m) (swapIdx r s i) j)
      (cell A (swapIdx r s i) (swapIdx r s j)) := by
    have hi' : Γ ⊢[PRAAx] lt (swapIdx r s i) m := swapIdx_lt r s i m hr hs hi
    have hT := rationalEq_of_eq (transpose_lookup (matMul A P m m m) m m j (swapIdx r s i) hj hi')
    have hTM := matEq_at (matMul_congr_left (transpose A m m) m m m (transpose_swapMat m r s)
      |> matEq_trans (transpose_matMul A P m m m)) hj hi'
    have hSw := matMul_swap_left (transpose A m m) m m r s j (swapIdx r s i) hr hs hj hi'
    have hj' : Γ ⊢[PRAAx] lt (swapIdx r s j) m := swapIdx_lt r s j m hr hs hj
    have hT2 := rationalEq_of_eq (transpose_lookup A m m (swapIdx r s j) (swapIdx r s i) hj' hi')
    exact rationalEq_trans (rationalEq_symm hT) (rationalEq_trans hTM (rationalEq_trans hSw hT2))
  exact rationalEq_trans eL eR

theorem ratInv_swapMat_conj_at (A m r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) (hAnz : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] rationalEq (cell (ratInv (metricGram A (swapMat m r s) m m) m) s s)
      (cell (ratInv A m) r r) := by
  have h1 := matEq_at (swapMat_conj_ratInv A m r s hr hs hAnz) hs hs
  have h2 := swapMat_conj_at (ratInv A m) m r s s s hr hs hs hs
  have h3 : Γ ⊢[PRAAx] cell (ratInv A m) (swapIdx r s s) (swapIdx r s s) ≐ cell (ratInv A m) r r := by
    refine .orE (eq_or_ne s r) ?_ ?_
    · have hs_eq : ((s ≐ r) :: Γ) ⊢[PRAAx] swapIdx r s s ≐ r :=
        (swapIdx_r r s s Prf.hyp0).eqTrans Prf.hyp0
      exact cell_congr (.eqRefl _) hs_eq hs_eq
    · have hs_eq : (neg (s ≐ r) :: Γ) ⊢[PRAAx] swapIdx r s s ≐ r :=
        swapIdx_s r s s Prf.hyp0 (.eqRefl s)
      exact cell_congr (.eqRefl _) hs_eq hs_eq
  exact rationalEq_trans h1 (rationalEq_trans h2 (rationalEq_of_eq h3))

/-- **Inverse-diagonal Schur determinant formula (`(M⁻¹)_{m,m} = det(M₁₁) / det(M)`)**. -/
theorem ratInv_last_diag_eq_det_div (M m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots M (succ m)) :
    let M₁₁ := subMat M zero zero m m
    Γ ⊢[PRAAx] rationalEq (cell (ratInv M (succ m)) m m)
      (divide (determinant M₁₁ m) (determinant M (succ m))) := by
  intro M₁₁
  have hm1 : Γ ⊢[PRAAx] succ m ≐ m + one := (ipra_add_one_eq_succ m).eqSymm
  have hSym' : Γ ⊢[PRAAx] symmetric M (m + one) := by
    ipra_rw [hm1.eqSymm] using [subst_symmetric]; exact hSym
  have hPos' : Γ ⊢[PRAAx] positivePivots M (m + one) := by
    ipra_rw [hm1.eqSymm] using [subst_positivePivots]; exact hPos
  have hMdetPos := positive_determinant_of_positivePivots M (m + one) hSym' hPos'
  have hMnz := positive_nonzero hMdetPos
  have hM11_pos : Γ ⊢[PRAAx] positivePivots M₁₁ m :=
    positivePivots_principal_subMat M zero m (m + one)
      (le_congr (ipra_zero_add m).eqSymm (.eqRefl _) (ipra_le_add_right m one)) hSym' hPos'
  have hM11_sym : Γ ⊢[PRAAx] symmetric M₁₁ m :=
    symmetric_principal_subMat (le_congr (ipra_zero_add m).eqSymm (.eqRefl _) (ipra_le_add_right m one)) hSym'
  have hM11nz := symmetric_positive_nonzero M₁₁ m hM11_sym hM11_pos
  let K := ratInv M (m + one)
  let S := blockSchur M m one
  let K_elim := matMul (subMat M m zero one m) (ratInv M₁₁ m) one m m
  let L_elim := blockLowerTri (identityMat m) (matNeg K_elim one m) (identityMat one) m one
  let U := blockUpperTri M₁₁ (subMat M zero m m one) S m one
  have hSchur := matMul_blockLowerTri_schur M m one hM11nz
  have hMK := ratInv_mul_right M (m + one) hMnz
  have hProd : Γ ⊢[PRAAx] matEq (matMul U K (m + one) (m + one) (m + one))
      L_elim (m + one) (m + one) := by
    have p1 := matEq_trans (matMul_congr_left K (m + one) (m + one) (m + one) (matEq_symm hSchur))
      (matMul_assoc L_elim M K (m + one) (m + one) (m + one) (m + one))
    have p2 := matEq_trans (matMul_congr_right L_elim (m + one) (m + one) (m + one) hMK)
      (matMul_id_right L_elim (m + one) (m + one))
    exact matEq_trans p1 p2
  let K₁₂ := subMat K zero m m one
  let K₂₂ := subMat K m m one one
  have hBotRow : Γ ⊢[PRAAx] matEq (subMat U m zero one (m + one))
      (hcatMat (zeroMat one m) S one m one) one (m + one) := by
    refine matEq_intro _ _ one (m + one) ?_
    let M₂ := Syn.shift (Syn.shift M); let m₂ := Syn.shift (Syn.shift m)
    let M₁₁' := subMat M₂ zero zero m₂ m₂; let S₂ := blockSchur M₂ m₂ one
    let U₂ := blockUpperTri M₁₁' (subMat M₂ zero m₂ m₂ one) S₂ m₂ one
    let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
    let Δ := lt j (m₂ + one) :: lt i one :: Γ.map (Fm.shift ∘ Fm.shift)
    have hi0 : Δ ⊢[PRAAx] i ≐ zero := ipra_lt_one_eq_zero Prf.hyp1
    have hmi_eq : Δ ⊢[PRAAx] m₂ + i ≐ m₂ :=
      (congrAdd (.eqRefl m₂) hi0).eqTrans (ipra_add_zero m₂)
    have hmi_ge : Δ ⊢[PRAAx] le m₂ (m₂ + i) := le_add_right m₂ i
    have hmi_lt : Δ ⊢[PRAAx] lt (m₂ + i) (m₂ + one) :=
      lt_congr hmi_eq.eqSymm (ipra_add_one_eq_succ m₂).eqSymm (ipra_lt_succ m₂)
    have hmonus_i : Δ ⊢[PRAAx] monus (m₂ + i) m₂ ≐ i :=
      (congrMonus hmi_eq (.eqRefl m₂)).eqTrans ((ipra_monus_self m₂).eqTrans hi0.eqSymm)
    have hz_j : Δ ⊢[PRAAx] lt (zero + j) (m₂ + one) :=
      lt_congr (ipra_zero_add j).eqSymm (.eqRefl _) Prf.hyp0
    have hSub : Δ ⊢[PRAAx] cell (subMat U₂ m₂ zero one (m₂ + one)) i j ≐ cell U₂ (m₂ + i) (zero + j) :=
      subMat_at U₂ m₂ zero one (m₂ + one) i j Prf.hyp1 Prf.hyp0
    have hEq : Δ ⊢[PRAAx] cell U₂ (m₂ + i) (zero + j) ≐
        cell (hcatMat (zeroMat one m₂) S₂ one m₂ one) i j := by
      refine .orE (lt_or_le j m₂) ?_ ?_
      · have hj_z : (lt j m₂ :: Δ) ⊢[PRAAx] lt (zero + j) m₂ :=
          lt_congr (ipra_zero_add j).eqSymm (.eqRefl m₂) Prf.hyp0
        have u1 := RationalBlockTriangular.blockUpperTri_bl M₁₁' (subMat M₂ zero m₂ m₂ one)
          S₂ m₂ one (m₂ + i) (zero + j) hmi_ge.wk hmi_lt.wk hj_z
        have h1 : (lt j m₂ :: Δ) ⊢[PRAAx] _ := hcatMat_left (zeroMat one m₂) S₂ one m₂ one i j Prf.hyp1.wk Prf.hyp0
        have h2 : (lt j m₂ :: Δ) ⊢[PRAAx] _ := zeroMat_at one m₂ i j Prf.hyp1.wk Prf.hyp0
        exact u1.eqTrans (h1.eqTrans h2).eqSymm
      · have hj_ge : (le m₂ j :: Δ) ⊢[PRAAx] le m₂ (zero + j) :=
          le_congr (.eqRefl m₂) (ipra_zero_add j).eqSymm Prf.hyp0
        have u1 := RationalBlockTriangular.blockUpperTri_br M₁₁' (subMat M₂ zero m₂ m₂ one)
          S₂ m₂ one (m₂ + i) (zero + j) hmi_ge.wk hmi_lt.wk hj_ge hz_j.wk
        have u2 : (le m₂ j :: Δ) ⊢[PRAAx] _ := cell_congr (.eqRefl S₂) hmonus_i.wk
          (congrMonus (ipra_zero_add j) (.eqRefl m₂))
        have h1 : (le m₂ j :: Δ) ⊢[PRAAx] _ := hcatMat_right (zeroMat one m₂) S₂ one m₂ one i j Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
        exact u1.eqTrans (u2.eqTrans h1.eqSymm)
    simpa only [Δ, U₂, S₂, M₁₁', U, S, M₁₁, M₂, m₂, i, j, Syn.shift, subst_subMat,
      subst_blockUpperTri, subst_blockSchur, subst_hcatMat, subst_zeroMat, subst_zero',
      subst_one', PTm.subst_add] using rationalEq_of_eq (hSub.eqTrans hEq)
  have hRightCol : Γ ⊢[PRAAx] matEq (subMat K zero m (m + one) one) (vcatMat K₁₂ K₂₂ m one one)
      (m + one) one := by
    refine matEq_intro _ _ (m + one) one ?_
    let K₂ := Syn.shift (Syn.shift K); let m₂ := Syn.shift (Syn.shift m)
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ := lt c one :: lt r (m₂ + one) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hrLt : Δ ⊢[PRAAx] lt r (m₂ + one) := Prf.hyp1
    have hcLt : Δ ⊢[PRAAx] lt c one := Prf.hyp0
    have hSub : Δ ⊢[PRAAx] cell (subMat K₂ zero m₂ (m₂ + one) one) r c ≐ cell K₂ (zero + r) (m₂ + c) :=
      subMat_at K₂ zero m₂ (m₂ + one) one r c hrLt hcLt
    have hEq : Δ ⊢[PRAAx] cell K₂ (zero + r) (m₂ + c) ≐
        cell (vcatMat (subMat K₂ zero m₂ m₂ one) (subMat K₂ m₂ m₂ one one) m₂ one one) r c := by
      refine .orE (lt_or_le r m₂) ?_ ?_
      · have v1 := vcatMat_top (subMat K₂ zero m₂ m₂ one) (subMat K₂ m₂ m₂ one one)
          m₂ one one r c Prf.hyp0 hcLt.wk
        have v2 := subMat_at K₂ zero m₂ m₂ one r c Prf.hyp0 hcLt.wk
        exact (v1.eqTrans v2).eqSymm
      · have hr_lt_add : (le m₂ r :: Δ) ⊢[PRAAx] lt (PTm.monus r m₂) one :=
          ipra_add_monus_lt Prf.hyp0 hrLt.wk
        have v1 := vcatMat_bot (subMat K₂ zero m₂ m₂ one) (subMat K₂ m₂ m₂ one one)
          m₂ one one r c Prf.hyp0 hrLt.wk hcLt.wk
        have v2 := subMat_at K₂ m₂ m₂ one one (PTm.monus r m₂) c hr_lt_add hcLt.wk
        have hr_sum := eq_add_of_le (Prf.hyp0 : (le m₂ r :: Δ) ⊢[PRAAx] _)
        have hidx : (le m₂ r :: Δ) ⊢[PRAAx] zero + r ≐ m₂ + PTm.monus r m₂ :=
          (ipra_zero_add r).eqTrans hr_sum
        exact (cell_congr (.eqRefl K₂) hidx (.eqRefl (m₂ + c))).eqTrans (v1.eqTrans v2).eqSymm
    simpa only [Δ, K₁₂, K₂₂, K₂, K, m₂, r, c, Syn.shift, subst_subMat, subst_vcatMat,
      subst_ratInv, subst_zero', subst_one', PTm.subst_add] using rationalEq_of_eq (hSub.eqTrans hEq)
  have hSubMul : Γ ⊢[PRAAx] matEq
      (matMul (subMat U m zero one (m + one)) (subMat K zero m (m + one) one) one (m + one) one)
      (subMat (matMul U K (m + one) (m + one) (m + one)) m m one one) one one := by
    have hm_le : Γ ⊢[PRAAx] le (m + one) (m + one) := le_refl (m + one)
    have h01 : Γ ⊢[PRAAx] le (zero + one) one :=
      le_congr (ipra_zero_add one).eqSymm (.eqRefl one) (le_refl one)
    have r1 := matMul_subMat_rows U (subMat K zero m (m + one) one) m one (m + one) (m + one) one hm_le
    have r2 := matMul_subMat_cols U K (m + one) (m + one) m one (m + one) hm_le
    have r3 := matEq_subMat (r0 := m) (c0 := zero) (M := one) (N := one) hm_le h01 r2
    have r4 := matEq_subMat_subMat (A := matMul U K (m + one) (m + one) (m + one))
      (r0 := zero) (c0 := m) (M0 := m + one) (N0 := one) (r1 := m) (c1 := zero)
      (M := one) (N := one) hm_le h01
    have r5 : Γ ⊢[PRAAx] _ := matEq_of_eq (M := one) (N := one)
      (subMat_congr (.eqRefl (matMul U K (m + one) (m + one) (m + one))) (ipra_zero_add m) (ipra_add_zero m) (.eqRefl one) (.eqRefl one))
    exact matEq_trans r1 (matEq_trans r3 (matEq_trans r4 r5))
  have hBlockMul : Γ ⊢[PRAAx] matEq
      (matMul (hcatMat (zeroMat one m) S one m one) (vcatMat K₁₂ K₂₂ m one one) one (m + one) one)
      (matMul S K₂₂ one one one) one one := by
    have hm : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (zeroMat one m) S K₁₂ K₂₂ one m one one
    have hz : Γ ⊢[PRAAx] _ := matMul_zero_left one m one K₁₂
    exact matEq_trans hm (matEq_trans (matAdd_congr_matEq hz (matEq_refl _ one one))
      (matAdd_zero_left (matMul S K₂₂ one one one) one one))
  have hLbr : Γ ⊢[PRAAx] matEq (subMat L_elim m m one one) (identityMat one) one one := by
    refine matEq_intro _ _ one one ?_
    let L₂ := Syn.shift (Syn.shift L_elim); let m₂ := Syn.shift (Syn.shift m)
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ := lt c one :: lt r one :: Γ.map (Fm.shift ∘ Fm.shift)
    have hr0 : Δ ⊢[PRAAx] r ≐ zero := ipra_lt_one_eq_zero Prf.hyp1
    have hc0 : Δ ⊢[PRAAx] c ≐ zero := ipra_lt_one_eq_zero Prf.hyp0
    have hmr_eq : Δ ⊢[PRAAx] m₂ + r ≐ m₂ := (congrAdd (.eqRefl m₂) hr0).eqTrans (ipra_add_zero m₂)
    have hmc_eq : Δ ⊢[PRAAx] m₂ + c ≐ m₂ := (congrAdd (.eqRefl m₂) hc0).eqTrans (ipra_add_zero m₂)
    have hmr_lt : Δ ⊢[PRAAx] lt (m₂ + r) (m₂ + one) :=
      lt_congr hmr_eq.eqSymm (ipra_add_one_eq_succ m₂).eqSymm (ipra_lt_succ m₂)
    have hmc_lt : Δ ⊢[PRAAx] lt (m₂ + c) (m₂ + one) :=
      lt_congr hmc_eq.eqSymm (ipra_add_one_eq_succ m₂).eqSymm (ipra_lt_succ m₂)
    have hmonR : Δ ⊢[PRAAx] monus (m₂ + r) m₂ ≐ r :=
      (congrMonus hmr_eq (.eqRefl m₂)).eqTrans ((ipra_monus_self m₂).eqTrans hr0.eqSymm)
    have hmonC : Δ ⊢[PRAAx] monus (m₂ + c) m₂ ≐ c :=
      (congrMonus hmc_eq (.eqRefl m₂)).eqTrans ((ipra_monus_self m₂).eqTrans hc0.eqSymm)
    have hL2_eq : L₂ = blockLowerTri (identityMat m₂)
        (matNeg (matMul (subMat (Syn.shift (Syn.shift M)) m₂ zero one m₂)
          (ratInv (subMat (Syn.shift (Syn.shift M)) zero zero m₂ m₂) m₂) one m₂ m₂) one m₂)
        (identityMat one) m₂ one := by
      simp only [L₂, L_elim, K_elim, M₁₁, m₂, Syn.shift, subst_blockLowerTri, subst_identityMat,
        subst_matNeg, subst_matMul, subst_subMat, subst_ratInv, subst_zero', subst_one']
    have s1 : Δ ⊢[PRAAx] _ := subMat_at L₂ m₂ m₂ one one r c Prf.hyp1 Prf.hyp0
    rw [hL2_eq] at s1
    have b1 := blockLowerTri_br (identityMat m₂)
      (matNeg (matMul (subMat (Syn.shift (Syn.shift M)) m₂ zero one m₂)
        (ratInv (subMat (Syn.shift (Syn.shift M)) zero zero m₂ m₂) m₂) one m₂ m₂) one m₂)
      (identityMat one) m₂ one (m₂ + r) (m₂ + c) (le_add_right m₂ r) hmr_lt (le_add_right m₂ c) hmc_lt
    have b2 := cell_congr (.eqRefl (identityMat one)) hmonR hmonC
    simpa only [Δ, L₂, L_elim, K_elim, M₁₁, m₂, r, c, Syn.shift, subst_subMat, subst_blockLowerTri,
      subst_identityMat, subst_matNeg, subst_matMul, subst_ratInv, subst_zero', subst_one',
      PTm.subst_add] using rationalEq_of_eq (s1.eqTrans (b1.eqTrans b2))
  have hSK22_id : Γ ⊢[PRAAx] matEq (matMul S K₂₂ one one one) (identityMat one) one one :=
    matEq_trans (matEq_symm hBlockMul)
      (matEq_trans (matMul_congr_matEq (matEq_symm hBotRow) (matEq_symm hRightCol))
        (matEq_trans hSubMul (matEq_trans (matEq_subMat (le_refl (m + one)) (le_refl (m + one)) hProd) hLbr)))
  have hDetSK22 := rationalEq_trans (rationalEq_symm (determinant_matMul S K₂₂ one))
    (rationalEq_trans (determinant_congr_matEq _ _ one hSK22_id) (determinant_identityMat one))
  have hK22_cell : Γ ⊢[PRAAx] rationalEq (determinant K₂₂ one) (cell K m m) :=
    rationalEq_trans (determinant_one K₂₂)
      (rationalEq_of_eq ((subMat_at K m m one one zero zero ipra_zero_lt_one ipra_zero_lt_one).eqTrans
        (cell_congr (.eqRefl K) (ipra_add_zero m) (ipra_add_zero m))))
  have hDetS_Kmm : Γ ⊢[PRAAx] rationalEq (multiply (determinant S one) (cell K m m)) scalarOne :=
    rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_symm hK22_cell)) hDetSK22
  have hDetSchur := determinant_blockSchur M m one hM11nz
  have hMulEq1 : Γ ⊢[PRAAx] rationalEq (multiply (determinant M (m + one)) (cell K m m)) (determinant M₁₁ m) := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr hDetSchur (rationalEq_refl (cell K m m))
    have p2 : Γ ⊢[PRAAx] _ := rationalEq_of_eq (multiply_associative (determinant M₁₁ m) (determinant S one) (cell K m m))
    have p3 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_refl (determinant M₁₁ m)) hDetS_Kmm
    have p4 : Γ ⊢[PRAAx] _ := rationalEq_mul_one_right (determinant M₁₁ m)
    exact rationalEq_trans p1 (rationalEq_trans p2 (rationalEq_trans p3 p4))
  have hMulEq2 : Γ ⊢[PRAAx] rationalEq (multiply (determinant M (m + one)) (cell K m m))
      (multiply (determinant M (m + one)) (divide (determinant M₁₁ m) (determinant M (m + one)))) :=
    rationalEq_trans hMulEq1
      (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq ((multiply_commutative (determinant M (m + one)) _).eqTrans
          (multiply_divide_cancel (determinant M₁₁ m) (determinant M (m + one)) hMnz)))
        (rationalEq_recode (determinant M₁₁ m))))
  have hKmm_eq : Γ ⊢[PRAAx] rationalEq (cell K m m)
      (divide (determinant M₁₁ m) (determinant M (m + one))) :=
    antisymm
      (rationalLE_cancel_pos_left hMdetPos (eq_le hMulEq2))
      (rationalLE_cancel_pos_left hMdetPos (eq_le (rationalEq_symm hMulEq2)))
  have hInvTerm := cell_congr (RationalPositiveDefiniteInverse.ratInv_congr (.eqRefl M) hm1)
    (.eqRefl m) (.eqRefl m)
  have hDetTerm := determinant_congr (.eqRefl M) hm1
  exact rationalEq_trans (rationalEq_of_eq hInvTerm)
    (rationalEq_trans hKmm_eq (rationalEq_of_eq (divide_congr (.eqRefl (determinant M₁₁ m)) hDetTerm.eqSymm)))

/-- Diagonal-entry integrand `A_{k,k}` for `ratProd`. -/
def diagEntryBody : PTm 2 := cell (var 1) (var 0) (var 0)

/-- Finite product `∏_{k < m} A_{k,k}` of the diagonal entries of `A`. -/
def diagProd (A m : PTm n) : PTm n := ratProd diagEntryBody m A
ipra_subst diagProd [subst_ratProd]

theorem diagProd_congr {A A' m m' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] diagProd A m ≐ diagProd A' m' :=
  RationalLiftChainExchange.ratProd_congr hm hA

theorem diagProd_zero (A : PTm n) : Γ ⊢[PRAAx] diagProd A zero ≐ scalarOne :=
  ratProd_zero diagEntryBody A

theorem diagProd_succ (A k : PTm n) :
    Γ ⊢[PRAAx] diagProd A (succ k) ≐ multiply (diagProd A k) (cell A k k) := by
  simpa only [diagProd, diagEntryBody, inst2, subst_cell, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using ratProd_succ (Γ := Γ) diagEntryBody k A

/-- **Hadamard's determinant inequality**: for symmetric SPD `A` (`positivePivots A m`),
`det(A) ≤ ∏_{k < m} A_{k,k}`. -/
theorem hadamard_det_le_diag_prod (A m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] rationalLE (determinant A m) (diagProd A m) := by
  have hm1 : Γ ⊢[PRAAx] m * one ≐ m := ipra_mul_one m
  have hSym' : Γ ⊢[PRAAx] symmetric A (m * one) := by
    ipra_rw [hm1] using [subst_symmetric]; exact hSym
  have hPos' : Γ ⊢[PRAAx] positivePivots A (m * one) := by
    ipra_rw [hm1] using [subst_positivePivots]; exact hPos
  have hBH := block_hadamard_inequality A m one hSym' hPos'
  have hDetEq : Γ ⊢[PRAAx] determinant A (m * one) ≐ determinant A m :=
    determinant_congr (.eqRefl A) hm1
  have hProdEq : Γ ⊢[PRAAx] rationalEq (diagBlockDetProd A m one) (diagProd A m) := by
    unfold diagBlockDetProd diagProd
    refine RationalLiftChainExchange.ratProd_congr_bounded blockDetBody diagEntryBody m (pairT A one) A ?_
    refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let m₁ := Syn.shift m
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
    have e1 : Δ ⊢[PRAAx] _ := inst2_blockDetBody k A₁ one
    have e2 : Δ ⊢[PRAAx] _ := determinant_one (blk A₁ k k one)
    have e3 : Δ ⊢[PRAAx] _ := blk_at A₁ k k one zero zero ipra_zero_lt_one ipra_zero_lt_one
    have e4 : Δ ⊢[PRAAx] _ := cell_congr (.eqRefl A₁)
      ((congrAdd (ipra_mul_one k) (.eqRefl zero)).eqTrans (ipra_add_zero k))
      ((congrAdd (ipra_mul_one k) (.eqRefl zero)).eqTrans (ipra_add_zero k))
    have eRHS : Δ ⊢[PRAAx] inst2 diagEntryBody k A₁ ≐ cell A₁ k k := by
      simp only [diagEntryBody, inst2, subst_cell, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact .eqRefl _
    have hL : Δ ⊢[PRAAx] rationalEq (inst2 blockDetBody k (pairT A₁ one)) (inst2 diagEntryBody k A₁) :=
      rationalEq_trans (rationalEq_of_eq e1) (rationalEq_trans e2
        (rationalEq_of_eq (e3.eqTrans (e4.eqTrans eRHS.eqSymm))))
    simpa only [Δ, A₁, m₁, k, Syn.shift, subst_pairT, subst_one'] using hL
  exact rationalLE_of_rationalEq (rationalEq_of_eq hDetEq) hProdEq hBH

private theorem diagProd_nonneg (A k m : PTm n) (hk : Γ ⊢[PRAAx] le k m)
    (hPSD : Γ ⊢[PRAAx] posSemiDef A m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (diagProd A k) := by
  let A₁ := Syn.shift A; let m₁ := Syn.shift m
  let P : Fm PTm (n + 1) := le (var 0) m₁ ⟶ rationalLE scalarZero (diagProd A₁ (var 0))
  have hAll := (PRA.qfInd (Γ := Γ) P ⟨trivial, trivial⟩
    (by
      simp only [P, A₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
        subst_diagProd, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      exact rationalLE_of_rationalEq_right (rationalEq_of_eq (diagProd_zero A).eqSymm)
        (positive_nonneg scalar_one_positive))
    (by
      simp only [P, A₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
        subst_diagProd, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let j : PTm (n + 1) := var 0
      let Δ := le (succ j) m₁ :: P :: Γ.map Fm.shift
      have hj : Δ ⊢[PRAAx] lt j m₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] rationalLE scalarZero (diagProd A₁ j) := Prf.hyp1.impE (le_of_lt hj)
      have hPSD₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁ := by
        simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSD.shift.wk.wk
      have hDiagNN := posSemiDef_diag_nonneg hPSD₁ hj
      exact rationalLE_of_rationalEq_right (rationalEq_of_eq (diagProd_succ A₁ j).eqSymm)
        (product_nonnegative _ _ ih hDiagNN))).allE k
  have hAll' : Γ ⊢[PRAAx] le k m ⟶ rationalLE scalarZero (diagProd A k) := by
    simpa only [P, A₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
      subst_diagProd, Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll
  exact hAll'.impE hk

/-- **Determinant–trace power bound**: for symmetric SPD `A` (`positivePivots A m`),
`det(A) ≤ tr(A)^m`. -/
theorem det_le_trace_pow (A m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] rationalLE (determinant A m) (power (matTrace A m) m) := by
  have hPSD := posSemiDef_of_positivePivots A m hSym hPos
  let A₁ := Syn.shift A; let m₁ := Syn.shift m
  let P : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ rationalLE (diagProd A₁ (var 0)) (power (matTrace A₁ m₁) (var 0))
  have hAll := (PRA.qfInd (Γ := Γ) P ⟨trivial, trivial⟩
    (by
      simp only [P, A₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_diagProd,
        subst_power, subst_matTrace, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      exact rationalLE_of_rationalEq (rationalEq_of_eq (diagProd_zero A).eqSymm)
        (rationalEq_of_eq (power_zero (matTrace A m)).eqSymm) (reflexive scalarOne))
    (by
      simp only [P, A₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_diagProd,
        subst_power, subst_matTrace, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let Δ := le (succ k) m₁ :: P :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] rationalLE (diagProd A₁ k) (power (matTrace A₁ m₁) k) :=
        Prf.hyp1.impE (le_of_lt hk)
      have hPSD₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁ := by
        simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSD.shift.wk.wk
      have hProdNN := diagProd_nonneg A₁ k m₁ (le_of_lt hk) hPSD₁
      have hDiagNN := posSemiDef_diag_nonneg hPSD₁ hk
      have hDiagLe := diag_le_trace_of_posSemiDef hPSD₁ hk
      exact rationalLE_of_rationalEq (rationalEq_of_eq (diagProd_succ A₁ k).eqSymm)
        (rationalEq_of_eq (power_succ (matTrace A₁ m₁) k).eqSymm)
        (rationalLE_mul_nonneg hProdNN hDiagNN ih hDiagLe))).allE m
  have hAll' : Γ ⊢[PRAAx] le m m ⟶ rationalLE (diagProd A m) (power (matTrace A m) m) := by
    simpa only [P, A₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_diagProd,
      subst_power, subst_matTrace, Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll
  have hDiagPow : Γ ⊢[PRAAx] rationalLE (diagProd A m) (power (matTrace A m) m) :=
    hAll'.impE (le_refl (Γ := Γ) m)
  exact transitive (hadamard_det_le_diag_prod A m hSym hPos) hDiagPow

private theorem principal_subMat_trace_le (B m : PTm n)
    (hPSD : Γ ⊢[PRAAx] posSemiDef B (succ m)) :
    Γ ⊢[PRAAx] rationalLE (matTrace (subMat B zero zero m m) m) (matTrace B (succ m)) := by
  let B₁₁ := subMat B zero zero m m
  have hPrefixEq : Γ ⊢[PRAAx] matTrace B₁₁ m ≐ sum diagSumBody m B := by
    refine sum_ext diagSumBody diagSumBody m B₁₁ B (.allI (.impI ?_))
    let j : PTm (n + 1) := var 0
    let B₁ := Syn.shift B; let m₁ := Syn.shift m
    let Δ := lt j m₁ :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j m₁ := Prf.hyp0
    have h1 := (subMat_at B₁ zero zero m₁ m₁ j j hj hj).eqTrans
      (cell_congr (.eqRefl B₁) (ipra_zero_add j) (ipra_zero_add j))
    simpa only [Δ, B₁, m₁, j, B₁₁, RationalFiniteSum.term, inst2_diagSumBody,
      Syn.shift, subst_subMat, subst_zero'] using rationalEq_of_eq h1
  have hSucc : Γ ⊢[PRAAx] matTrace B (succ m) ≐ add (sum diagSumBody m B) (cell B m m) := by
    simpa only [matTrace, RationalFiniteSum.term, inst2_diagSumBody] using
      RationalFiniteSum.sum_succ (Γ := Γ) diagSumBody m B
  have hDiagNN := posSemiDef_diag_nonneg hPSD (ipra_lt_succ m)
  have hAdd := rationalLE_add_nonneg (reflexive (matTrace B₁₁ m)) hDiagNN
  exact rationalLE_of_rationalEq (rationalEq_add_zero_right (matTrace B₁₁ m))
    (rationalEq_of_eq ((add_congr hPrefixEq (.eqRefl (cell B m m))).eqTrans hSucc.eqSymm)) hAdd

/-- **Cleared cofactor / inverse-diagonal bound**:
for symmetric SPD `A` of dimension `succ m` and `i < succ m`,
`det(A) · (A⁻¹)_{i,i} ≤ tr(A)^m`. -/
theorem ratInv_diag_le_trace_pow_div_det_mul (A m i : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots A (succ m))
    (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant A (succ m)) (cell (ratInv A (succ m)) i i))
      (power (matTrace A (succ m)) m) := by
  let P := swapMat (succ m) i m
  let B := metricGram A P (succ m) (succ m)
  let B₁₁ := subMat B zero zero m m
  have hmLt : Γ ⊢[PRAAx] lt m (succ m) := ipra_lt_succ m
  have hAnz := symmetric_positive_nonzero A (succ m) hSym hPos
  have hBsym : Γ ⊢[PRAAx] symmetric B (succ m) := metricGram_symmetric A P (succ m) (succ m) hSym
  have hBpos : Γ ⊢[PRAAx] positivePivots B (succ m) :=
    swapMat_conj_positivePivots A (succ m) i m hi hmLt hSym hPos
  have hBdetEq := swapMat_conj_det A (succ m) i m hi hmLt
  have hBtrEq := swapMat_conj_trace A (succ m) i m hi hmLt
  have hBnz := symmetric_positive_nonzero B (succ m) hBsym hBpos
  have hInvDiag := ratInv_swapMat_conj_at A (succ m) i m hi hmLt hAnz
  have hLast := ratInv_last_diag_eq_det_div B m hBsym hBpos
  have hMulEq : Γ ⊢[PRAAx] rationalEq
      (multiply (determinant A (succ m)) (cell (ratInv A (succ m)) i i))
      (determinant B₁₁ m) := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_symm hBdetEq) (rationalEq_symm hInvDiag)
    have p2 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_refl (determinant B (succ m))) hLast
    have p3 : Γ ⊢[PRAAx] _ := rationalEq_of_eq ((multiply_commutative (determinant B (succ m)) _).eqTrans
      (multiply_divide_cancel (determinant B₁₁ m) (determinant B (succ m)) hBnz))
    exact rationalEq_trans p1 (rationalEq_trans p2 (rationalEq_trans p3 (rationalEq_recode (determinant B₁₁ m))))
  have hm_le : Γ ⊢[PRAAx] le (zero + m) (succ m) :=
    le_congr (ipra_zero_add m).eqSymm (.eqRefl _) (le_of_lt hmLt)
  have hB11_sym := symmetric_principal_subMat hm_le hBsym
  have hB11_pos := positivePivots_principal_subMat B zero m (succ m) hm_le hBsym hBpos
  have hDetB11 := det_le_trace_pow B₁₁ m hB11_sym hB11_pos
  have hB11_trNN := posSemiDef_trace_nonneg (posSemiDef_of_positivePivots B₁₁ m hB11_sym hB11_pos)
  have hTrLe : Γ ⊢[PRAAx] rationalLE (matTrace B₁₁ m) (matTrace A (succ m)) :=
    rationalLE_congr (.eqRefl _) hBtrEq
      (principal_subMat_trace_le B m (posSemiDef_of_positivePivots B (succ m) hBsym hBpos))
  exact rationalLE_of_rationalEq_left (rationalEq_symm hMulEq)
    (transitive hDetB11 (rational_power_monotone hB11_trNN hTrLe m))

/-- **Inverse-diagonal trace/determinant bound**:
for symmetric SPD `A` of dimension `succ m` and `i < succ m`,
`(A⁻¹)_{i,i} ≤ tr(A)^m / det(A)`. -/
theorem ratInv_diag_le_trace_pow_div_det (A m i : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots A (succ m))
    (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] rationalLE (cell (ratInv A (succ m)) i i)
      (divide (power (matTrace A (succ m)) m) (determinant A (succ m))) := by
  have hDetPos := positive_determinant_of_positivePivots A (succ m) hSym hPos
  have hDetNz := positive_nonzero hDetPos
  have hMul := ratInv_diag_le_trace_pow_div_det_mul A m i hSym hPos hi
  have hRHS := rationalEq_symm (rationalEq_trans
    (rationalEq_of_eq ((multiply_commutative (determinant A (succ m)) _).eqTrans
      (multiply_divide_cancel (power (matTrace A (succ m)) m) (determinant A (succ m)) hDetNz)))
    (rationalEq_recode (power (matTrace A (succ m)) m)))
  exact rationalLE_cancel_pos_left hDetPos (rationalLE_of_rationalEq_right hRHS hMul)

private theorem ipra_one_le_succ (m : PTm n) : Γ ⊢[PRAAx] le one (succ m) :=
  le_of_eq_add (d := m) (by
    apply deriveNat
    simp only [one, Q.mk_add, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one]
    ring)

private theorem sum_const_eq_mul_natCode (c m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (sum (var 1) m c) (multiply (natCode m) c) := by
  let c₁ := Syn.shift c
  let P : Fm PTm (n + 1) := rationalEq (sum (var 1) (var 0) c₁) (multiply (natCode (var 0)) c₁)
  have hAll := (PRA.qfInd (Γ := Γ) P trivial
    (by
      simp only [P, c₁, subst_rationalEq, subst_sum, subst_multiply, subst_natCode,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      exact rationalEq_trans (rationalEq_of_eq (sum_zero_eq_scalarZero (var 1) c))
        (rationalEq_symm (rationalEq_of_eq (multiply_zero_left c))))
    (by
      simp only [P, c₁, subst_rationalEq, subst_sum, subst_multiply, subst_natCode,
        PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      let k : PTm (n + 1) := var 0
      let Δ := P :: Γ.map Fm.shift
      have hSucc := RationalFiniteSum.sum_succ (Γ := Δ) (var 1) k c₁
      have hTerm : Δ ⊢[PRAAx] term (var 1) k c₁ ≐ c₁ := by
        simp only [RationalFiniteSum.term, inst2, Syn.subst_var, Matrix.cons_val_one]
        exact .eqRefl _
      have hCodeAdd := natCode_add (Γ := Δ) k one
      have hSuccNat : Δ ⊢[PRAAx] k + one ≐ succ k := ipra_add_one_eq_succ k
      have hCodeSucc : Δ ⊢[PRAAx] rationalEq (add (natCode k) scalarOne) (natCode (succ k)) := by
        have eNat : Δ ⊢[PRAAx] natCode (k + one) ≐ natCode (succ k) := by
          ipra_congr (natCode (var 0) : PTm 1) with [hSuccNat] using [subst_natCode]
        have h1 : Δ ⊢[PRAAx] rationalEq (add (natCode k) scalarOne) (natCode (k + one)) :=
          rationalEq_of_eq hCodeAdd
        exact rationalEq_trans h1 (rationalEq_of_eq eNat)
      have stepL := rationalEq_trans (rationalEq_of_eq (hSucc.eqTrans (add_congr (.eqRefl _) hTerm)))
        (rationalEq_add_congr Prf.hyp0 (rationalEq_refl c₁))
      have hOneC : Δ ⊢[PRAAx] rationalEq c₁ (multiply scalarOne c₁) :=
        rationalEq_symm (rationalEq_trans (rationalEq_of_eq (multiply_one_left c₁)) (rationalEq_recode c₁))
      have hDist : Δ ⊢[PRAAx] multiply (add (natCode k) scalarOne) c₁ ≐
          add (multiply (natCode k) c₁) (multiply scalarOne c₁) :=
        (multiply_commutative (add (natCode k) scalarOne) c₁).eqTrans
          ((multiply_add c₁ (natCode k) scalarOne).eqTrans
            (add_congr (multiply_commutative c₁ (natCode k)) (multiply_commutative c₁ scalarOne)))
      have stepR1 : Δ ⊢[PRAAx] rationalEq (add (multiply (natCode k) c₁) c₁)
          (multiply (add (natCode k) scalarOne) c₁) :=
        rationalEq_trans (rationalEq_add_congr (rationalEq_refl (multiply (natCode k) c₁)) hOneC)
          (rationalEq_of_eq hDist.eqSymm)
      have stepR2 := rationalEq_multiply_congr hCodeSucc (rationalEq_refl c₁)
      exact rationalEq_trans stepL (rationalEq_trans stepR1 stepR2))).allE m
  simpa only [P, c₁, subst_rationalEq, subst_sum, subst_multiply, subst_natCode,
    Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll

/-- **Cleared inverse-trace bound**:
for symmetric SPD `A` of dimension `succ m`,
`det(A) · tr(A⁻¹) ≤ (succ m) · tr(A)^m`. -/
theorem ratInv_trace_le_mul_trace_pow_div_det_mul (A m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots A (succ m)) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (determinant A (succ m)) (matTrace (ratInv A (succ m)) (succ m)))
      (multiply (natCode (succ m)) (power (matTrace A (succ m)) m)) := by
  let d := determinant A (succ m)
  let K := ratInv A (succ m)
  let P := power (matTrace A (succ m)) m
  have hPointwise : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ m)) ⟶
      rationalLE (term diagSumBody (var 0) (Syn.shift (scaleMat d K (succ m) (succ m))))
        (term (var 1) (var 0) (Syn.shift P))) := by
    refine .allI (.impI ?_)
    let i : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let m₁ := Syn.shift m; let d₁ := Syn.shift d
    let K₁ := Syn.shift K; let P₁ := Syn.shift P
    let Δ := lt i (Syn.shift (succ m)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (succ m₁) := by
      simpa only [Δ, m₁, PTm.subst_succ, Syn.shift] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have hSym₁ : Δ ⊢[PRAAx] symmetric A₁ (succ m₁) := by
      simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_succ] using hSym.shift.wk
    have hPos₁ : Δ ⊢[PRAAx] positivePivots A₁ (succ m₁) := by
      simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots, PTm.subst_succ] using hPos.shift.wk
    have hBound := ratInv_diag_le_trace_pow_div_det_mul A₁ m₁ i hSym₁ hPos₁ hi
    have hBound' : Δ ⊢[PRAAx] rationalLE (multiply d₁ (cell K₁ i i)) P₁ := by
      simpa only [d₁, d, K₁, K, P₁, P, A₁, m₁, Syn.shift, subst_determinant, subst_ratInv,
        subst_power, subst_matTrace, PTm.subst_succ] using hBound
    have hL : Δ ⊢[PRAAx] term diagSumBody i (Syn.shift (scaleMat d K (succ m) (succ m))) ≐
        multiply d₁ (cell K₁ i i) := by
      have s1 : Δ ⊢[PRAAx] term diagSumBody i (Syn.shift (scaleMat d K (succ m) (succ m))) ≐
          cell (scaleMat d₁ K₁ (succ m₁) (succ m₁)) i i := by
        rw [RationalFiniteSum.term, inst2_diagSumBody]
        simp only [d₁, d, K₁, K, A₁, m₁, Syn.shift, subst_scaleMat, subst_determinant, subst_ratInv,
          PTm.subst_succ]
        exact .eqRefl _
      exact s1.eqTrans (scaleMat_at d₁ K₁ (succ m₁) (succ m₁) i i hi hi)
    have hR : Δ ⊢[PRAAx] term (var 1) i (Syn.shift P) ≐ P₁ := by
      simp only [RationalFiniteSum.term, inst2, Syn.subst_var, Matrix.cons_val_one]
      exact .eqRefl _
    exact rationalLE_congr hL.eqSymm hR.eqSymm hBound'
  have hSumLe := sum_rationalLE_of_termwise diagSumBody (var 1) (succ m)
    (scaleMat d K (succ m) (succ m)) P hPointwise
  have hTrScale : Γ ⊢[PRAAx] matTrace (scaleMat d K (succ m) (succ m)) (succ m) ≐
      multiply d (matTrace K (succ m)) := matTrace_scale d K (succ m)
  have hSumConst : Γ ⊢[PRAAx] _ := sum_const_eq_mul_natCode P (succ m)
  exact rationalLE_of_rationalEq (rationalEq_of_eq hTrScale) hSumConst hSumLe

/-- **Inverse-trace / determinant bound**:
for symmetric SPD `A` of dimension `succ m`,
`tr(A⁻¹) ≤ ((succ m) · tr(A)^m) / det(A)`. -/
theorem ratInv_trace_le_mul_trace_pow_div_det (A m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots A (succ m)) :
    Γ ⊢[PRAAx] rationalLE (matTrace (ratInv A (succ m)) (succ m))
      (divide (multiply (natCode (succ m)) (power (matTrace A (succ m)) m))
        (determinant A (succ m))) := by
  have hDetPos := positive_determinant_of_positivePivots A (succ m) hSym hPos
  have hDetNz := positive_nonzero hDetPos
  have hMul := ratInv_trace_le_mul_trace_pow_div_det_mul A m hSym hPos
  let num := multiply (natCode (succ m)) (power (matTrace A (succ m)) m)
  have hRHS := rationalEq_symm (rationalEq_trans
    (rationalEq_of_eq ((multiply_commutative (determinant A (succ m)) (divide num (determinant A (succ m)))).eqTrans
      (multiply_divide_cancel num (determinant A (succ m)) hDetNz)))
    (rationalEq_recode num))
  exact rationalLE_cancel_pos_left hDetPos (rationalLE_of_rationalEq_right hRHS hMul)

/-! ## Section 3: Rayleigh Lower Floor, Change-of-Basis Box, and Rational `m`-Variable AM–GM -/

/-- Involution of matrix inverse: `(A⁻¹)⁻¹ = A` whenever `det(A) ≠ 0`. -/
theorem ratInv_ratInv (A m : PTm n) (hNz : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (ratInv (ratInv A m) m) A m m := by
  have hInvNz := RationalPositiveDefiniteInverse.ratInv_nonzero_det A m hNz
  have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (ratInv (ratInv A m) m) m m)
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right (ratInv (ratInv A m) m) m m m (matEq_symm (ratInv_mul_left A m hNz))
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (ratInv (ratInv A m) m) (ratInv A m) A m m m m)
  have p4 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left A m m m (ratInv_mul_left (ratInv A m) m hInvNz))
    (matMul_id_left A m m)
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))

/-- Inverse of a positive scalar multiple of the identity: `(c I)⁻¹ = c⁻¹ I`. -/
theorem ratInv_scaleMat_id (c m : PTm n) (hc : Γ ⊢[PRAAx] positive c) :
    Γ ⊢[PRAAx] matEq (ratInv (scaleMat c (identityMat m) m m) m)
      (scaleMat (reciprocal c) (identityMat m) m m) m m := by
  have hIdSym := symmetric_identityMat (Γ := Γ) m
  have hIdPos := positivePivots_identityMat (Γ := Γ) m
  have hScSym := symmetric_scaleMat c (identityMat m) m hIdSym
  have hScPos := positivePivots_scaleMat c (identityMat m) m hc hIdSym hIdPos
  have hScNz := symmetric_positive_nonzero _ m hScSym hScPos
  have hCnz := positive_nonzero hc
  have hProd : Γ ⊢[PRAAx] matEq
      (matMul (scaleMat c (identityMat m) m m) (scaleMat (reciprocal c) (identityMat m) m m) m m m)
      (identityMat m) m m := by
    have m1 : Γ ⊢[PRAAx] _ := scaleMat_mul_right c (identityMat m) (scaleMat (reciprocal c) (identityMat m) m m) m m m
    have m2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl c)
      (matEq_trans (matMul_id_left (scaleMat (reciprocal c) (identityMat m) m m) m m) (matEq_refl _ m m))
    have m3 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat c (reciprocal c) (identityMat m) m m
    have m4 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_right c hCnz))
      (matEq_refl (identityMat m) m m)
    exact matEq_trans m1 (matEq_trans m2 (matEq_trans m3 (matEq_trans m4 (scaleMat_one (identityMat m) m m))))
  have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (ratInv (scaleMat c (identityMat m) m m) m) m m)
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right (ratInv (scaleMat c (identityMat m) m m) m) m m m (matEq_symm hProd)
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (ratInv (scaleMat c (identityMat m) m m) m)
    (scaleMat c (identityMat m) m m) (scaleMat (reciprocal c) (identityMat m) m m) m m m m)
  have p4 : Γ ⊢[PRAAx] _ := matEq_trans
    (matMul_congr_left (scaleMat (reciprocal c) (identityMat m) m m) m m m (ratInv_mul_left _ m hScNz))
    (matMul_id_left (scaleMat (reciprocal c) (identityMat m) m m) m m)
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))

/-- **Inverse-trace Rayleigh lower floor (`tr(A⁻¹)⁻¹ I ⪯ A`)**:
for symmetric SPD `A` of dimension `m ≥ 1`. -/
theorem rayleigh_lower_inv_trace (A m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] loewnerLe (scaleMat (reciprocal (matTrace (ratInv A m) m)) (identityMat m) m m) A m := by
  have hAnz := symmetric_positive_nonzero A m hSym hPos
  let K := ratInv A m
  let t := matTrace K m
  have hKsym := ratInv_symmetric A m hSym hAnz
  have hKpos := positivePivots_ratInv A m hSym hPos
  have hTpos := posDef_trace_pos hm hKsym hKpos
  have hDom := posDef_le_trace_id hKsym hKpos
  have hInvLe := loewnerLe_ratInv K (scaleMat t (identityMat m) m m) m hKsym
    (symmetric_scaleMat t (identityMat m) m (symmetric_identityMat m)) hKpos hDom
  exact loewnerLe_congr_matEq (ratInv_scaleMat_id t m hTpos) (ratInv_ratInv A m hAnz) hInvLe

/-- **Determinant–trace Rayleigh lower floor (`det(A) / (m · tr(A)^{m-1}) I ⪯ A`)**. -/
theorem rayleigh_lower_det_trace (A m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots A (succ m)) :
    Γ ⊢[PRAAx] loewnerLe
      (scaleMat (divide (determinant A (succ m))
          (multiply (natCode (succ m)) (power (matTrace A (succ m)) m)))
        (identityMat (succ m)) (succ m) (succ m))
      A (succ m) := by
  have hm1 : Γ ⊢[PRAAx] le one (succ m) := ipra_one_le_succ m
  have hAnz := symmetric_positive_nonzero A (succ m) hSym hPos
  have hDetPos := positive_determinant_of_positivePivots A (succ m) hSym hPos
  have hNatPos := positive_natCode_of_pos hm1
  have hTrPos := posDef_trace_pos hm1 hSym hPos
  have hPowPos := positive_power (matTrace A (succ m)) m hTrPos
  let d := determinant A (succ m)
  let D := multiply (natCode (succ m)) (power (matTrace A (succ m)) m)
  let T := matTrace (ratInv A (succ m)) (succ m)
  have hDpos : Γ ⊢[PRAAx] positive D := positive_mul hNatPos hPowPos
  have hDnz := positive_nonzero hDpos
  have hTpos : Γ ⊢[PRAAx] positive T :=
    posDef_trace_pos hm1 (ratInv_symmetric A (succ m) hSym hAnz) (positivePivots_ratInv A (succ m) hSym hPos)
  have hTnz := positive_nonzero hTpos
  have hDTpos : Γ ⊢[PRAAx] positive (multiply D T) := positive_mul hDpos hTpos
  have hMulLe := ratInv_trace_le_mul_trace_pow_div_det_mul A m hSym hPos
  have hL_eq : Γ ⊢[PRAAx] rationalEq (multiply (multiply D T) (divide d D)) (multiply d T) := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_of_eq ((multiply_associative D T (divide d D)).eqTrans
      (multiply_congr (.eqRefl D) (multiply_commutative T (divide d D))))
    have p2 : Γ ⊢[PRAAx] _ := rationalEq_of_eq ((multiply_associative D (divide d D) T).eqSymm.eqTrans
      (multiply_congr ((multiply_commutative D (divide d D)).eqTrans (multiply_divide_cancel d D hDnz)) (.eqRefl T)))
    have p3 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_recode d) (rationalEq_refl T)
    exact rationalEq_trans p1 (rationalEq_trans p2 p3)
  have hR_eq : Γ ⊢[PRAAx] rationalEq (multiply (multiply D T) (reciprocal T)) D := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_of_eq ((multiply_associative D T (reciprocal T)).eqTrans
      ((multiply_congr (.eqRefl D) (multiply_reciprocal_right T hTnz)).eqTrans (multiply_one_right D)))
    exact rationalEq_trans p1 (rationalEq_recode D)
  have hScalarLe : Γ ⊢[PRAAx] rationalLE (divide d D) (reciprocal T) :=
    rationalLE_cancel_pos_left hDTpos (rationalLE_of_rationalEq (rationalEq_symm hL_eq) (rationalEq_symm hR_eq) hMulLe)
  have hScaleLe : Γ ⊢[PRAAx] loewnerLe
      (scaleMat (divide d D) (identityMat (succ m)) (succ m) (succ m))
      (scaleMat (reciprocal T) (identityMat (succ m)) (succ m) (succ m)) (succ m) := by
    unfold loewnerLe
    refine .allI ?_
    let v : PTm (n + 1) := var 0
    let m₁ := Syn.shift (succ m); let cL := Syn.shift (divide d D); let cR := Syn.shift (reciprocal T)
    let Δ := Γ.map Fm.shift
    have hS : Δ ⊢[PRAAx] rationalLE cL cR := by
      simpa only [Δ, cL, cR, Fm.shift, Syn.shift, subst_rationalLE] using hScalarLe.shift
    have hLnn : Δ ⊢[PRAAx] rationalLE scalarZero cL := by
      have hdd : Γ ⊢[PRAAx] positive (divide d D) := positive_mul hDetPos (positive_reciprocal hDpos)
      simpa only [Δ, cL, Fm.shift, Syn.shift, subst_rationalLE, subst_scalarZero] using (positive_nonneg hdd).shift
    have hIdNN : Δ ⊢[PRAAx] rationalLE scalarZero (quadForm (identityMat m₁) v m₁) :=
      posSemiDef_at (posSemiDef_of_positivePivots (identityMat m₁) m₁ (symmetric_identityMat m₁)
        (positivePivots_identityMat m₁)) (v := v)
    have hMul := rationalLE_mul_nonneg hLnn hIdNN hS (reflexive _)
    have q1 : Δ ⊢[PRAAx] _ := quadForm_scaleMat cL (identityMat m₁) v m₁
    have q2 : Δ ⊢[PRAAx] _ := quadForm_scaleMat cR (identityMat m₁) v m₁
    simpa only [m₁, cL, cR, Syn.shift, subst_scaleMat, subst_identityMat, PTm.subst_succ] using
      rationalLE_of_rationalEq (rationalEq_symm q1) (rationalEq_symm q2) hMul
  exact loewnerLe_trans hScaleLe (rayleigh_lower_inv_trace A (succ m) hm1 hSym hPos)

/-- Vector cleared form of the Rayleigh lower floor:
`det(A) · ‖v‖² ≤ (m · tr(A)^{m-1}) · (vᵀ A v)`. -/
theorem rayleigh_lower_det_trace_vec (A v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots A (succ m)) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant A (succ m)) (quadForm (identityMat (succ m)) v (succ m)))
      (multiply (multiply (natCode (succ m)) (power (matTrace A (succ m)) m)) (quadForm A v (succ m))) := by
  have hm1 : Γ ⊢[PRAAx] le one (succ m) := ipra_one_le_succ m
  have hDpos : Γ ⊢[PRAAx] positive (multiply (natCode (succ m)) (power (matTrace A (succ m)) m)) :=
    positive_mul (positive_natCode_of_pos hm1) (positive_power (matTrace A (succ m)) m (posDef_trace_pos hm1 hSym hPos))
  have hDnz := positive_nonzero hDpos
  let d := determinant A (succ m)
  let D := multiply (natCode (succ m)) (power (matTrace A (succ m)) m)
  have hVec := loewnerLe_at (v := v) (rayleigh_lower_det_trace A m hSym hPos)
  have hQ := rationalLE_of_rationalEq_left (quadForm_scaleMat (divide d D) (identityMat (succ m)) v (succ m)) hVec
  have hScaled := rationalLE_mul_pos_left hDpos hQ
  let qv := quadForm (identityMat (succ m)) v (succ m)
  have hLHS : Γ ⊢[PRAAx] rationalEq
      (multiply D (multiply (divide d D) qv))
      (multiply d qv) := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_of_eq ((multiply_associative D (divide d D) qv).eqSymm.eqTrans
      (multiply_congr ((multiply_commutative D (divide d D)).eqTrans (multiply_divide_cancel d D hDnz)) (.eqRefl qv)))
    exact rationalEq_trans p1 (rationalEq_multiply_congr (rationalEq_recode d) (rationalEq_refl qv))
  exact rationalLE_of_rationalEq_left hLHS hScaled

/-- **Two-sided Rayleigh Loewner sandwich (`det(A)/(m·tr(A)^{m-1}) I ⪯ A ⪯ tr(A) I`)**. -/
theorem rayleigh_sandwich_det_trace (A m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots A (succ m)) :
    Γ ⊢[PRAAx]
      loewnerLe
        (scaleMat (divide (determinant A (succ m))
            (multiply (natCode (succ m)) (power (matTrace A (succ m)) m)))
          (identityMat (succ m)) (succ m) (succ m))
        A (succ m) ⋏
      loewnerLe A (scaleMat (matTrace A (succ m)) (identityMat (succ m)) (succ m) (succ m)) (succ m) :=
  .andI (rayleigh_lower_det_trace A m hSym hPos) (posDef_le_trace_id hSym hPos)

/-- Column vector extraction: `k`-th column of an `m × r` matrix `U` as an `m × 1` column matrix. -/
def colVec (U k m : PTm n) : PTm n := subMat U zero k m one
ipra_subst colVec [subst_subMat, subst_zero', subst_one']

private theorem quadForm_congr_vec {H u₁ u₂ m : PTm n} (hu : Γ ⊢[PRAAx] matEq u₁ u₂ m one) :
    Γ ⊢[PRAAx] rationalEq (quadForm H u₁ m) (quadForm H u₂ m) := by
  unfold quadForm bilinearForm
  have hT := transpose_congr_matEq hu
  have hM : Γ ⊢[PRAAx] _ := matMul_congr_matEq (matMul_congr_left H one m m hT) hu
  exact matEq_at hM ipra_zero_lt_one ipra_zero_lt_one

/-- Quadratic form on `colVec U k m` equals the `(k, k)` entry of `metricGram H U m r = Uᵀ H U`. -/
theorem quadForm_colVec_metricGram (H U m r k : PTm n) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] rationalEq (quadForm H (colVec U k m) m) (cell (metricGram H U m r) k k) := by
  have hk1 : Γ ⊢[PRAAx] le (k + one) r := le_congr (ipra_add_one_eq_succ k).eqSymm (.eqRefl r) hk
  have hStdId : Γ ⊢[PRAAx] matEq (stdBasisVec r k) (subMat (identityMat r) zero k r one) r one := by
    refine matEq_intro _ _ r one ?_
    let r₂ := Syn.shift (Syn.shift r); let k₂ := Syn.shift (Syn.shift k)
    let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
    let Δ := lt j one :: lt i r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hj0 : Δ ⊢[PRAAx] j ≐ zero := ipra_lt_one_eq_zero Prf.hyp0
    have hk₂ : Δ ⊢[PRAAx] lt k₂ r₂ := by
      simpa only [Δ, k₂, r₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
        hk.shift.shift.wk.wk
    have hSub : Δ ⊢[PRAAx] _ := subMat_at (identityMat r₂) zero k₂ r₂ one i j Prf.hyp1 Prf.hyp0
    have hiZ : Δ ⊢[PRAAx] lt (zero + i) r₂ := lt_congr (ipra_zero_add i).eqSymm (.eqRefl r₂) Prf.hyp1
    have hkj : Δ ⊢[PRAAx] lt (k₂ + j) r₂ :=
      lt_congr ((congrAdd (.eqRefl k₂) hj0).eqTrans (ipra_add_zero k₂)).eqSymm (.eqRefl r₂) hk₂
    have hId : Δ ⊢[PRAAx] _ := identityMat_at r₂ (zero + i) (k₂ + j) hiZ hkj
    have hCond : Δ ⊢[PRAAx] _ := RationalMatrixAlgebra.condVal_congr
      (RationalMatrixAlgebra.isEq_congr (ipra_zero_add i)
        ((congrAdd (.eqRefl k₂) hj0).eqTrans (ipra_add_zero k₂)))
      (.eqRefl scalarOne) (.eqRefl scalarZero)
    have hBase : Δ ⊢[PRAAx] _ := (RationalPositiveDefiniteInverse.stdBasisVec_at r₂ k₂ i Prf.hyp1).eqTrans hCond.eqSymm
    have hFinal : Δ ⊢[PRAAx] _ := (cell_congr (.eqRefl (stdBasisVec r₂ k₂)) (.eqRefl i) hj0).eqTrans
      (hBase.eqTrans (hSub.eqTrans hId).eqSymm)
    simpa only [Δ, r₂, k₂, i, j, Syn.shift, subst_stdBasisVec, subst_subMat, subst_identityMat,
      subst_zero', subst_one'] using rationalEq_of_eq hFinal
  have hColEq : Γ ⊢[PRAAx] matEq (matMul U (stdBasisVec r k) m r one) (colVec U k m) m one :=
    matEq_trans (matMul_congr_right U m r one hStdId)
      (matEq_trans (matMul_subMat_cols U (identityMat r) m r k one r hk1)
        (matEq_subMat (le_congr (ipra_zero_add m).eqSymm (.eqRefl m) (le_refl m)) hk1 (matMul_id_right U m r)))
  exact rationalEq_trans (quadForm_congr_vec (matEq_symm hColEq))
    (rationalEq_trans (rationalEq_symm (quadForm_metricGram H U (stdBasisVec r k) m r))
      (quadForm_stdBasisVec (metricGram H U m r) r k hk))

/-- Change-of-basis column norm bound via `tr(H⁻¹)`:
`‖col_k U‖² ≤ tr(H⁻¹) · (Uᵀ H U)_{k,k}`. -/
theorem changeOfBasis_col_norm_le_inv_trace (H U m r k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] lt k r)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] rationalLE (quadForm (identityMat m) (colVec U k m) m)
      (multiply (matTrace (ratInv H m) m) (cell (metricGram H U m r) k k)) := by
  have hAnz := symmetric_positive_nonzero H m hSym hPos
  let T := matTrace (ratInv H m) m
  have hTpos := posDef_trace_pos hm (ratInv_symmetric H m hSym hAnz) (positivePivots_ratInv H m hSym hPos)
  have hTnz := positive_nonzero hTpos
  have hLoew := loewnerLe_at (v := colVec U k m) (rayleigh_lower_inv_trace H m hm hSym hPos)
  have hQ := rationalLE_of_rationalEq
    (quadForm_scaleMat (reciprocal T) (identityMat m) (colVec U k m) m)
    (quadForm_colVec_metricGram H U m r k hk) hLoew
  have hScaled := rationalLE_mul_pos_left hTpos hQ
  let qv := quadForm (identityMat m) (colVec U k m) m
  have hLHS : Γ ⊢[PRAAx] rationalEq
      (multiply T (multiply (reciprocal T) qv))
      qv := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_of_eq ((multiply_associative T (reciprocal T) qv).eqSymm.eqTrans
      ((multiply_congr (multiply_reciprocal_right T hTnz) (.eqRefl qv)).eqTrans (multiply_one_left qv)))
    exact rationalEq_trans p1 (rationalEq_recode qv)
  exact rationalLE_of_rationalEq_left hLHS hScaled

/-- Change-of-basis column norm bound via `det(H)` and `tr(H)`:
`det(H) · ‖col_k U‖² ≤ ((succ m) · tr(H)^m) · (Uᵀ H U)_{k,k}`. -/
theorem changeOfBasis_col_norm_le_det_trace (H U m r k : PTm n) (hk : Γ ⊢[PRAAx] lt k r)
    (hSym : Γ ⊢[PRAAx] symmetric H (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots H (succ m)) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (determinant H (succ m)) (quadForm (identityMat (succ m)) (colVec U k (succ m)) (succ m)))
      (multiply (multiply (natCode (succ m)) (power (matTrace H (succ m)) m))
        (cell (metricGram H U (succ m) r) k k)) :=
  rationalLE_of_rationalEq_right
    (rationalEq_multiply_congr (rationalEq_refl _) (quadForm_colVec_metricGram H U (succ m) r k hk))
    (rayleigh_lower_det_trace_vec H (colVec U k (succ m)) m hSym hPos)

/-- Change-of-basis entry square bound via `(H⁻¹)_{i,i}`:
`U_{i,k}² ≤ (Uᵀ H U)_{k,k} · (H⁻¹)_{i,i}`. -/
theorem changeOfBasis_entry_sq_le_inv_diag (H U m r i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k r)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] rationalLE (multiply (cell U i k) (cell U i k))
      (multiply (cell (metricGram H U m r) k k) (cell (ratInv H m) i i)) := by
  have hBox := short_vector_coord_box_bound H (colVec U k m) m i hSym hPos hi
  have hCell : Γ ⊢[PRAAx] cell (colVec U k m) i zero ≐ cell U i k :=
    (subMat_at U zero k m one i zero hi ipra_zero_lt_one).eqTrans
      (cell_congr (.eqRefl U) (ipra_zero_add i) (ipra_add_zero k))
  exact rationalLE_of_rationalEq
    (rationalEq_of_eq (multiply_congr hCell hCell))
    (rationalEq_multiply_congr (quadForm_colVec_metricGram H U m r k hk) (rationalEq_refl _))
    hBox

/-- Change-of-basis entry square bound via `det(H)` and `tr(H)`:
`det(H) · U_{i,k}² ≤ tr(H)^m · (Uᵀ H U)_{k,k}`. -/
theorem changeOfBasis_entry_sq_le_det_trace (H U m r i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ m)) (hk : Γ ⊢[PRAAx] lt k r)
    (hSym : Γ ⊢[PRAAx] symmetric H (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots H (succ m)) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (determinant H (succ m)) (multiply (cell U i k) (cell U i k)))
      (multiply (power (matTrace H (succ m)) m) (cell (metricGram H U (succ m) r) k k)) := by
  have hDetPos := positive_determinant_of_positivePivots H (succ m) hSym hPos
  have hBox := changeOfBasis_entry_sq_le_inv_diag H U (succ m) r i k hi hk hSym hPos
  have hGramNN := posSemiDef_diag_nonneg
    (posSemiDef_metricGram H U (succ m) r (posSemiDef_of_positivePivots H (succ m) hSym hPos)) hk
  have hInvBound := ratInv_diag_le_trace_pow_div_det_mul H m i hSym hPos hi
  have hS1 := rationalLE_mul_pos_left hDetPos hBox
  have hS2 : Γ ⊢[PRAAx] rationalLE
      (multiply (determinant H (succ m))
        (multiply (cell (metricGram H U (succ m) r) k k) (cell (ratInv H (succ m)) i i)))
      (multiply (cell (metricGram H U (succ m) r) k k)
        (multiply (determinant H (succ m)) (cell (ratInv H (succ m)) i i))) :=
    eq_le (rationalEq_of_eq ((multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))))
  have hInvDiagNN : Γ ⊢[PRAAx] rationalLE scalarZero
      (multiply (determinant H (succ m)) (cell (ratInv H (succ m)) i i)) :=
    product_nonnegative _ _ (positive_nonneg hDetPos)
      (posSemiDef_diag_nonneg (posSemiDef_of_positivePivots (ratInv H (succ m)) (succ m)
        (ratInv_symmetric H (succ m) hSym (positive_nonzero hDetPos))
        (positivePivots_ratInv H (succ m) hSym hPos)) hi)
  have hS3 := rationalLE_mul_nonneg hGramNN hInvDiagNN (reflexive _) hInvBound
  have hComm : Γ ⊢[PRAAx] multiply (cell (metricGram H U (succ m) r) k k) (power (matTrace H (succ m)) m) ≐
      multiply (power (matTrace H (succ m)) m) (cell (metricGram H U (succ m) r) k k) :=
    multiply_commutative _ _
  exact transitive hS1 (transitive hS2 (rationalLE_congr (.eqRefl _) hComm hS3))

/-- Change-of-basis Frobenius norm bound:
`det(H) · tr(Uᵀ U) ≤ ((succ m) · tr(H)^m) · tr(Uᵀ H U)`. -/
theorem changeOfBasis_frobenius_le_det_trace (H U m r : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots H (succ m)) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (determinant H (succ m)) (matTrace (metricGram (identityMat (succ m)) U (succ m) r) r))
      (multiply (multiply (natCode (succ m)) (power (matTrace H (succ m)) m))
        (matTrace (metricGram H U (succ m) r) r)) := by
  let d := determinant H (succ m)
  let D := multiply (natCode (succ m)) (power (matTrace H (succ m)) m)
  let c := divide d D
  have hm1 : Γ ⊢[PRAAx] le one (succ m) := ipra_one_le_succ m
  have hDpos : Γ ⊢[PRAAx] positive D :=
    positive_mul (positive_natCode_of_pos hm1) (positive_power (matTrace H (succ m)) m (posDef_trace_pos hm1 hSym hPos))
  have hDnz := positive_nonzero hDpos
  have hLoew := loewnerLe_metricGram (scaleMat c (identityMat (succ m)) (succ m) (succ m))
    H U (succ m) r (rayleigh_lower_det_trace H m hSym hPos)
  have hDiffPSD := (loewnerLe_iff_posSemiDef_matSub _ _ r).iffMp hLoew
  have hTrDiffNN := posSemiDef_trace_nonneg hDiffPSD
  let t1 := matTrace (metricGram (scaleMat c (identityMat (succ m)) (succ m) (succ m)) U (succ m) r) r
  let t2 := matTrace (metricGram H U (succ m) r) r
  have hSubNN : Γ ⊢[PRAAx] rationalLE scalarZero (subtract t2 t1) :=
    rationalLE_of_rationalEq_right (rationalEq_of_eq (matTrace_sub _ _ r)) hTrDiffNN
  have hTrLe : Γ ⊢[PRAAx] rationalLE t1 t2 := by
    have hAdd := rationalLE_add_nonneg hSubNN (reflexive t1)
    exact rationalLE_of_rationalEq (rationalEq_add_zero_left t1)
      (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel t2 t1)) (rationalEq_recode t2)) hAdd
  have hGramScale : Γ ⊢[PRAAx] matEq
      (metricGram (scaleMat c (identityMat (succ m)) (succ m) (succ m)) U (succ m) r)
      (scaleMat c (metricGram (identityMat (succ m)) U (succ m) r) r r) r r := by
    unfold metricGram
    exact matEq_trans
      (matMul_congr_left U r (succ m) r
        (scaleMat_mul_left c (transpose U (succ m) r) (identityMat (succ m)) r (succ m) (succ m)))
      (scaleMat_mul_right c (matMul (transpose U (succ m) r) (identityMat (succ m)) r (succ m) (succ m))
        U r (succ m) r)
  have hScaled := rationalLE_mul_pos_left hDpos
    (rationalLE_congr ((matTrace_congr_matEq hGramScale).eqTrans (matTrace_scale c _ r)) (.eqRefl _) hTrLe)
  let trU := matTrace (metricGram (identityMat (succ m)) U (succ m) r) r
  have hLHS : Γ ⊢[PRAAx] rationalEq
      (multiply D (multiply c trU))
      (multiply d trU) := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_of_eq ((multiply_associative D c trU).eqSymm.eqTrans
      (multiply_congr ((multiply_commutative D c).eqTrans (multiply_divide_cancel d D hDnz)) (.eqRefl trU)))
    exact rationalEq_trans p1 (rationalEq_multiply_congr (rationalEq_recode d) (rationalEq_refl trU))
  exact rationalLE_of_rationalEq_left hLHS hScaled

private theorem subst_pw {k l : ℕ} (σ : Fin k → PTm l) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw, subst_ap2]

private theorem pw_pos {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (k : PTm n) :
    Γ ⊢[PRAAx] le one (pw d k) := by
  let d₁ := Syn.shift d
  let P : Fm PTm (n + 1) := le one (pw d₁ (var 0))
  have hAll := (PRA.qfInd (Γ := Γ) P trivial
    (by
      simp only [P, d₁, subst_le, subst_one', subst_pw, PTm.subst_zero, Syn.subst_var,
        Syn.inst_zero, subst_inst_shift]
      exact le_congr (.eqRefl one) (pw_zero d).eqSymm (le_refl one))
    (by
      simp only [P, d₁, subst_le, subst_one', subst_pw, PTm.subst_zero, PTm.subst_succ,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      let j : PTm (n + 1) := var 0
      let Δ := P :: Γ.map Fm.shift
      have hd₁ : Δ ⊢[PRAAx] le one d₁ := by
        simpa only [Δ, d₁, Fm.shift, Syn.shift, subst_le, subst_one', PTm.subst_zero] using hd.shift.wk
      exact le_congr (.eqRefl one) (pw_succ d₁ j).eqSymm (positive_product Prf.hyp0 hd₁))).allE k
  simpa only [P, d₁, subst_le, subst_one', subst_pw, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    subst_inst_shift] using hAll

private theorem represents_scale {q d s : PTm n} {u : ZT n} (h : Γ ⊢[PRAAx] represents q u d) :
    Γ ⊢[PRAAx] represents q (u * ZT.ofNat s) (d * s) := by
  apply ZT.derive
  have e := ZT.toZ_eq h
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e ⊢
  linear_combination Groth.ι (Q.mk Γ s) * e

private theorem represents_congr_nat {q q' a a' d d' : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ q') (ha : Γ ⊢[PRAAx] a ≐ a') (hd : Γ ⊢[PRAAx] d ≐ d')
    (h : Γ ⊢[PRAAx] represents q (ZT.ofNat a) d) :
    Γ ⊢[PRAAx] represents q' (ZT.ofNat a') d' := by
  have hp : Γ ⊢[PRAAx] (numeratorOf q).pos ≐ (numeratorOf q').pos := by
    ipra_congr ((numeratorOf (var 0)).pos : PTm 1) with [hq] using [subst_numeratorOf]
  have hn : Γ ⊢[PRAAx] (numeratorOf q).neg ≐ (numeratorOf q').neg := by
    ipra_congr ((numeratorOf (var 0)).neg : PTm 1) with [hq] using [subst_numeratorOf]
  have hden : Γ ⊢[PRAAx] denominatorOf q ≐ denominatorOf q' := by
    ipra_congr (denominatorOf (var 0) : PTm 1) with [hq] using [subst_denominatorOf]
  apply ZT.derive
  have e := ZT.toZ_eq h
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e ⊢
  simp only [ZT.toZ] at e ⊢
  rw [← natEq hp, ← natEq hn, ← natEq hden, ← natEq ha, ← natEq hd]
  exact e

private theorem represents_mul_toNat {q u v d : PTm n}
    (h : Γ ⊢[PRAAx] represents q (ZT.ofNat u * ZT.ofNat v) d) :
    Γ ⊢[PRAAx] represents q (ZT.ofNat (u * v)) d := by
  apply ZT.derive
  have e := ZT.toZ_eq h
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e ⊢
  exact e

private theorem represents_add_toNat {q a b s t d : PTm n}
    (h : Γ ⊢[PRAAx] represents q (ZT.ofNat a * ZT.ofNat s + ZT.ofNat b * ZT.ofNat t) d) :
    Γ ⊢[PRAAx] represents q (ZT.ofNat (a * s + b * t)) d := by
  apply ZT.derive
  have e := ZT.toZ_eq h
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul] at e ⊢
  exact e

private theorem represents_power {q a d k : PTm n}
    (h : Γ ⊢[PRAAx] represents q (ZT.ofNat a) d) :
    Γ ⊢[PRAAx] represents (power q k) (ZT.ofNat (pw a k)) (pw d k) := by
  let q₁ := Syn.shift q; let a₁ := Syn.shift a; let d₁ := Syn.shift d
  let P : Fm PTm (n + 1) := represents (power q₁ (var 0)) (ZT.ofNat (pw a₁ (var 0))) (pw d₁ (var 0))
  have hAll := (PRA.qfInd (Γ := Γ) P trivial
    (by
      simp only [P, q₁, a₁, d₁, subst_represents, subst_power, ZT.subst_ofNat, subst_pw,
        PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      exact represents_congr_nat (power_zero q).eqSymm (pw_zero a).eqSymm (pw_zero d).eqSymm
        (natCode_represents one))
    (by
      simp only [P, q₁, a₁, d₁, subst_represents, subst_power, ZT.subst_ofNat, subst_pw,
        PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      let j : PTm (n + 1) := var 0
      let Δ := P :: Γ.map Fm.shift
      have h₁ : Δ ⊢[PRAAx] represents q₁ (ZT.ofNat a₁) d₁ := by
        simpa only [Δ, q₁, a₁, d₁, Fm.shift, Syn.shift, subst_represents, ZT.subst_ofNat] using h.shift.wk
      have hM := represents_multiply (power q₁ j) q₁ (ZT.ofNat (pw a₁ j)) (ZT.ofNat a₁) (pw d₁ j) d₁
        Prf.hyp0 h₁
      exact represents_congr_nat (power_succ q₁ j).eqSymm (pw_succ a₁ j).eqSymm (pw_succ d₁ j).eqSymm
        (represents_mul_toNat hM))).allE k
  simpa only [P, q₁, a₁, d₁, subst_represents, subst_power, ZT.subst_ofNat, subst_pw,
    Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll

/-- **One-step rational weighted AM–GM (`(n₀+2)^{n₀+2} X^{n₀+1} v ≤ (n₀+1)^{n₀+1} (X + v)^{n₀+2}`)**
lifted from `WeightedAMGM.one_step`. -/
theorem rational_amgm_one_step (n₀ X v : PTm n)
    (hX : Γ ⊢[PRAAx] rationalLE scalarZero X) (hv : Γ ⊢[PRAAx] rationalLE scalarZero v) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (multiply (power (natCode (succ (succ n₀))) (succ (succ n₀))) (power X (succ n₀))) v)
      (multiply (power (natCode (succ n₀)) (succ n₀)) (power (add X v) (succ (succ n₀)))) := by
  let k := succ n₀
  let m := succ k
  let a0 := monus (numeratorOf X).pos (numeratorOf X).neg
  let dX := denominatorOf X
  let b0 := monus (numeratorOf v).pos (numeratorOf v).neg
  let dv := denominatorOf v
  let D := dX * dv
  let a := a0 * dv
  let b := b0 * dX
  have hdX : Γ ⊢[PRAAx] le one dX := denominator_positive X
  have hdv : Γ ⊢[PRAAx] le one dv := denominator_positive v
  have hD : Γ ⊢[PRAAx] le one D := positive_product hdX hdv
  have hDm : Γ ⊢[PRAAx] le one (pw D m) := pw_pos hD m
  have hXa : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D :=
    represents_mul_toNat (represents_scale (s := dv) (nonneg_part_represents hX))
  have hvb : Γ ⊢[PRAAx] represents v (ZT.ofNat b) D :=
    represents_congr_nat (.eqRefl v) (.eqRefl b) (LeanProofs.IPRA.mul_comm dv dX)
      (represents_mul_toNat (represents_scale (s := dX) (nonneg_part_represents hv)))
  have hAdd : Γ ⊢[PRAAx] represents (add X v) (ZT.ofNat (a + b)) D :=
    represents_add_toNat (represents_add X v (ZT.ofNat a0) (ZT.ofNat b0) dX dv
      (nonneg_part_represents hX) (nonneg_part_represents hv))
  have hPowX := represents_power hXa (k := k)
  have hPowAdd := represents_power hAdd (k := m)
  have hPowM : Γ ⊢[PRAAx] _ := represents_power (natCode_represents m) (k := m)
  have hPowK : Γ ⊢[PRAAx] _ := represents_power (natCode_represents k) (k := k)
  have hLHS_raw := represents_multiply _ v (ZT.ofNat (pw m m * pw a k)) (ZT.ofNat b) (pw one m * pw D k) D
    (represents_mul_toNat (represents_multiply _ _ (ZT.ofNat (pw m m)) (ZT.ofNat (pw a k)) (pw one m) (pw D k)
      hPowM hPowX)) hvb
  have hRHS_raw := represents_multiply _ _ (ZT.ofNat (pw k k)) (ZT.ofNat (pw (a + b) m)) (pw one k) (pw D m)
    hPowK hPowAdd
  have hDenL : Γ ⊢[PRAAx] (pw one m * pw D k) * D ≐ pw D m := by
    have h1 : Γ ⊢[PRAAx] _ := congrMul (congrMul (LeanProofs.IPRA.pw_base_one m) (.eqRefl (pw D k))) (.eqRefl D)
    have h2 : Γ ⊢[PRAAx] _ := congrMul (one_mul (pw D k)) (.eqRefl D)
    exact h1.eqTrans (h2.eqTrans (pw_succ D k).eqSymm)
  have hDenR : Γ ⊢[PRAAx] pw one k * pw D m ≐ pw D m :=
    (congrMul (LeanProofs.IPRA.pw_base_one k) (.eqRefl (pw D m))).eqTrans (one_mul (pw D m))
  have hLHS_rep := represents_congr_nat (.eqRefl _) (LeanProofs.IPRA.mul_assoc (pw m m) (pw a k) b) hDenL
    (represents_mul_toNat hLHS_raw)
  have hRHS_rep := represents_congr_nat (.eqRefl _) (.eqRefl _) hDenR (represents_mul_toNat hRHS_raw)
  have hNat : Γ ⊢[PRAAx] le (pw m m * (pw a k * b)) (pw k k * pw (a + b) m) :=
    one_step (n₀ := n₀) (X := a) (v := b)
  have hGap := natEq (eq_add_of_le hNat)
  have hZ : Γ ⊢[PRAAx] zle (ZT.ofNat (pw m m * (pw a k * b)) * ZT.ofNat (pw D m))
      (ZT.ofNat (pw k k * pw (a + b) m) * ZT.ofNat (pw D m)) := by
    apply zle_of_toZ (monus (pw k k * pw (a + b) m) (pw m m * (pw a k * b)) * pw D m)
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at hGap
    rw [hGap]
    ring
  exact order_of_representations _ _ _ _ (pw D m) (pw D m) hLHS_rep hRHS_rep hDm hDm hZ

private theorem positive_natCode_pow (m : PTm n) :
    Γ ⊢[PRAAx] positive (power (natCode m) m) := by
  refine .orE (lt_or_le zero m) ?_ ?_
  · exact positive_power (natCode m) m (positive_natCode_of_pos Prf.hyp0)
  · have hm0 : (le m zero :: Γ) ⊢[PRAAx] m ≐ zero := le_antisymm Prf.hyp0 (zero_le m)
    have hP0 : (le m zero :: Γ) ⊢[PRAAx] rationalEq (power (natCode m) m) scalarOne :=
      rationalEq_of_eq ((power_congr_term (.eqRefl (natCode m)) hm0).eqTrans (power_zero (natCode m)))
    exact positive_of_rationalEq scalar_one_positive (rationalEq_symm hP0)

private theorem ipra_sum_congr (f : PTm 2) {N N' x x' : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ N') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] sum f N x ≐ sum f N' x' := by
  ipra_congr (sum f (var 0) (var 1) : PTm 2) with [hN, hx] using [subst_sum]

private theorem ipra_succ_monus_one {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] succ (monus k one) ≐ k := by
  have hd := eq_add_of_le hk
  have h1 : Γ ⊢[PRAAx] one + monus k one ≐ succ (monus k one) := by
    apply deriveNat
    simp only [one, Q.mk_add, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one]
    ring
  exact h1.eqSymm.eqTrans hd.eqSymm

private theorem subst_nonnegativeRows {k l : ℕ} (σ : Fin k → PTm l) (f : PTm 2) (N x : PTm k) :
    (nonnegativeRows f N x).subst σ = nonnegativeRows f (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [nonnegativeRows, RationalConvexSecants.nonnegative, Fm.subst_all, Fm.subst_imp,
    subst_lt, subst_rationalLE, subst_natCode, PTm.subst_zero, subst_inst2,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst]

private theorem nonnegativeRows_prefix {f : PTm 2} {k m x : PTm n}
    (hk : Γ ⊢[PRAAx] le k m) (hNN : Γ ⊢[PRAAx] nonnegativeRows f m x) :
    Γ ⊢[PRAAx] nonnegativeRows f k x := by
  unfold nonnegativeRows
  refine .allI (.impI ?_)
  let j : PTm (n + 1) := var 0
  let Δ := lt j (Syn.shift k) :: Γ.map Fm.shift
  have hk₁ : Δ ⊢[PRAAx] le (Syn.shift k) (Syn.shift m) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_le] using hk.shift.wk
  have hjM : Δ ⊢[PRAAx] lt j (Syn.shift m) := lt_of_lt_of_le Prf.hyp0 hk₁
  have hNN₁ : Δ ⊢[PRAAx] nonnegativeRows f (Syn.shift m) (Syn.shift x) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_nonnegativeRows] using hNN.shift.wk
  have hall := hNN₁.allE j
  simp only [Fm.subst_imp, subst_lt, RationalFiniteSum.term, RationalConvexSecants.nonnegative,
    subst_rationalLE, subst_natCode, PTm.subst_zero, subst_inst2, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hall ⊢
  exact hall.impE hjM

private theorem ratProd_nonneg (f : PTm 2) (k x : PTm n)
    (hNN : Γ ⊢[PRAAx] nonnegativeRows f k x) :
    Γ ⊢[PRAAx] rationalLE scalarZero (ratProd f k x) := by
  let f₁ := f; let k₁ := Syn.shift k; let x₁ := Syn.shift x
  let P : Fm PTm (n + 1) := le (var 0) k₁ ⟶ rationalLE scalarZero (ratProd f₁ (var 0) x₁)
  have hAll := (PRA.qfInd (Γ := Γ) P ⟨trivial, trivial⟩
    (by
      simp only [P, k₁, x₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
        subst_ratProd, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      exact rationalLE_of_rationalEq_right (rationalEq_of_eq (ratProd_zero f x).eqSymm)
        (positive_nonneg scalar_one_positive))
    (by
      simp only [P, k₁, x₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
        subst_ratProd, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let j : PTm (n + 1) := var 0
      let Δ := le (succ j) k₁ :: P :: Γ.map Fm.shift
      have hj : Δ ⊢[PRAAx] lt j k₁ := Prf.hyp0
      have ih := Prf.hyp1.impE (le_of_lt hj)
      have hNN₁ : Δ ⊢[PRAAx] nonnegativeRows f k₁ x₁ := by
        simpa only [Δ, k₁, x₁, Fm.shift, Syn.shift, subst_nonnegativeRows] using hNN.shift.wk.wk
      have hall := hNN₁.allE j
      simp only [Fm.subst_imp, subst_lt, RationalFiniteSum.term, RationalConvexSecants.nonnegative,
        subst_rationalLE, subst_natCode, PTm.subst_zero, subst_inst2, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] at hall
      have hTermNN : Δ ⊢[PRAAx] rationalLE scalarZero (inst2 f j x₁) := hall.impE hj
      exact rationalLE_of_rationalEq_right (rationalEq_of_eq (ratProd_succ f j x₁).eqSymm)
        (product_nonnegative _ _ ih hTermNN))).allE k
  have hAll' : Γ ⊢[PRAAx] le k k ⟶ rationalLE scalarZero (ratProd f k x) := by
    simpa only [P, k₁, x₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_scalarZero,
      subst_ratProd, Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll
  exact hAll'.impE (le_refl (Γ := Γ) k)

/-- **Rational `m`-variable AM–GM (`m^m · ∏ f_i ≤ (∑ f_i)^m`)**:
for any `nonnegativeRows f m x`. -/
theorem rational_amgm_list (f : PTm 2) (m x : PTm n)
    (hNN : Γ ⊢[PRAAx] nonnegativeRows f m x) :
    Γ ⊢[PRAAx] rationalLE (multiply (power (natCode m) m) (ratProd f m x)) (power (sum f m x) m) := by
  let m₁ := Syn.shift m; let x₁ := Syn.shift x
  let P : Fm PTm (n + 1) := le (var 0) m₁ ⟶
    rationalLE (multiply (power (natCode (var 0)) (var 0)) (ratProd f (var 0) x₁))
      (power (sum f (var 0) x₁) (var 0))
  have hInd : Γ ⊢[PRAAx] P.all := PRA.qfInd (Γ := Γ) P ⟨trivial, trivial⟩
    (by
      simp only [P, m₁, x₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_multiply, subst_power,
        subst_natCode, subst_ratProd, subst_sum, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      refine .impI ?_
      have hL : (le zero m :: Γ) ⊢[PRAAx] _ := rationalEq_trans (rationalEq_multiply_congr
        (rationalEq_of_eq (power_zero (natCode zero))) (rationalEq_of_eq (ratProd_zero f x)))
        (rationalEq_mul_one_left scalarOne)
      have hR : (le zero m :: Γ) ⊢[PRAAx] _ := rationalEq_of_eq (power_zero (sum f zero x))
      exact rationalLE_of_rationalEq (rationalEq_symm hL) (rationalEq_symm hR) (reflexive scalarOne))
    (by
      simp only [P, m₁, x₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_multiply, subst_power,
        subst_natCode, subst_ratProd, subst_sum, PTm.subst_succ, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let Δ := le (succ k) m₁ :: P :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
      have hk_le : Δ ⊢[PRAAx] le k m₁ := le_of_lt hk
      have hNN₁ : Δ ⊢[PRAAx] nonnegativeRows f m₁ x₁ := by
        simpa only [Δ, m₁, x₁, Fm.shift, Syn.shift, subst_nonnegativeRows] using hNN.shift.wk.wk
      have hNNk := nonnegativeRows_prefix hk_le hNN₁
      have hv : Δ ⊢[PRAAx] rationalLE scalarZero (term f k x₁) := by
        have hall := hNN₁.allE k
        simp only [Fm.subst_imp, subst_lt, RationalFiniteSum.term, RationalConvexSecants.nonnegative,
          subst_rationalLE, subst_natCode, PTm.subst_zero, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift] at hall
        exact hall.impE hk
      have hSnn : Δ ⊢[PRAAx] rationalLE scalarZero (sum f k x₁) := sum_nonnegative f k x₁ hNNk
      refine .orE (lt_or_le zero k) ?_ ?_
      · let n₀ := monus k one
        have hSuccN0 : (lt zero k :: Δ) ⊢[PRAAx] succ n₀ ≐ k := ipra_succ_monus_one Prf.hyp0
        have hSSuccN0 : (lt zero k :: Δ) ⊢[PRAAx] succ (succ n₀) ≐ succ k := congrSucc hSuccN0
        have hIH : (lt zero k :: Δ) ⊢[PRAAx] rationalLE
            (multiply (power (natCode k) k) (ratProd f k x₁)) (power (sum f k x₁) k) :=
          Prf.hyp1.wk.impE hk_le.wk
        have hStep0 : (lt zero k :: Δ) ⊢[PRAAx] _ := rational_amgm_one_step n₀ (sum f k x₁) (term f k x₁) hSnn.wk hv.wk
        have hNatCodeK : (lt zero k :: Δ) ⊢[PRAAx] natCode (succ n₀) ≐ natCode k := by
          ipra_congr (natCode (var 0) : PTm 1) with [hSuccN0] using [subst_natCode]
        have hNatCodeSK : (lt zero k :: Δ) ⊢[PRAAx] natCode (succ (succ n₀)) ≐ natCode (succ k) := by
          ipra_congr (natCode (var 0) : PTm 1) with [hSSuccN0] using [subst_natCode]
        have hStep : (lt zero k :: Δ) ⊢[PRAAx] rationalLE
            (multiply (multiply (power (natCode (succ k)) (succ k)) (power (sum f k x₁) k)) (term f k x₁))
            (multiply (power (natCode k) k) (power (add (sum f k x₁) (term f k x₁)) (succ k))) :=
          rationalLE_congr
            (multiply_congr (multiply_congr (power_congr_term hNatCodeSK hSSuccN0) (power_congr_term (.eqRefl _) hSuccN0)) (.eqRefl _))
            (multiply_congr (power_congr_term hNatCodeK hSuccN0) (power_congr_term (.eqRefl _) hSSuccN0))
            hStep0
        have hMpowNN : (lt zero k :: Δ) ⊢[PRAAx] _ := rational_power_nonneg
          (rationalLE_zero_of_nonneg_num (natCode_nonnegative (succ k))) (succ k)
        have hScaleNN : (lt zero k :: Δ) ⊢[PRAAx] rationalLE scalarZero
            (multiply (power (natCode (succ k)) (succ k)) (term f k x₁)) :=
          product_nonnegative _ _ hMpowNN hv.wk
        have hScaledIH := rationalLE_mul_nonneg hScaleNN
          (product_nonnegative _ _ (positive_nonneg (positive_natCode_pow k)) (ratProd_nonneg f k x₁ hNNk).wk)
          (reflexive _) hIH
        have hL_eq : (lt zero k :: Δ) ⊢[PRAAx] rationalEq
            (multiply (multiply (power (natCode (succ k)) (succ k)) (term f k x₁))
              (multiply (power (natCode k) k) (ratProd f k x₁)))
            (multiply (power (natCode k) k)
              (multiply (power (natCode (succ k)) (succ k)) (multiply (ratProd f k x₁) (term f k x₁)))) := by
          have p1 : (lt zero k :: Δ) ⊢[PRAAx] _ :=
            (multiply_commutative (multiply (power (natCode (succ k)) (succ k)) (term f k x₁))
              (multiply (power (natCode k) k) (ratProd f k x₁))).eqTrans
              (multiply_associative (power (natCode k) k) (ratProd f k x₁) _)
          have p2 : (lt zero k :: Δ) ⊢[PRAAx] _ :=
            multiply_congr (.eqRefl (power (natCode k) k))
              (((multiply_commutative (ratProd f k x₁) (multiply (power (natCode (succ k)) (succ k)) (term f k x₁))).eqTrans
                (multiply_associative (power (natCode (succ k)) (succ k)) (term f k x₁) (ratProd f k x₁))).eqTrans
                (multiply_congr (.eqRefl (power (natCode (succ k)) (succ k)))
                  (multiply_commutative (term f k x₁) (ratProd f k x₁))))
          exact rationalEq_of_eq (p1.eqTrans p2)
        have hR_eq : (lt zero k :: Δ) ⊢[PRAAx] rationalEq
            (multiply (multiply (power (natCode (succ k)) (succ k)) (term f k x₁)) (power (sum f k x₁) k))
            (multiply (multiply (power (natCode (succ k)) (succ k)) (power (sum f k x₁) k)) (term f k x₁)) :=
          rationalEq_of_eq ((multiply_associative (power (natCode (succ k)) (succ k)) (term f k x₁) _).eqTrans
            ((multiply_congr (.eqRefl _) (multiply_commutative (term f k x₁) _)).eqTrans
              (multiply_associative _ _ (term f k x₁)).eqSymm))
        have hChained := transitive (rationalLE_of_rationalEq hL_eq hR_eq hScaledIH) hStep
        have hKpowPos : (lt zero k :: Δ) ⊢[PRAAx] positive (power (natCode k) k) :=
          positive_power (natCode k) k (positive_natCode_of_pos Prf.hyp0)
        have hCanceled := rationalLE_cancel_pos_left hKpowPos hChained
        exact rationalLE_congr
          (multiply_congr (.eqRefl _) (ratProd_succ f k x₁).eqSymm)
          (power_congr_term (RationalFiniteSum.sum_succ f k x₁).eqSymm (.eqRefl _)) hCanceled
      · have hk0 : (le k zero :: Δ) ⊢[PRAAx] k ≐ zero := le_antisymm Prf.hyp0 (zero_le k)
        have hSk1 : (le k zero :: Δ) ⊢[PRAAx] succ k ≐ one := congrSucc hk0
        have hProd1 : (le k zero :: Δ) ⊢[PRAAx] rationalEq (ratProd f (succ k) x₁) (term f zero x₁) := by
          have p1 : (le k zero :: Δ) ⊢[PRAAx] _ :=
            (ratProd_congr hSk1 (.eqRefl x₁)).eqTrans (ratProd_succ f zero x₁)
          have p2 : (le k zero :: Δ) ⊢[PRAAx] _ :=
            rationalEq_multiply_congr (rationalEq_of_eq (ratProd_zero f x₁)) (rationalEq_refl (term f zero x₁))
          exact rationalEq_trans (rationalEq_of_eq p1) (rationalEq_trans p2 (rationalEq_mul_one_left (term f zero x₁)))
        have hSum1 : (le k zero :: Δ) ⊢[PRAAx] rationalEq (sum f (succ k) x₁) (term f zero x₁) := by
          have s1 : (le k zero :: Δ) ⊢[PRAAx] _ :=
            (ipra_sum_congr f hSk1 (.eqRefl x₁)).eqTrans (RationalFiniteSum.sum_succ f zero x₁)
          have s2 : (le k zero :: Δ) ⊢[PRAAx] _ :=
            rationalEq_add_congr (rationalEq_of_eq (sum_zero_eq_scalarZero f x₁)) (rationalEq_refl (term f zero x₁))
          exact rationalEq_trans (rationalEq_of_eq s1) (rationalEq_trans s2 (rationalEq_add_zero_left (term f zero x₁)))
        have hPowNat1 : (le k zero :: Δ) ⊢[PRAAx] rationalEq (power (natCode (succ k)) (succ k)) scalarOne := by
          have hNC1 : (le k zero :: Δ) ⊢[PRAAx] natCode (succ k) ≐ natCode one := by
            ipra_congr (natCode (var 0) : PTm 1) with [hSk1] using [subst_natCode]
          have e1 := power_congr_term hNC1 hSk1
          have pSucc : (le k zero :: Δ) ⊢[PRAAx] rationalEq (power (natCode one) one) scalarOne := by
            change (le k zero :: Δ) ⊢[PRAAx] rationalEq (power scalarOne one) scalarOne
            exact rationalEq_trans (rationalEq_of_eq (power_succ scalarOne zero))
              (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq (power_zero scalarOne)) (rationalEq_refl scalarOne))
                (rationalEq_mul_one_left scalarOne))
          exact rationalEq_trans (rationalEq_of_eq e1) pSucc
        have hL : (le k zero :: Δ) ⊢[PRAAx] _ :=
          rationalEq_trans (rationalEq_multiply_congr hPowNat1 hProd1) (rationalEq_mul_one_left (term f zero x₁))
        let S1 := sum f (succ k) x₁
        have hR : (le k zero :: Δ) ⊢[PRAAx] rationalEq (power S1 (succ k)) (term f zero x₁) :=
          rationalEq_trans (rationalEq_of_eq (power_congr_term (.eqRefl S1) hSk1))
            (rationalEq_trans (rationalEq_of_eq (power_succ S1 zero))
              (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq (power_zero S1)) (rationalEq_refl S1))
                (rationalEq_trans (rationalEq_mul_one_left S1) hSum1)))
        exact rationalLE_of_rationalEq (rationalEq_symm hL) (rationalEq_symm hR) (reflexive (term f zero x₁)))
  have hAll := hInd.allE m
  have hAll' : Γ ⊢[PRAAx] le m m ⟶
      rationalLE (multiply (power (natCode m) m) (ratProd f m x)) (power (sum f m x) m) := by
    simpa only [P, m₁, x₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_multiply, subst_power,
      subst_natCode, subst_ratProd, subst_sum, Syn.subst_var, Syn.inst_zero, subst_inst_shift] using hAll
  exact hAll'.impE (le_refl (Γ := Γ) m)

/-- **Trace–determinant AM–GM bound**:
for symmetric SPD `A` (`positivePivots A m`), `m^m · det(A) ≤ tr(A)^m`. -/
theorem det_le_trace_amgm (A m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] rationalLE (multiply (power (natCode m) m) (determinant A m)) (power (matTrace A m) m) := by
  have hPSD := posSemiDef_of_positivePivots A m hSym hPos
  have hRows : Γ ⊢[PRAAx] nonnegativeRows diagEntryBody m A := by
    unfold nonnegativeRows
    refine .allI (.impI ?_)
    let j : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let m₁ := Syn.shift m
    let Δ := lt j m₁ :: Γ.map Fm.shift
    have hPSD₁ : Δ ⊢[PRAAx] posSemiDef A₁ m₁ := by
      simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hPSD.shift.wk
    have hd := posSemiDef_diag_nonneg hPSD₁ (Prf.hyp0 : Δ ⊢[PRAAx] lt j m₁)
    simpa only [Δ, A₁, j, RationalFiniteSum.term, RationalConvexSecants.nonnegative, natCode,
      scalarZero, diagEntryBody, inst2, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hd
  have hSumEq : Γ ⊢[PRAAx] sum diagEntryBody m A ≐ matTrace A m := by
    refine sum_ext diagEntryBody diagSumBody m A A (.allI (.impI ?_))
    rw [RationalFiniteSum.term, RationalFiniteSum.term, inst2_diagSumBody]
    simp only [diagEntryBody, inst2, subst_cell, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact rationalEq_refl _
  have hAMGM := rationalLE_congr (.eqRefl _) (power_congr_term hSumEq (.eqRefl m))
    (rational_amgm_list diagEntryBody m A hRows)
  have hMPowNN : Γ ⊢[PRAAx] rationalLE scalarZero (power (natCode m) m) :=
    positive_nonneg (positive_natCode_pow m)
  have hScaled := rationalLE_mul_nonneg hMPowNN
    (positive_nonneg (positive_determinant_of_positivePivots A m hSym hPos))
    (reflexive _) (hadamard_det_le_diag_prod A m hSym hPos)
  exact transitive hScaled hAMGM

/-- **AM–GM sharpened inverse-diagonal bound**:
for symmetric SPD `A` of dimension `succ m` and `i < succ m`,
`(A⁻¹)_{i,i} ≤ tr(A)^m / (m^m · det(A))`. -/
theorem ratInv_diag_le_trace_amgm_div_det (A m i : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric A (succ m)) (hPos : Γ ⊢[PRAAx] positivePivots A (succ m))
    (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] rationalLE (cell (ratInv A (succ m)) i i)
      (divide (power (matTrace A (succ m)) m)
        (multiply (power (natCode m) m) (determinant A (succ m)))) := by
  let P := swapMat (succ m) i m
  let B := metricGram A P (succ m) (succ m)
  let B₁₁ := subMat B zero zero m m
  have hmLt : Γ ⊢[PRAAx] lt m (succ m) := ipra_lt_succ m
  have hAnz := symmetric_positive_nonzero A (succ m) hSym hPos
  have hDetPos := positive_determinant_of_positivePivots A (succ m) hSym hPos
  have hMPowPos : Γ ⊢[PRAAx] _ := positive_natCode_pow m
  have hDenPos := positive_mul hMPowPos hDetPos
  have hDenNz := positive_nonzero hDenPos
  have hBsym := metricGram_symmetric A P (succ m) (succ m) hSym
  have hBpos := swapMat_conj_positivePivots A (succ m) i m hi hmLt hSym hPos
  have hBdetEq := swapMat_conj_det A (succ m) i m hi hmLt
  have hBtrEq := swapMat_conj_trace A (succ m) i m hi hmLt
  have hBnz := symmetric_positive_nonzero B (succ m) hBsym hBpos
  have hInvDiag := ratInv_swapMat_conj_at A (succ m) i m hi hmLt hAnz
  have hLast := ratInv_last_diag_eq_det_div B m hBsym hBpos
  have hMulEq : Γ ⊢[PRAAx] rationalEq
      (multiply (determinant A (succ m)) (cell (ratInv A (succ m)) i i))
      (determinant B₁₁ m) := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_symm hBdetEq) (rationalEq_symm hInvDiag)
    have p2 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_refl (determinant B (succ m))) hLast
    have p3 : Γ ⊢[PRAAx] _ := rationalEq_of_eq ((multiply_commutative (determinant B (succ m)) _).eqTrans
      (multiply_divide_cancel (determinant B₁₁ m) (determinant B (succ m)) hBnz))
    exact rationalEq_trans p1 (rationalEq_trans p2 (rationalEq_trans p3 (rationalEq_recode (determinant B₁₁ m))))
  have hm_le : Γ ⊢[PRAAx] le (zero + m) (succ m) :=
    le_congr (ipra_zero_add m).eqSymm (.eqRefl _) (le_of_lt hmLt)
  have hB11_sym := symmetric_principal_subMat hm_le hBsym
  have hB11_pos := positivePivots_principal_subMat B zero m (succ m) hm_le hBsym hBpos
  have hB11_amgm := det_le_trace_amgm B₁₁ m hB11_sym hB11_pos
  have hB11_trNN := posSemiDef_trace_nonneg (posSemiDef_of_positivePivots B₁₁ m hB11_sym hB11_pos)
  have hTrLe : Γ ⊢[PRAAx] rationalLE (matTrace B₁₁ m) (matTrace A (succ m)) :=
    rationalLE_congr (.eqRefl _) hBtrEq
      (principal_subMat_trace_le B m (posSemiDef_of_positivePivots B (succ m) hBsym hBpos))
  have hCleared : Γ ⊢[PRAAx] rationalLE
      (multiply (multiply (power (natCode m) m) (determinant A (succ m))) (cell (ratInv A (succ m)) i i))
      (power (matTrace A (succ m)) m) := by
    have hL : Γ ⊢[PRAAx] _ := rationalEq_trans
      (rationalEq_of_eq (multiply_associative (power (natCode m) m) (determinant A (succ m)) (cell (ratInv A (succ m)) i i)))
      (rationalEq_multiply_congr (rationalEq_refl (power (natCode m) m)) hMulEq)
    exact rationalLE_of_rationalEq_left (rationalEq_symm hL)
      (transitive hB11_amgm (rational_power_monotone hB11_trNN hTrLe m))
  let D := multiply (power (natCode m) m) (determinant A (succ m))
  have hRHS : Γ ⊢[PRAAx] _ := rationalEq_symm (rationalEq_trans
    (rationalEq_of_eq ((multiply_commutative D (divide (power (matTrace A (succ m)) m) D)).eqTrans
      (multiply_divide_cancel (power (matTrace A (succ m)) m) D hDenNz)))
    (rationalEq_recode (power (matTrace A (succ m)) m)))
  exact rationalLE_cancel_pos_left hDenPos (rationalLE_of_rationalEq_right hRHS hCleared)

/-! ## Section 4: Axiom Audit -/

#print axioms nonneg_or_neg_pos
#print axioms not_nonneg_of_neg_pos
#print axioms nonneg_of_add_pos_mul_nonneg
#print axioms posSemiDef_congr_matEq
#print axioms posSemiDef_metricGram
#print axioms posSemiDef_diag_nonneg
#print axioms posSemiDef_trace_nonneg
#print axioms posDef_trace_pos
#print axioms diag_le_trace_of_posSemiDef
#print axioms trace_mul_posDef_posSemiDef_nonneg
#print axioms trace_mul_posSemiDef_nonneg
#print axioms loewnerLe_trace_mul_le
#print axioms loewnerLe_trace_sq_le
#print axioms posDef_le_trace_id
#print axioms posSemiDef_le_trace_id
#print axioms quadForm_le_trace_normSq
#print axioms trace_mul_le_mul_trace
#print axioms transpose_swapMat
#print axioms swapMat_det_sq_eq_one
#print axioms swapMat_nonzero_det
#print axioms swapMat_conj_positivePivots
#print axioms swapMat_conj_det
#print axioms swapMat_conj_trace
#print axioms swapMat_conj_ratInv
#print axioms swapMat_conj_at
#print axioms ratInv_swapMat_conj_at
#print axioms ratInv_last_diag_eq_det_div
#print axioms diagProd_congr
#print axioms diagProd_zero
#print axioms diagProd_succ
#print axioms hadamard_det_le_diag_prod
#print axioms det_le_trace_pow
#print axioms ratInv_diag_le_trace_pow_div_det_mul
#print axioms ratInv_diag_le_trace_pow_div_det
#print axioms ratInv_trace_le_mul_trace_pow_div_det_mul
#print axioms ratInv_trace_le_mul_trace_pow_div_det
#print axioms ratInv_ratInv
#print axioms ratInv_scaleMat_id
#print axioms rayleigh_lower_inv_trace
#print axioms rayleigh_lower_det_trace
#print axioms rayleigh_lower_det_trace_vec
#print axioms rayleigh_sandwich_det_trace
#print axioms quadForm_colVec_metricGram
#print axioms changeOfBasis_col_norm_le_inv_trace
#print axioms changeOfBasis_col_norm_le_det_trace
#print axioms changeOfBasis_entry_sq_le_inv_diag
#print axioms changeOfBasis_entry_sq_le_det_trace
#print axioms changeOfBasis_frobenius_le_det_trace
#print axioms rational_amgm_one_step
#print axioms rational_amgm_list
#print axioms det_le_trace_amgm
#print axioms ratInv_diag_le_trace_amgm_div_det

end LeanProofs.IPRA.Analysis.RationalSpectralAndTraceBounds
