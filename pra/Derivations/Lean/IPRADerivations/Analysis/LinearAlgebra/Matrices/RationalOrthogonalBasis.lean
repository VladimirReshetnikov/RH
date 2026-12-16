import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramLogBound
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Root-Free G-Orthogonal Basis Construction, Absorption, and Full-Rank Completion

General rational linear algebra module (outside `GRH/`) providing root-free primitive-recursive
Gram-orthogonal projection, column-block absorption, kernel-complement projectors, and full-rank
auxiliary basis completion with Hadamard / `under` bounds:

1. **Section 1 (Strict positive definiteness, bordered Gram pivots, and full-rank completion)**:
   proves strict positivity of quadratic forms (`quadForm_pos_of_nonzero_entry`,
   `quadForm_zero_iff_vecZero`), universal `2 × 2` block-Schur positive-pivot equivalence
   (`positivePivots_bordered`), column operations and orthogonal residuals (`colVec`, `appendCol`,
   `orthResidual`, `orthResidualNormSq`, `gram_appendCol_positivePivots`,
   `orthResidualNormSq_zero_implies_in_span`), full-rank identity projection
   (`metricProjector_eq_id_of_full_rank`), and positive-pivot certificates for Gram matrices of
   full-column-rank maps (`positivePivots_metricGram_of_leftInv`,
   `positivePivots_gramMatrix_of_nonzero_det`).
2. **Section 2 (`G`-orthogonal projector uniqueness and subspace algebra)**:
   proves `orthProjector_eq_of_mutual_absorb`, `orthProjector_sub_of_absorb`,
   `metricProjector_prefix_absorb`, and `orthProjector_sum_orthogonal`.
3. **Section 3 (Primitive-recursive column-block absorption and kernel-complement projector)**:
   defines primitive-recursive `absorbCols`, `absorbBasis`, `absorbRank`, `absorbSel`,
   `absorbIdx`, `absorbGain`, and exact kernel-complement projector `kernelCompProj`, establishing
   `absorbCols_kernel_complement` and greedy energy contraction `absorbCols_residual_energy_le`.
4. **Section 4 (Full-rank auxiliary basis completion and two-cohort Gram determinant bound)**:
   defines `completeBasis` (`absorbBasis` on `identityMat m`), proving `completeBasis_rank_eq_m`,
   `completeBasis_nonzero_det`, `completeBasis_gram_positivePivots`,
   `completeBasis_diag_caps_two_cohort`, and `completeBasis_gram_log_under` via
   `RationalGramLogBound.symmetric_positive_gram_under`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalOrthogonalBasis

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_sq)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry sequence_decode subst_sequence subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody subst_scalarData scalar_body_at)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_represents
  natCode_nonnegative natCode_order natCode_add add_monotone)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative add_associative
  multiply_commutative multiply_associative multiply_add multiply_negative negative_involution
  multiply_monotone_right multiply_monotone₂ positive_product)
open RationalArgmin (rationalLE rationalEq subst_rationalLE subst_rationalEq
  denominator_positive reflexive total antisymm transitive eq_le to_zle of_zle
  rationalLE_congr rationalEq_congr)
open RationalArithmetic (add multiply negative recode represents order_of_representations
  subst_add subst_multiply subst_negative)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at
  matNeg subst_matNeg matNeg_at matNeg_congr_matEq
  matAdd subst_matAdd matAdd_at matAdd_congr_matEq
  matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc
  matEq_hcatMat matEq_vcatMat matMul_zero_left matMul_zero_right matMul_vcat_left matMul_hcat_vcat
  transpose_zeroMat transpose_identityMat transpose_vcatMat transpose_hcatMat
  blockLowerTri blockUpperTri determinant_blockLowerTri determinant_blockUpperTri
  determinant_transpose)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left hcatMat_right
  vcatMat subst_vcatMat vcatMat_top vcatMat_bot)
open RationalBlockSchur (blockSchur subst_blockSchur blockSchur_congr_matEq matEq_vcat_hcat_subMat
  determinant_blockSchur)
open RationalLocalLattice (matMul_hcat_right subMat_zero_at)
open RationalLocalDefect (matEq_subMat matEq_vcat_subMat matEq_hcat_subMat matMul_subMat_rows matMul_subMat_cols)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalSmith (isDiagMat isDiagMat_intro isDiagMat_at nonzero_multiply_iff)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix)
open RationalDivision (divide subtract reciprocal positive subst_divide subst_subtract subst_reciprocal
  subst_positive rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  recode_eq_of_rationalEq rationalEq_add_congr rationalEq_multiply_congr negative_rationalEq_congr
  subtract_rationalEq_congr add_zero_left add_zero_right add_subtract_cancel add_subtract_cancel_left
  subtract_self multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
  multiply_recode_left multiply_recode_right add_recode_left add_recode_right divide_self
  divide_zero_left multiply_divide_cancel divide_multiply_right divide_congr
  add_rationalEq_congr multiply_rationalEq_congr subtract_rationalEq_congr reciprocal_rationalEq_congr
  multiply_reciprocal_right multiply_reciprocal_left
  positive_nonzero reciprocal_nonzero zabs_eq_zero_of_rationalEq_zero rationalEq_zero_of_zabs_eq_zero)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne
  embed embed_congr embed_eq_iff embed_canonical embed_zero embed_add embed_multiply)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalMatrixAlgebra (isEq isLt condVal subst_isEq subst_isLt subst_condVal
  isEq_of_eq isEq_of_ne eq_of_isEq_one isLt_of_lt isLt_of_le isLt_congr condVal_one condVal_zero condVal_congr
  cell_congr identityMat subst_identityMat identityMat_at identityMat_diag identityMat_off
  diagMat subst_diagMat diagMat_diag diagMat_off matMul_diag_left matMul_diag_right
  matEq subst_matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr
  matMul subst_matMul matMul_cell_embedding matMul_congr matMul_congr_left matMul_congr_right
  matMul_assoc matMul_id_left matMul_id_right matEq_matMul_product
  determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat qsum_single_term)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric subst_symmetric symmetric_at residual subst_residual
  residual_congr residual_zero residual_succ residual_symmetric residual_zero_row residual_zero_col
  residual_final_zero schurStep subst_schurStep schur_step_cell pivot subst_pivot positivePivots
  subst_positivePivots positive_pivot_at positive_pivots_nonzero symmetric_positive_nonzero
  unitFactor subst_unitFactor unit_factor_cell
  unit_factor_upper_triangular unit_factor_unit_diagonal)
open RationalTriangularDeterminant (upperTriangular upperTriangularRow nonzeroDiagonal
  subst_upperTriangular subst_nonzeroDiagonal upper_triangular_nonzero unit_upper_triangular_nonzero)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right
  ratInv_congr_matEq ratInv_symmetric ratInv_matMul ratInv_transpose ratInv_nonzero_det
  symmetric_of_matEq_transpose symmetric_to_matEq_transpose
  bilinearForm subst_bilinearForm quadForm subst_quadForm dotForm subst_dotForm
  bilinearForm_congr_matEq quadForm_nonneg metric_cauchy_schwarz dual_metric_cauchy_schwarz
  short_vector_coord_box_bound stdBasisVec subst_stdBasisVec stdBasisVec_at bilinearForm_stdBasisVec
  pd_diag_positive)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq
  matSub_zero_right matSub_zero_left matSub_self matAdd_sub_cancel
  matMul_sub_left matMul_sub_right transpose_matAdd transpose_matNeg transpose_matSub
  matTrace subst_matTrace matTrace_congr matTrace_congr_matEq matTrace_id matTrace_sub matTrace_add
  matTrace_mul_cyclic metricGram subst_metricGram metricProjector subst_metricProjector
  metricComplementProjector subst_metricComplementProjector metricGram_symmetric
  metricProjector_mul_V metricProjector_idempotent metricProjector_self_adjoint
  metricComplement_idempotent metricComplement_mul_V metricComplement_self_adjoint
  metricProjector_complement_zero metricProjector_trace metricComplement_trace)
open RationalMetricTraceInequalities (rectMetricAdjoint hsInner hsNormSq selfAdjoint orthProjector
  subst_rectMetricAdjoint subst_selfAdjoint subst_orthProjector
  selfAdjoint_congr_matEq selfAdjoint_zero selfAdjoint_id selfAdjoint_add selfAdjoint_neg selfAdjoint_sub
  hsNormSq_nonneg matTrace_selfAdjoint_sq_eq_hsNormSq
  orthProjector_complement orthProjector_metricProjector matrix_greedy_energy_contraction)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq not_nonzero_of_rationalEq_zero not_nonzero_scalarZero
  nonzero_negative le_of_add_le_add_left)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalFiniteSum (sum subst_sum term sum_ext termwiseEq sum_succ sum_zero)
open RationalSumSegments (sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Strict Positive Definiteness, Bordered Gram Pivots, and Full-Rank Completion -/

@[simp] private theorem subst_inst_shift {k : ℕ} (u t : PTm k) :
    Syn.subst (Syn.inst u) (Syn.shift t) = t := by
  rw [Syn.subst_shift]
  change Syn.subst var t = t
  exact Syn.subst_id t

@[simp] private theorem shift_zero_eq {k : ℕ} :
    Syn.shift (zero : PTm k) = (zero : PTm (k + 1)) := by
  simp [Syn.shift, PTm.subst_zero]

@[simp] private theorem shift_one_eq {k : ℕ} :
    Syn.shift (one : PTm k) = (one : PTm (k + 1)) := by
  simp [Syn.shift, one, PTm.subst_succ, PTm.subst_zero]

private theorem zero_lt_one : Γ ⊢[PRAAx] lt zero one := le_refl one

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (RationalPrimeValuation.value_of_representation two scalarOne one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl _) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one) (RationalIntegerNormalization.normalize_preserves_value (ZT.ofNat one) one (le_refl one))).andE₁

private theorem lt_zero_absurd {a : PTm n} {φ : Fm PTm n} (h : Γ ⊢[PRAAx] lt a zero) :
    Γ ⊢[PRAAx] φ :=
  lt_irrefl zero φ (le_trans (LeanProofs.IPRA.Order.succ_le_succ (zero_le a)) h)

private theorem add_one_eq_succ (a : PTm n) : Γ ⊢[PRAAx] a + one ≐ succ a :=
  (add_succ a zero).eqTrans (congrSucc (add_zero a))

private theorem lt_one_eq_zero {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero :=
  le_antisymm (le_of_add_le_add_right (c := one)
    (le_congr (add_one_eq_succ a).eqSymm (zero_add one).eqSymm h)) (zero_le a)

private theorem ipra_add_monus_lt {p q i : PTm n} (hpi : Γ ⊢[PRAAx] le p i)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) : Γ ⊢[PRAAx] lt (PTm.monus i p) q := by
  have heq : Γ ⊢[PRAAx] succ (p + PTm.monus i p) ≐ succ i := congrSucc (eq_add_of_le hpi).eqSymm
  have hle' : Γ ⊢[PRAAx] p + succ (PTm.monus i p) ≐ succ i :=
    (add_succ p (PTm.monus i p)).eqTrans heq
  have hl : Γ ⊢[PRAAx] le (p + succ (PTm.monus i p)) (p + q) :=
    le_congr hle'.eqSymm (.eqRefl (p + q)) hi
  exact le_of_add_le_add_left hl

private theorem toZ_numeratorOf_zero_of_zabs_zero {x : PTm n}
    (h : Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero) : ZT.toZ Γ (numeratorOf x) = 0 := by
  let u := numeratorOf x
  have eqParts : Γ ⊢[PRAAx] u.pos ≐ u.neg := by
    refine .orE (le_total u.pos u.neg) ?_ ?_
    · let Δ := le u.pos u.neg :: Γ
      have hw : Δ ⊢[PRAAx] zabs u ≐ zero := h.wk
      have h2 := natEq (congrMul hw hw)
      have sp := eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le u.pos u.neg)
      have hsq : Δ ⊢[PRAAx] PTm.monus u.neg u.pos * PTm.monus u.neg u.pos ≐ zero * zero := by
        apply deriveNat
        have h1 := zabs_sq (Γ := Δ) u
        have h3 := natEq sp
        simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero] at h1 h2
        rw [h2] at h1
        have zu : ZT.toZ Δ u = -(Groth.ι (Q.mk Δ (PTm.monus u.neg u.pos))) := by
          simp only [ZT.toZ, Q.mk_add, map_add] at h3 ⊢
          linear_combination -h3
        rw [zu] at h1
        have hs : Groth.ι (Q.mk Δ (PTm.monus u.neg u.pos)) *
            Groth.ι (Q.mk Δ (PTm.monus u.neg u.pos)) = 0 := by
          linear_combination -h1
        simpa [Q.mk_mul, map_mul, Q.mk_zero, map_zero] using hs
      have dz : Δ ⊢[PRAAx] PTm.monus u.neg u.pos ≐ zero :=
        le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) hsq (le_refl _))) (zero_le _)
      exact (sp.eqTrans (congrAdd (.eqRefl _) dz)).eqTrans (add_zero _) |>.eqSymm
    · let Δ := le u.neg u.pos :: Γ
      have hw : Δ ⊢[PRAAx] zabs u ≐ zero := h.wk
      have h2 := natEq (congrMul hw hw)
      have sp := eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le u.neg u.pos)
      have hsq : Δ ⊢[PRAAx] PTm.monus u.pos u.neg * PTm.monus u.pos u.neg ≐ zero * zero := by
        apply deriveNat
        have h1 := zabs_sq (Γ := Δ) u
        have h3 := natEq sp
        simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero] at h1 h2
        rw [h2] at h1
        have zu : ZT.toZ Δ u = Groth.ι (Q.mk Δ (PTm.monus u.pos u.neg)) := by
          simp only [ZT.toZ, Q.mk_add, map_add] at h3 ⊢
          linear_combination h3
        rw [zu] at h1
        have hs : Groth.ι (Q.mk Δ (PTm.monus u.pos u.neg)) *
            Groth.ι (Q.mk Δ (PTm.monus u.pos u.neg)) = 0 := by
          linear_combination -h1
        simpa [Q.mk_mul, map_mul, Q.mk_zero, map_zero] using hs
      have dz : Δ ⊢[PRAAx] PTm.monus u.pos u.neg ≐ zero :=
        le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) hsq (le_refl _))) (zero_le _)
      exact (sp.eqTrans (congrAdd (.eqRefl _) dz)).eqTrans (add_zero _)
  have hN := natEq eqParts
  simp only [ZT.toZ] at hN ⊢
  linear_combination hN

private theorem scalarZero_num_toZ : ZT.toZ Γ (numeratorOf (scalarZero : PTm n)) = 0 :=
  toZ_numeratorOf_zero_of_zabs_zero (zabs_eq_zero_of_rationalEq_zero (rationalEq_refl scalarZero))

theorem positive_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b)
    (ha : Γ ⊢[PRAAx] positive a) : Γ ⊢[PRAAx] positive b := by
  ipra_eqSubsts (positive (var 0) : Fm PTm 1) with [h] from ha using [subst_positive]

theorem positive_nonneg {a : PTm n} (ha : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] rationalLE scalarZero a := by
  have hle : Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos := le_of_lt ha
  have sp := natEq (eq_add_of_le hle)
  have hd0 := natEq (eq_add_of_le (denominator_positive (Γ := Γ) scalarZero))
  let d := PTm.monus (numeratorOf a).pos (numeratorOf a).neg
  let s := PTm.monus (denominatorOf (scalarZero : PTm n)) one
  refine of_zle scalarZero a (zle_of_toZ (d * (one + s)) ?_)
  have hz0 : ZT.toZ Γ (numeratorOf (scalarZero : PTm n) * ZT.ofNat (denominatorOf a)) = 0 := by
    rw [ZT.toZ_mul, scalarZero_num_toZ]; ring
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at *
  rw [hz0]
  simp only [ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_one, map_add, map_mul, map_one] at sp hd0 ⊢
  have hnum : Groth.ι (Q.mk Γ (numeratorOf a).pos) - Groth.ι (Q.mk Γ (numeratorOf a).neg) =
      Groth.ι (Q.mk Γ d) := by
    linear_combination sp
  have hden : Groth.ι (Q.mk Γ (denominatorOf (scalarZero : PTm n))) =
      1 + Groth.ι (Q.mk Γ s) := by
    linear_combination hd0
  rw [hnum, hden]
  ring

theorem not_positive_of_le_zero {a : PTm n} {φ : Fm PTm n}
    (hle : Γ ⊢[PRAAx] rationalLE a scalarZero) (hp : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] φ :=
  not_nonzero_of_rationalEq_zero (antisymm hle (positive_nonneg hp)) (positive_nonzero hp)

theorem not_positive_of_rationalEq_zero {a : PTm n} {φ : Fm PTm n}
    (hz : Γ ⊢[PRAAx] rationalEq a scalarZero) (hp : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] φ :=
  not_nonzero_of_rationalEq_zero hz (positive_nonzero hp)

theorem positive_of_nonneg_nonzero {a : PTm n}
    (hnn : Γ ⊢[PRAAx] rationalLE scalarZero a) (hnz : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] positive a := by
  refine .orE (lt_or_le (numeratorOf a).neg (numeratorOf a).pos) Prf.hyp0 ?_
  let Δ := le (numeratorOf a).pos (numeratorOf a).neg :: Γ
  have sp := natEq (eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le (numeratorOf a).pos (numeratorOf a).neg))
  have hd0 := natEq (eq_add_of_le (denominator_positive (Γ := Δ) scalarZero))
  let d := PTm.monus (numeratorOf a).neg (numeratorOf a).pos
  let s := PTm.monus (denominatorOf (scalarZero : PTm n)) one
  have hle0 : Δ ⊢[PRAAx] rationalLE a scalarZero := by
    refine of_zle a scalarZero (zle_of_toZ (d * (one + s)) ?_)
    have hz0 : ZT.toZ Δ (numeratorOf (scalarZero : PTm n) * ZT.ofNat (denominatorOf a)) = 0 := by
      rw [ZT.toZ_mul, scalarZero_num_toZ]; ring
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at *
    rw [hz0]
    simp only [ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_one, map_add, map_mul, map_one] at sp hd0 ⊢
    have hnum : Groth.ι (Q.mk Δ (numeratorOf a).pos) - Groth.ι (Q.mk Δ (numeratorOf a).neg) =
        -(Groth.ι (Q.mk Δ d)) := by
      linear_combination -sp
    have hden : Groth.ι (Q.mk Δ (denominatorOf (scalarZero : PTm n))) =
        1 + Groth.ι (Q.mk Δ s) := by
      linear_combination hd0
    rw [hnum, hden]
    ring
  exact not_nonzero_of_rationalEq_zero (antisymm hle0 hnn.wk) hnz.wk

theorem positive_of_rationalEq {a b : PTm n}
    (ha : Γ ⊢[PRAAx] positive a) (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] positive b :=
  positive_of_nonneg_nonzero (transitive (positive_nonneg ha) (eq_le h))
    (nonzero_of_rationalEq (positive_nonzero ha) (rationalEq_symm h))

theorem positive_of_le_pos {a b : PTm n}
    (ha : Γ ⊢[PRAAx] positive a) (hle : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] positive b := by
  have hnn : Γ ⊢[PRAAx] rationalLE scalarZero b := transitive (positive_nonneg ha) hle
  refine .orE (lt_or_le (zabs (numeratorOf b)) one) ?_ ?_
  · let Δ := lt (zabs (numeratorOf b)) one :: Γ
    have hzabs : Δ ⊢[PRAAx] zabs (numeratorOf b) ≐ zero := lt_one_eq_zero Prf.hyp0
    have hbz : Δ ⊢[PRAAx] rationalEq b scalarZero := rationalEq_zero_of_zabs_eq_zero hzabs
    have hal : Δ ⊢[PRAAx] rationalLE a scalarZero := transitive hle.wk (eq_le hbz)
    exact not_positive_of_le_zero hal ha.wk
  · exact positive_of_nonneg_nonzero hnn.wk Prf.hyp0

theorem square_nonneg (a : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (multiply a a) := by
  have repSq : Γ ⊢[PRAAx] represents (multiply a a)
      (numeratorOf a * numeratorOf a) (denominatorOf a * denominatorOf a) :=
    represents_multiply a a (numeratorOf a) (numeratorOf a) (denominatorOf a) (denominatorOf a)
      (represents_self a) (represents_self a)
  have hden := positive_product (denominator_positive (Γ := Γ) a) (denominator_positive (Γ := Γ) a)
  let s := PTm.monus (denominatorOf (scalarZero : PTm n)) one
  refine order_of_representations scalarZero (multiply a a)
    (numeratorOf scalarZero) (numeratorOf a * numeratorOf a)
    (denominatorOf scalarZero) (denominatorOf a * denominatorOf a)
    (represents_self scalarZero) repSq (denominator_positive _) hden ?_
  let u := numeratorOf a
  refine .orE (le_total u.neg u.pos) ?_ ?_
  · let Δ := le u.neg u.pos :: Γ
    have sp := natEq (eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le u.neg u.pos))
    have hd0 := natEq (eq_add_of_le (denominator_positive (Γ := Δ) scalarZero))
    let d := PTm.monus u.pos u.neg
    refine zle_of_toZ (d * d * (one + s)) ?_
    have hz0 : ZT.toZ Δ (numeratorOf (scalarZero : PTm n) * ZT.ofNat (denominatorOf a * denominatorOf a)) = 0 := by
      rw [ZT.toZ_mul, scalarZero_num_toZ]; ring
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at *
    rw [hz0]
    simp only [ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_one, map_add, map_mul, map_one] at sp hd0 ⊢
    have hu : Groth.ι (Q.mk Δ u.pos) - Groth.ι (Q.mk Δ u.neg) = Groth.ι (Q.mk Δ d) := by
      linear_combination sp
    have hs : Groth.ι (Q.mk Δ (denominatorOf (scalarZero : PTm n))) =
        1 + Groth.ι (Q.mk Δ s) := by
      linear_combination hd0
    rw [hu, hs]; ring
  · let Δ := le u.pos u.neg :: Γ
    have sp := natEq (eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le u.pos u.neg))
    have hd0 := natEq (eq_add_of_le (denominator_positive (Γ := Δ) scalarZero))
    let d := PTm.monus u.neg u.pos
    refine zle_of_toZ (d * d * (one + s)) ?_
    have hz0 : ZT.toZ Δ (numeratorOf (scalarZero : PTm n) * ZT.ofNat (denominatorOf a * denominatorOf a)) = 0 := by
      rw [ZT.toZ_mul, scalarZero_num_toZ]; ring
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at *
    rw [hz0]
    simp only [ZT.toZ, Q.mk_add, Q.mk_mul, Q.mk_one, map_add, map_mul, map_one] at sp hd0 ⊢
    have hu : Groth.ι (Q.mk Δ u.pos) - Groth.ι (Q.mk Δ u.neg) = -(Groth.ι (Q.mk Δ d)) := by
      linear_combination -sp
    have hs : Groth.ι (Q.mk Δ (denominatorOf (scalarZero : PTm n))) =
        1 + Groth.ι (Q.mk Δ s) := by
      linear_combination hd0
    rw [hu, hs]; ring

theorem positive_square_of_nonzero {a : PTm n} (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] positive (multiply a a) :=
  positive_of_nonneg_nonzero (square_nonneg a) ((nonzero_multiply_iff a a).iffMpr (.andI ha ha))

theorem positive_left_of_mul_pos {a b : PTm n}
    (hab : Γ ⊢[PRAAx] positive (multiply a b)) (hb : Γ ⊢[PRAAx] positive b) :
    Γ ⊢[PRAAx] positive a := by
  refine .orE (total scalarZero a) ?_ ?_
  · let Δ := rationalLE scalarZero a :: Γ
    have hmul : Δ ⊢[PRAAx] positive (multiply a b) := hab.wk
    have hnz : Δ ⊢[PRAAx] nonzero a := ((nonzero_multiply_iff a b).iffMp (positive_nonzero hmul)).andE₁
    exact positive_of_nonneg_nonzero Prf.hyp0 hnz
  · let Δ := rationalLE a scalarZero :: Γ
    have hle : Δ ⊢[PRAAx] rationalLE (multiply a b) (multiply scalarZero b) :=
      multiply_monotone_right a scalarZero b (le_of_lt hb.wk) Prf.hyp0
    have h0 : Δ ⊢[PRAAx] rationalLE (multiply a b) scalarZero :=
      rationalLE_congr (.eqRefl _) (multiply_zero_left b) hle
    exact not_positive_of_le_zero h0 hab.wk

theorem divide_rationalEq_congr {a a' b b' : PTm n}
    (hb : Γ ⊢[PRAAx] nonzero b)
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hbb' : Γ ⊢[PRAAx] rationalEq b b') :
    Γ ⊢[PRAAx] rationalEq (divide a b) (divide a' b') :=
  rationalEq_of_eq (multiply_rationalEq_congr ha
    (rationalEq_of_eq (reciprocal_rationalEq_congr hb hbb')))

theorem matMul_zero_inner (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A B M zero N) (zeroMat M N) M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 := matMul_cell_embedding (Γ := Δ) A₂ B₂ M₂ zero N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have h2 := GaussianRationalFiniteSum.sum_zero (Γ := Δ) scalarBody
    (scalarData (RationalRowSpanGaussianEmbedding.matrix A₂ M₂ zero)
      (RationalRowSpanGaussianEmbedding.matrix B₂ zero N₂) (var 1) (var 0))
  have hZ := (embed_eq_iff (cell (matMul A₂ B₂ M₂ zero N₂) (var 1) (var 0)) scalarZero).iffMp
    ((h1.eqTrans h2).eqTrans embed_zero.eqSymm)
  have hz0 := zeroMat_at (Γ := Δ) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hfin := rationalEq_trans hZ (rationalEq_of_eq hz0.eqSymm)
  simpa only [Δ, A₂, B₂, M₂, N₂, Syn.shift, subst_matMul, subst_zeroMat, subst_cell, subst_rationalEq,
    PTm.subst_zero] using hfin

theorem matEq_zero_cols (A B M : PTm n) : Γ ⊢[PRAAx] matEq A B M zero := by
  refine matEq_intro A B M zero ?_
  have h : (lt (var 0) (Syn.shift (Syn.shift (zero : PTm n))) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] lt (var 0) zero := by
    simpa only [Syn.shift, PTm.subst_zero] using Prf.hyp0
  exact lt_zero_absurd h

theorem matEq_zero_rows (A B N : PTm n) : Γ ⊢[PRAAx] matEq A B zero N := by
  refine matEq_intro A B zero N ?_
  have h : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift zero)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] lt (var 1) zero := by
    simpa only [Syn.shift, PTm.subst_zero] using Prf.hyp1
  exact lt_zero_absurd h

theorem positivePivots_zero (H : PTm n) : Γ ⊢[PRAAx] positivePivots H zero := by
  unfold positivePivots
  refine .allI (.impI ?_)
  have h : (lt (var 0) (Syn.shift (zero : PTm n)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) zero := by
    simpa only [Syn.shift, PTm.subst_zero] using Prf.hyp0
  exact lt_zero_absurd h

theorem symmetric_zero (H : PTm n) : Γ ⊢[PRAAx] symmetric H zero := by
  unfold symmetric
  refine .allI (.impI ?_)
  have h : (lt (var 0) (Syn.shift (zero : PTm n)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) zero := by
    simpa only [Syn.shift, PTm.subst_zero] using Prf.hyp0
  exact lt_zero_absurd h

theorem symmetric_congr_matEq {A B m : PTm n}
    (hAB : Γ ⊢[PRAAx] matEq A B m m) (hSym : Γ ⊢[PRAAx] symmetric A m) :
    Γ ⊢[PRAAx] symmetric B m :=
  symmetric_of_matEq_transpose
    (matEq_trans (transpose_congr_matEq (matEq_symm hAB))
      (matEq_trans (symmetric_to_matEq_transpose hSym) hAB))

def rationalEqB {k : ℕ} (a b : PTm k) : BFm k := .eq (RationalArgmin.left a b) (RationalArgmin.left b a)

def matEqB {k : ℕ} (A B M N : PTm k) : BFm k :=
  .all M (.all (Syn.shift N)
    (rationalEqB (cell (Syn.shift (Syn.shift A)) (Syn.shift (var 0)) (var 0))
      (cell (Syn.shift (Syn.shift B)) (Syn.shift (var 0)) (var 0))))

theorem formula_matEqB {k : ℕ} (A B M N : PTm k) :
    formula (matEqB A B M N) = matEq A B M N := rfl

theorem rationalLE_of_rationalEq {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hb : Γ ⊢[PRAAx] rationalEq b b')
    (hle : Γ ⊢[PRAAx] rationalLE a b) : Γ ⊢[PRAAx] rationalLE a' b' :=
  transitive (eq_le (rationalEq_symm ha)) (transitive hle (eq_le hb))

theorem rationalLE_of_rationalEq_left {a a' b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hle : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a' b :=
  transitive (eq_le (rationalEq_symm ha)) hle

theorem rationalLE_of_rationalEq_right {a b b' : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b b') (hle : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a b' :=
  transitive hle (eq_le hb)

theorem positivePivots_congr_matEq {A B m : PTm n}
    (hAB : Γ ⊢[PRAAx] matEq A B m m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] positivePivots B m := by
  let A₁ := Syn.shift A
  let B₁ := Syn.shift B
  let m₁ := Syn.shift m
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) m₁) (matEqB (residual A₁ m₁ (var 0)) (residual B₁ m₁ (var 0)) m₁ m₁)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ matEq (residual A₁ m₁ (var 0)) (residual B₁ m₁ (var 0)) m₁ m₁
  have hform : formula invB = invFm := rfl
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hform ?_ ?_
    · dsimp only [invFm, A₁, B₁, m₁]
      ipra_ind_simp [subst_le, subst_matEq, subst_residual, subst_inst_shift]
      refine .impI ?_
      have h0A := residual_zero (Γ := le zero m :: Γ) A m
      have h0B := residual_zero (Γ := le zero m :: Γ) B m
      exact matEq_congr h0A.eqSymm h0B.eqSymm (.eqRefl m) (.eqRefl m) hAB.wk
    · dsimp only [invFm, A₁, B₁, m₁]
      ipra_ind_simp [subst_le, subst_matEq, subst_residual, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := lt t m₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t m₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] matEq (residual A₁ m₁ t) (residual B₁ m₁ t) m₁ m₁ :=
        Prf.hyp1.impE (le_of_lt ht)
      have hPos₁ : Δ ⊢[PRAAx] positivePivots A₁ m₁ := by
        simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift.wk.wk
      have hpivNZ : Δ ⊢[PRAAx] nonzero (pivot A₁ m₁ t) := positive_nonzero (positive_pivot_at hPos₁ ht)
      have hStepEq : Δ ⊢[PRAAx] matEq (schurStep (residual A₁ m₁ t) m₁ t)
          (schurStep (residual B₁ m₁ t) m₁ t) m₁ m₁ := by
        refine matEq_intro _ _ m₁ m₁ ?_
        let A₃ := Syn.shift (Syn.shift A₁)
        let B₃ := Syn.shift (Syn.shift B₁)
        let m₃ := Syn.shift (Syn.shift m₁)
        let t₃ := Syn.shift (Syn.shift t)
        let i : PTm (n + 3) := var 1
        let j : PTm (n + 3) := var 0
        let Δ₂ := lt j m₃ :: lt i m₃ :: Δ.map (Fm.shift ∘ Fm.shift)
        have hi : Δ₂ ⊢[PRAAx] lt i m₃ := Prf.hyp1
        have hj : Δ₂ ⊢[PRAAx] lt j m₃ := Prf.hyp0
        have ht₂ : Δ₂ ⊢[PRAAx] lt t₃ m₃ := by
          simpa only [Δ₂, t₃, m₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_lt]
            using ht.shift.shift.wk.wk
        have ih₂ : Δ₂ ⊢[PRAAx] matEq (residual A₃ m₃ t₃) (residual B₃ m₃ t₃) m₃ m₃ := by
          simpa only [Δ₂, A₃, B₃, m₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
            subst_matEq, subst_residual] using ih.shift.shift.wk.wk
        have hnz₂ : Δ₂ ⊢[PRAAx] nonzero (cell (residual A₃ m₃ t₃) t₃ t₃) := by
          simpa only [Δ₂, A₃, m₃, t₃, pivot, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
            subst_nonzero, subst_cell, subst_residual] using hpivNZ.shift.shift.wk.wk
        have hSA := schur_step_cell (residual A₃ m₃ t₃) m₃ t₃ i j hi hj
        have hSB := schur_step_cell (residual B₃ m₃ t₃) m₃ t₃ i j hi hj
        have eij := matEq_at ih₂ hi hj
        have eti := matEq_at ih₂ ht₂ hi
        have etj := matEq_at ih₂ ht₂ hj
        have ett := matEq_at ih₂ ht₂ ht₂
        have hdiv := divide_rationalEq_congr hnz₂ (rationalEq_of_eq (multiply_rationalEq_congr eti etj)) ett
        have hsub := subtract_rationalEq_congr eij hdiv
        have hfin : Δ₂ ⊢[PRAAx] rationalEq (cell (schurStep (residual A₃ m₃ t₃) m₃ t₃) i j)
            (cell (schurStep (residual B₃ m₃ t₃) m₃ t₃) i j) :=
          rationalEq_of_eq (hSA.eqTrans (hsub.eqTrans hSB.eqSymm))
        simpa only [Δ₂, A₃, B₃, m₃, t₃, Syn.shift, subst_schurStep, subst_residual] using hfin
      have hsA := residual_succ (Γ := Δ) A₁ m₁ t
      have hsB := residual_succ (Γ := Δ) B₁ m₁ t
      exact matEq_congr hsA.eqSymm hsB.eqSymm (.eqRefl m₁) (.eqRefl m₁) hStepEq
  unfold positivePivots
  refine .allI (.impI ?_)
  let k : PTm (n + 1) := var 0
  let Δ := lt k m₁ :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
  have hPos₁ : Δ ⊢[PRAAx] positivePivots A₁ m₁ := by
    simpa only [Δ, A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift.wk
  have hpA := positive_pivot_at hPos₁ hk
  have hAll₁ : Δ ⊢[PRAAx] invFm := (Prf.allOpen hall).wk
  have hRes := hAll₁.impE (le_of_lt hk)
  exact positive_of_rationalEq hpA (matEq_at hRes hk hk)

private theorem positive_natCode_one : Γ ⊢[PRAAx] positive (natCode (one : PTm n)) := by
  have hrep : Γ ⊢[PRAAx] represents (natCode one) (ZT.ofNat one) one := natCode_represents one
  have hnz : Γ ⊢[PRAAx] nonzero (natCode (one : PTm n)) :=
    (RationalPrimeValuation.value_of_representation two (natCode one) one (ZT.ofNat one) prime_two
      (le_congr (.eqRefl _) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
      (le_refl one) hrep).andE₁
  have hnn : Γ ⊢[PRAAx] rationalLE scalarZero (natCode one) := by
    refine order_of_representations scalarZero (natCode one)
      (numeratorOf scalarZero) (ZT.ofNat one) (denominatorOf scalarZero) one
      (represents_self scalarZero) hrep (denominator_positive _) (le_refl one) ?_
    refine zle_of_toZ (denominatorOf (scalarZero : PTm n)) ?_
    have hz : ZT.toZ Γ (numeratorOf (scalarZero : PTm n) * ZT.ofNat one) = 0 := by
      rw [ZT.toZ_mul, scalarZero_num_toZ]; ring
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at *
    rw [hz]
    simp only [ZT.toZ, Q.mk_one, map_one]
    ring
  exact positive_of_nonneg_nonzero hnn hnz

theorem le_of_natCode_le {r m : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (natCode r) (natCode m)) : Γ ⊢[PRAAx] le r m := by
  refine .orE (lt_or_le m r) ?_ Prf.hyp0
  let Δ := lt m r :: Γ
  have hmr : Δ ⊢[PRAAx] rationalLE (natCode (succ m)) (natCode r) := natCode_order (succ m) r Prf.hyp0
  have hsm : Δ ⊢[PRAAx] rationalLE (natCode (succ m)) (natCode m) :=
    transitive hmr (h.wk (ψ := lt m r))
  have hEqNat : Δ ⊢[PRAAx] succ m ≐ one + m :=
    (add_one_eq_succ m).eqSymm.eqTrans (add_comm m one)
  have hEq : Δ ⊢[PRAAx] natCode (succ m) ≐ add (natCode one) (natCode m) :=
    (natCode_congr hEqNat).eqTrans (natCode_add one m).eqSymm
  have hAddLe : Δ ⊢[PRAAx] rationalLE (add (natCode one) (natCode m)) (natCode m) :=
    rationalLE_congr hEq (.eqRefl _) hsm
  have hAddNeg : Δ ⊢[PRAAx] rationalLE (add (add (natCode one) (natCode m)) (negative (natCode m)))
      (add (natCode m) (negative (natCode m))) :=
    add_monotone _ _ _ _ hAddLe (reflexive (negative (natCode m)))
  have hLHS : Δ ⊢[PRAAx] rationalEq (add (add (natCode one) (natCode m)) (negative (natCode m)))
      (natCode one) := by
    have a1 := add_associative (Γ := Δ) (natCode one) (natCode m) (negative (natCode m))
    have a2 : Δ ⊢[PRAAx] add (natCode one) (subtract (natCode m) (natCode m)) ≐
        add (natCode one) scalarZero :=
      add_congr (.eqRefl _) (subtract_self (natCode m))
    have a3 := add_zero_right (Γ := Δ) (natCode one)
    exact rationalEq_trans (rationalEq_of_eq ((a1.eqTrans a2).eqTrans a3))
      (rationalEq_recode (natCode one))
  have hLe0 : Δ ⊢[PRAAx] rationalLE (natCode one) scalarZero :=
    rationalLE_of_rationalEq hLHS (rationalEq_of_eq (subtract_self (natCode m))) hAddNeg
  exact not_positive_of_le_zero hLe0 positive_natCode_one

theorem natCode_inj {r m : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (natCode r) (natCode m)) : Γ ⊢[PRAAx] r ≐ m :=
  le_antisymm (le_of_natCode_le (eq_le h)) (le_of_natCode_le (eq_le (rationalEq_symm h)))

theorem metricGram_rank_le_dim (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] le r m := by
  let Q := metricComplementProjector G V m r
  have hQ2 := metricComplement_idempotent G V m r hGramNZ
  have hQSA : Γ ⊢[PRAAx] selfAdjoint G Q m := metricComplement_self_adjoint G V m r hGsym hGramNZ
  have hGnz : Γ ⊢[PRAAx] nonzero (determinant G m) := symmetric_positive_nonzero G m hGsym hGpos
  have hTrSq : Γ ⊢[PRAAx] matTrace (matMul Q Q m m m) m ≐ hsNormSq G G Q m m :=
    matTrace_selfAdjoint_sq_eq_hsNormSq G Q m hGnz hQSA
  have hTrEq : Γ ⊢[PRAAx] matTrace Q m ≐ hsNormSq G G Q m m :=
    (matTrace_congr_matEq hQ2).eqSymm.eqTrans hTrSq
  have hQnn : Γ ⊢[PRAAx] rationalLE scalarZero (matTrace Q m) :=
    rationalLE_congr (.eqRefl _) hTrEq.eqSymm (hsNormSq_nonneg G G Q m m hGsym hGpos hGsym hGpos)
  have hSub : Γ ⊢[PRAAx] matTrace Q m ≐ subtract (natCode m) (natCode r) :=
    metricComplement_trace G V m r hGramNZ
  have hDiffNN : Γ ⊢[PRAAx] rationalLE scalarZero (subtract (natCode m) (natCode r)) :=
    rationalLE_congr (.eqRefl _) hSub hQnn
  have hAdded : Γ ⊢[PRAAx] rationalLE (add (natCode r) scalarZero)
      (add (natCode r) (subtract (natCode m) (natCode r))) :=
    add_monotone (natCode r) (natCode r) scalarZero (subtract (natCode m) (natCode r))
      (reflexive (natCode r)) hDiffNN
  have hL : Γ ⊢[PRAAx] rationalEq (add (natCode r) scalarZero) (natCode r) :=
    rationalEq_trans (rationalEq_of_eq (add_zero_right (natCode r)))
      (rationalEq_recode (natCode r))
  have hR : Γ ⊢[PRAAx] rationalEq (add (natCode r) (subtract (natCode m) (natCode r))) (natCode m) :=
    rationalEq_trans (rationalEq_of_eq (add_subtract_cancel_left (natCode r) (natCode m)))
      (rationalEq_recode (natCode m))
  have hLeNat : Γ ⊢[PRAAx] rationalLE (natCode r) (natCode m) :=
    rationalLE_of_rationalEq hL hR hAdded
  exact le_of_natCode_le hLeNat

/-- Universal formula asserting all entries `v_{i,0}` (`i < m`) vanish rationally. -/
def vecZero (v m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ rationalEq (cell (Syn.shift v) (var 0) zero) scalarZero)

ipra_subst vecZero [subst_rationalEq, subst_cell, subst_scalarZero, Syn.subst_shift, Syn.shift_subst,
  PTm.subst_zero]

private def vecZeroB {k : ℕ} (v m : PTm k) : BFm k :=
  .all m (rationalEqB (cell (Syn.shift v) (var 0) zero) scalarZero)

private theorem formula_vecZeroB {k : ℕ} (v m : PTm k) :
    formula (vecZeroB v m) = vecZero v m := rfl

theorem quadForm_pos_of_nonzero_entry (G v m i : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] lt i m) (hnz : Γ ⊢[PRAAx] nonzero (cell v i zero)) :
    Γ ⊢[PRAAx] positive (quadForm G v m) := by
  have hBox := short_vector_coord_box_bound G v m i hSym hPos hi
  have hSqPos := positive_square_of_nonzero hnz
  have hMulPos : Γ ⊢[PRAAx] positive (multiply (quadForm G v m) (cell (ratInv G m) i i)) :=
    positive_of_le_pos hSqPos hBox
  have hInvDiag : Γ ⊢[PRAAx] positive (cell (ratInv G m) i i) :=
    (pd_diag_positive G m i hSym hPos hi).andE₂
  exact positive_left_of_mul_pos hMulPos hInvDiag

theorem quadForm_pos_or_vecZero (G v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] vecZero v m ⋎ positive (quadForm G v m) := by
  let G₁ := Syn.shift G
  let v₁ := Syn.shift v
  let m₁ := Syn.shift m
  let posB : BFm (n + 1) :=
    BFm.lt (numeratorOf (quadForm G₁ v₁ m₁)).neg (numeratorOf (quadForm G₁ v₁ m₁)).pos
  let fullB : BFm (n + 1) := .imp (BFm.le (var 0) m₁) (.or (vecZeroB v₁ (var 0)) posB)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ vecZero v₁ (var 0) ⋎ positive (quadForm G₁ v₁ m₁)
  have hform : formula fullB = invFm := rfl
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) fullB hform ?_ ?_
    · dsimp only [invFm, G₁, v₁, m₁]
      ipra_ind_simp [subst_le, subst_vecZero, subst_positive, subst_quadForm, subst_inst_shift]
      refine .impI (.orI₁ ?_)
      unfold vecZero
      refine .allI (.impI ?_)
      have h : (lt (var 0) (Syn.shift (zero : PTm n)) :: (le zero m :: Γ).map Fm.shift) ⊢[PRAAx]
          lt (var 0) zero := by
        simpa only [shift_zero_eq] using Prf.hyp0
      exact lt_zero_absurd h
    · dsimp only [invFm, G₁, v₁, m₁]
      ipra_ind_simp [subst_le, subst_vecZero, subst_positive, subst_quadForm, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := lt t m₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t m₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] vecZero v₁ t ⋎ positive (quadForm G₁ v₁ m₁) :=
        Prf.hyp1.impE (le_of_lt ht)
      have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift.wk.wk
      have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift.wk.wk
      refine .orE ih ?_ (.orI₂ Prf.hyp0)
      let Δ₁ := vecZero v₁ t :: Δ
      refine .orE (lt_or_le (zabs (numeratorOf (cell v₁ t zero))) one) ?_ ?_
      · refine .orI₁ ?_
        have hzabs : (lt (zabs (numeratorOf (cell v₁ t zero))) one :: Δ₁) ⊢[PRAAx]
            zabs (numeratorOf (cell v₁ t zero)) ≐ zero := lt_one_eq_zero Prf.hyp0
        have hzt : (lt (zabs (numeratorOf (cell v₁ t zero))) one :: Δ₁) ⊢[PRAAx]
            rationalEq (cell v₁ t zero) scalarZero := rationalEq_zero_of_zabs_eq_zero hzabs
        unfold vecZero
        refine .allI (.impI ?_)
        let k : PTm (n + 2) := var 0
        let t₂ := Syn.shift t
        let v₂ := Syn.shift v₁
        let Δ₂ := lt k (Syn.shift (succ t)) ::
          (lt (zabs (numeratorOf (cell v₁ t zero))) one :: Δ₁).map Fm.shift
        have hk' : Δ₂ ⊢[PRAAx] lt k (succ t₂) := by
          simpa only [Δ₂, k, t₂, Syn.shift, PTm.subst_succ] using Prf.hyp0
        refine .orE (lt_succ_cases hk') ?_ ?_
        · let hprev : (lt k t₂ :: Δ₂) ⊢[PRAAx] vecZero v₂ t₂ := by
            have h0 : Δ₁ ⊢[PRAAx] vecZero v₁ t := Prf.hyp0
            have h1 : (lt (zabs (numeratorOf (cell v₁ t zero))) one :: Δ₁) ⊢[PRAAx] vecZero v₁ t :=
              h0.wk
            simpa only [Δ₂, Δ₁, v₂, t₂, Fm.shift, Syn.shift, subst_vecZero] using h1.shift.wk.wk
          unfold vecZero at hprev
          have hE := hprev.allE k
          simp only [k, v₂, t₂, Fm.subst_imp, subst_lt, subst_rationalEq,
            subst_cell, subst_scalarZero, subst_inst_shift, Syn.subst_var, Syn.inst_zero,
            PTm.subst_zero] at hE
          exact hE.impE Prf.hyp0
        · have hzt' : ((k ≐ t₂) :: Δ₂) ⊢[PRAAx] rationalEq (cell v₂ t₂ zero) scalarZero := by
            simpa only [Δ₂, Δ₁, v₂, t₂, Fm.shift, Syn.shift, subst_rationalEq, subst_cell,
              subst_scalarZero, PTm.subst_zero] using
              (hzt.shift.wk (ψ := lt k (Syn.shift (succ t)))).wk (ψ := k ≐ t₂)
          exact rationalEq_congr
            (cell_congr (.eqRefl _) (Prf.hyp0 : ((k ≐ t₂) :: Δ₂) ⊢[PRAAx] k ≐ t₂).eqSymm (.eqRefl _))
            (.eqRefl _) hzt'
      · refine .orI₂ ?_
        exact quadForm_pos_of_nonzero_entry G₁ v₁ m₁ t hGsym₁.wk.wk hGpos₁.wk.wk ht.wk.wk Prf.hyp0
  have hm := hall.allE m
  simp only [invFm, G₁, v₁, m₁, Fm.subst_imp, subst_le, Fm.subst_or, subst_vecZero,
    subst_positive, subst_quadForm, subst_inst_shift, Syn.subst_var, Syn.inst_zero] at hm
  exact hm.impE (le_refl m)

theorem quadForm_zero_iff_vecZero (G v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] Fm.iff (rationalEq (quadForm G v m) scalarZero) (vecZero v m) := by
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := rationalEq (quadForm G v m) scalarZero :: Γ
    refine .orE (quadForm_pos_or_vecZero G v m hSym.wk hPos.wk) Prf.hyp0 ?_
    have hz : (positive (quadForm G v m) :: Δ) ⊢[PRAAx] rationalEq (quadForm G v m) scalarZero :=
      (Prf.hyp0 : Δ ⊢[PRAAx] _).wk
    exact not_positive_of_rationalEq_zero hz Prf.hyp0
  · let Δ := vecZero v m :: Γ
    have hv : Δ ⊢[PRAAx] matEq v (zeroMat m one) m one := by
      refine matEq_intro v (zeroMat m one) m one ?_
      let v₂ := Syn.shift (Syn.shift v)
      let m₂ := Syn.shift (Syn.shift m)
      let Δ₂ := lt (var 0) (Syn.shift (Syn.shift (one : PTm n))) :: lt (var 1) m₂ ::
        Δ.map (Fm.shift ∘ Fm.shift)
      have hj0 : Δ₂ ⊢[PRAAx] (var 0) ≐ zero := by
        have hlt1 : Δ₂ ⊢[PRAAx] lt (var 0) one := by
          simpa only [Δ₂, shift_one_eq] using Prf.hyp0
        exact lt_one_eq_zero hlt1
      have hv_at : Δ₂ ⊢[PRAAx] rationalEq (cell v₂ (var 1) zero) scalarZero := by
        have hvv : Δ₂ ⊢[PRAAx] vecZero v₂ m₂ := by
          simpa only [Δ₂, v₂, m₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
            subst_vecZero] using (Prf.hyp0 : Δ ⊢[PRAAx] vecZero v m).shift.shift.wk.wk
        unfold vecZero at hvv
        have hE := hvv.allE (var 1)
        simp only [v₂, m₂, Fm.subst_imp, subst_lt, subst_rationalEq, subst_cell,
          subst_scalarZero, subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_zero] at hE
        exact hE.impE Prf.hyp1
      have hj1 : Δ₂ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift (one : PTm n))) := Prf.hyp0
      have hz := zeroMat_at (Γ := Δ₂) m₂ (Syn.shift (Syn.shift (one : PTm n))) (var 1) (var 0) Prf.hyp1 hj1
      have heq := rationalEq_trans
        (rationalEq_of_eq (cell_congr (.eqRefl v₂) (.eqRefl (var 1)) hj0))
        (rationalEq_trans hv_at (rationalEq_of_eq hz.eqSymm))
      simpa only [Δ₂, v₂, m₂, Syn.shift, subst_zeroMat] using heq
    have hM := matMul_congr_right (matMul (transpose v m one) G one m m) one m one hv
    have hZ := matEq_trans hM (matMul_zero_right one m one (matMul (transpose v m one) G one m m))
    have h0 := matEq_at hZ zero_lt_one zero_lt_one
    have hz0 := zeroMat_at (Γ := Δ) one one zero zero zero_lt_one zero_lt_one
    exact rationalEq_trans h0 (rationalEq_of_eq hz0)

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem matSub_add_cancel (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd A B M N) B M N) A M N := by
  unfold matSub
  exact matEq_trans (matAdd_assoc A B (matNeg B M N) M N)
    (matEq_trans (matAdd_congr_matEq (matEq_refl A M N) (matAdd_neg_cancel B M N))
      (matAdd_zero_right A M N))

private theorem congrSubMat {A A' r0 c0 M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0 c0 M N := by
  ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [h, .eqRefl r0, .eqRefl c0, .eqRefl M, .eqRefl N] using [subst_subMat]

private theorem add_lt_add_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (c + a) (c + b) :=
  le_congr (add_succ c a) (.eqRefl (c + b)) (add_le_add_left c h)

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
    simpa only [Δ, r1₂, M₂, M0₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add] using hr.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] le (c1₂ + N₂) N0₂ := by
    simpa only [Δ, c1₂, N₂, N0₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add] using hc.shift.shift.wk.wk
  have e1 := subMat_at (Γ := Δ) (subMat A₂ r0₂ c0₂ M0₂ N0₂) r1₂ c1₂ M₂ N₂ (var 1) (var 0)
    Prf.hyp1 Prf.hyp0
  have e2 := subMat_at (Γ := Δ) A₂ r0₂ c0₂ M0₂ N0₂ (r1₂ + var 1) (c1₂ + var 0)
    (le_trans (add_lt_add_left r1₂ Prf.hyp1) hr₂)
    (le_trans (add_lt_add_left c1₂ Prf.hyp0) hc₂)
  have e3 := subMat_at (Γ := Δ) A₂ (r0₂ + r1₂) (c0₂ + c1₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have eq := e1.eqTrans (e2.eqTrans ((cell_congr (.eqRefl A₂)
    (add_assoc r0₂ r1₂ (var 1)).eqSymm (add_assoc c0₂ c1₂ (var 0)).eqSymm).eqTrans e3.eqSymm))
  simpa only [Δ, A₂, r0₂, c0₂, M0₂, N0₂, r1₂, c1₂, M₂, N₂, Syn.shift, subst_subMat, PTm.subst_add] using
    rationalEq_of_eq eq

private theorem subMat_matMul (A B r0 c0 R C M K N : PTm n)
    (hR : Γ ⊢[PRAAx] le (r0 + R) M) (hC : Γ ⊢[PRAAx] le (c0 + C) N) :
    Γ ⊢[PRAAx] matEq (subMat (matMul A B M K N) r0 c0 R C)
      (matMul (subMat A r0 zero R K) (subMat B zero c0 K C) R K C) R C := by
  have hr := matMul_subMat_rows A B r0 R M K N hR
  have hc := matMul_subMat_cols (subMat A r0 zero R K) B R K c0 C N hC
  have hSub := matEq_subMat (le_congr (zero_add R).eqSymm (.eqRefl R) (le_refl R)) hC (matEq_symm hr)
  have hNest := matEq_subMat_subMat (A := matMul A B M K N)
    (r0 := r0) (c0 := zero) (M0 := R) (N0 := N) (r1 := zero) (c1 := c0) (M := R) (N := C)
    (le_congr (zero_add R).eqSymm (.eqRefl R) (le_refl R)) hC
  refine matEq_trans ?_ (matEq_symm hc)
  have e : Γ ⊢[PRAAx] subMat (matMul A B M K N) (r0 + zero) (zero + c0) R C ≐
      subMat (matMul A B M K N) r0 c0 R C := by
    ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl (matMul A B M K N), add_zero r0, zero_add c0, .eqRefl R, .eqRefl C]
      using [subst_subMat]
  exact matEq_congr e (.eqRefl _) (.eqRefl R) (.eqRefl C) (matEq_trans (matEq_symm hNest) hSub)

private theorem subMat_zero_zero_symmetric (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q)) :
    Γ ⊢[PRAAx] symmetric (subMat M zero zero p p) p := by
  refine symmetric_of_matEq_transpose (matEq_intro _ _ p p ?_)
  let M₂ := Syn.shift (Syn.shift M)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j p₂ :: lt i p₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i p₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j p₂ := Prf.hyp0
  have hip : Δ ⊢[PRAAx] lt i (p₂ + q₂) := le_trans hi (le_add_right p₂ q₂)
  have hjp : Δ ⊢[PRAAx] lt j (p₂ + q₂) := le_trans hj (le_add_right p₂ q₂)
  have hSym₂ : Δ ⊢[PRAAx] symmetric M₂ (p₂ + q₂) := by
    simpa only [Δ, M₂, p₂, q₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_symmetric, PTm.subst_add] using hSym.shift.shift.wk.wk
  have ht := transpose_lookup (subMat M₂ zero zero p₂ p₂) p₂ p₂ i j hi hj
  have hs1 := subMat_zero_at M₂ p₂ p₂ j i hj hi
  have hs2 := subMat_zero_at M₂ p₂ p₂ i j hi hj
  have hMji := symmetric_at hSym₂ hjp hip
  have hfin := rationalEq_trans (rationalEq_of_eq (ht.eqTrans hs1))
    (rationalEq_trans hMji (rationalEq_of_eq hs2.eqSymm))
  simpa only [Δ, M₂, p₂, Syn.shift, subst_transpose, subst_subMat, PTm.subst_zero] using hfin

private theorem transpose_diagMat (p d : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (diagMat p d) p p) (diagMat p d) p p := by
  refine matEq_intro _ _ p p ?_
  let p₂ := Syn.shift (Syn.shift p)
  let d₂ := Syn.shift (Syn.shift d)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j p₂ :: lt i p₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i p₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j p₂ := Prf.hyp0
  have ht := transpose_lookup (diagMat p₂ d₂) p₂ p₂ i j hi hj
  refine .orE (eq_or_ne i j) ?_ ?_
  · have hD1 := diagMat_diag p₂ d₂ j i hj.wk hi.wk Prf.hyp0.eqSymm
    have hD2 := diagMat_diag p₂ d₂ i j hi.wk hj.wk Prf.hyp0
    have hE := Foundations.SequenceComposition.entry_congr (.eqRefl d₂)
      (Prf.hyp0 : ((i ≐ j) :: Δ) ⊢[PRAAx] i ≐ j).eqSymm
    have h1 := (ht.wk.eqTrans hD1).eqTrans (hE.eqTrans hD2.eqSymm)
    simpa only [Δ, p₂, d₂, Syn.shift, subst_transpose, subst_diagMat] using rationalEq_of_eq h1
  · have hne : (neg (i ≐ j) :: Δ) ⊢[PRAAx] neg (j ≐ i) :=
      .impI (Prf.hyp1.impE Prf.hyp0.eqSymm)
    have hD1 := diagMat_off p₂ d₂ j i hj.wk hi.wk hne
    have hD2 := diagMat_off p₂ d₂ i j hi.wk hj.wk Prf.hyp0
    have h1 := (ht.wk.eqTrans hD1).eqTrans hD2.eqSymm
    simpa only [Δ, p₂, d₂, Syn.shift, subst_transpose, subst_diagMat] using rationalEq_of_eq h1

private theorem transpose_subMat (A M N c0 C : PTm n)
    (hC : Γ ⊢[PRAAx] le (c0 + C) N) :
    Γ ⊢[PRAAx] matEq (subMat (transpose A M N) c0 zero C M)
      (transpose (subMat A zero c0 M C) M C) C M := by
  refine matEq_intro _ _ C M ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let c0₂ := Syn.shift (Syn.shift c0)
  let C₂ := Syn.shift (Syn.shift C)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j M₂ :: lt i C₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i C₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j M₂ := Prf.hyp0
  have hC₂ : Δ ⊢[PRAAx] le (c0₂ + C₂) N₂ := by
    simpa only [Δ, c0₂, C₂, N₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_le, PTm.subst_add] using hC.shift.shift.wk.wk
  have hci : Δ ⊢[PRAAx] lt (c0₂ + i) N₂ := le_trans (add_lt_add_left c0₂ hi) hC₂
  have hs1 := subMat_at (transpose A₂ M₂ N₂) c0₂ zero C₂ M₂ i j hi hj
  have ht1 := transpose_lookup A₂ M₂ N₂ (c0₂ + i) (zero + j) hci
    (le_congr (congrSucc (zero_add j).eqSymm) (.eqRefl M₂) hj)
  have ht2 := transpose_lookup (subMat A₂ zero c0₂ M₂ C₂) M₂ C₂ i j hi hj
  have hs2 := subMat_at A₂ zero c0₂ M₂ C₂ j i hj hi
  have h1 := hs1.eqTrans (ht1.eqTrans (cell_congr (.eqRefl A₂) (zero_add j) (.eqRefl (c0₂ + i))))
  have h2 := ht2.eqTrans (hs2.eqTrans (cell_congr (.eqRefl A₂) (zero_add j) (.eqRefl (c0₂ + i))))
  have hfin := rationalEq_of_eq (h1.eqTrans h2.eqSymm)
  simpa only [Δ, A₂, M₂, N₂, c0₂, C₂, Syn.shift, subst_subMat, subst_transpose,
    PTm.subst_zero] using hfin

private theorem pivot_subMat_prefix (M p q : PTm n)
    (hPosOr : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p ⋎ positivePivots M (p + q)) :
    Γ ⊢[PRAAx]
      .all (le (var 0) (Syn.shift p) ⟶
        matEq (subMat (residual (Syn.shift M) (Syn.shift p + Syn.shift q) (var 0))
            zero zero (Syn.shift p) (Syn.shift p))
          (residual (subMat (Syn.shift M) zero zero (Syn.shift p) (Syn.shift p))
            (Syn.shift p) (var 0))
          (Syn.shift p) (Syn.shift p)) := by
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let M11₁ := subMat M₁ zero zero p₁ p₁
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) p₁)
      (matEqB (subMat (residual M₁ (p₁ + q₁) (var 0)) zero zero p₁ p₁)
        (residual M11₁ p₁ (var 0)) p₁ p₁)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) p₁ ⟶
      matEq (subMat (residual M₁ (p₁ + q₁) (var 0)) zero zero p₁ p₁)
        (residual M11₁ p₁ (var 0)) p₁ p₁
  have hform : formula invB = invFm := rfl
  refine induction_of_formula (P := invFm) invB hform ?_ ?_
  · dsimp only [invFm, M₁, p₁, q₁, M11₁]
    ipra_ind_simp [subst_le, subst_matEq, subst_subMat, subst_residual, subst_inst_shift]
    refine .impI ?_
    have h0M := residual_zero (Γ := le zero p :: Γ) M (p + q)
    have h0S := residual_zero (Γ := le zero p :: Γ) (subMat M zero zero p p) p
    exact matEq_congr (congrSubMat h0M.eqSymm) h0S.eqSymm (.eqRefl p) (.eqRefl p) (matEq_refl _ _ _)
  · dsimp only [invFm, M₁, p₁, q₁, M11₁]
    ipra_ind_simp [subst_le, subst_matEq, subst_subMat, subst_residual, subst_repl_shift]
    refine .impI ?_
    let t : PTm (n + 1) := var 0
    let Δ := lt t p₁ :: invFm :: Γ.map Fm.shift
    have ht : Δ ⊢[PRAAx] lt t p₁ := Prf.hyp0
    have ih : Δ ⊢[PRAAx]
        matEq (subMat (residual M₁ (p₁ + q₁) t) zero zero p₁ p₁) (residual M11₁ p₁ t) p₁ p₁ :=
      Prf.hyp1.impE (le_of_lt ht)
    have hOr₁ : Δ ⊢[PRAAx] positivePivots M11₁ p₁ ⋎ positivePivots M₁ (p₁ + q₁) := by
      simpa only [Δ, M11₁, M₁, p₁, q₁, Fm.shift, Syn.shift, Fm.subst_or, subst_positivePivots,
        subst_subMat, PTm.subst_zero, PTm.subst_add] using hPosOr.shift.wk.wk
    have hnz : Δ ⊢[PRAAx] nonzero (cell (residual M11₁ p₁ t) t t) := by
      refine .orE hOr₁ ?_ ?_
      · exact positive_nonzero (positive_pivot_at Prf.hyp0 ht.wk)
      · have hPosM : (positivePivots M₁ (p₁ + q₁) :: Δ) ⊢[PRAAx] positive (pivot M₁ (p₁ + q₁) t) :=
          positive_pivot_at Prf.hyp0 (le_trans ht.wk (le_add_right p₁ q₁))
        have hs0 := subMat_zero_at (Γ := positivePivots M₁ (p₁ + q₁) :: Δ)
          (residual M₁ (p₁ + q₁) t) p₁ p₁ t t ht.wk ht.wk
        have hEq := rationalEq_trans (rationalEq_of_eq hs0.eqSymm) (matEq_at ih.wk ht.wk ht.wk)
        exact positive_nonzero (positive_of_rationalEq hPosM hEq)
    have hStepEq : Δ ⊢[PRAAx]
        matEq (subMat (schurStep (residual M₁ (p₁ + q₁) t) (p₁ + q₁) t) zero zero p₁ p₁)
          (schurStep (residual M11₁ p₁ t) p₁ t) p₁ p₁ := by
      refine matEq_intro _ _ p₁ p₁ ?_
      let M₃ := Syn.shift (Syn.shift M₁)
      let M11₃ := Syn.shift (Syn.shift M11₁)
      let p₃ := Syn.shift (Syn.shift p₁)
      let q₃ := Syn.shift (Syn.shift q₁)
      let t₃ := Syn.shift (Syn.shift t)
      let i : PTm (n + 3) := var 1
      let j : PTm (n + 3) := var 0
      let Δ₂ := lt j p₃ :: lt i p₃ :: Δ.map (Fm.shift ∘ Fm.shift)
      have hi : Δ₂ ⊢[PRAAx] lt i p₃ := Prf.hyp1
      have hj : Δ₂ ⊢[PRAAx] lt j p₃ := Prf.hyp0
      have hiN : Δ₂ ⊢[PRAAx] lt i (p₃ + q₃) := le_trans hi (le_add_right p₃ q₃)
      have hjN : Δ₂ ⊢[PRAAx] lt j (p₃ + q₃) := le_trans hj (le_add_right p₃ q₃)
      have ht₂ : Δ₂ ⊢[PRAAx] lt t₃ p₃ := by
        simpa only [Δ₂, t₃, p₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_lt]
          using ht.shift.shift.wk.wk
      have ih₂ : Δ₂ ⊢[PRAAx]
          matEq (subMat (residual M₃ (p₃ + q₃) t₃) zero zero p₃ p₃) (residual M11₃ p₃ t₃) p₃ p₃ := by
        simpa only [Δ₂, M₃, M11₃, p₃, q₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_matEq, subst_subMat, subst_residual, PTm.subst_zero, PTm.subst_add] using
          ih.shift.shift.wk.wk
      have hnz₂ : Δ₂ ⊢[PRAAx] nonzero (cell (residual M11₃ p₃ t₃) t₃ t₃) := by
        simpa only [Δ₂, M11₃, p₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_nonzero, subst_cell, subst_residual] using hnz.shift.shift.wk.wk
      have hSM := schur_step_cell (residual M₃ (p₃ + q₃) t₃) (p₃ + q₃) t₃ i j hiN hjN
      have hSS := schur_step_cell (residual M11₃ p₃ t₃) p₃ t₃ i j hi hj
      have hSubAt := subMat_zero_at (schurStep (residual M₃ (p₃ + q₃) t₃) (p₃ + q₃) t₃) p₃ p₃ i j hi hj
      have eij := rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M₃ (p₃ + q₃) t₃) p₃ p₃ i j hi hj).eqSymm)
        (matEq_at ih₂ hi hj)
      have eti := rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M₃ (p₃ + q₃) t₃) p₃ p₃ t₃ i ht₂ hi).eqSymm)
        (matEq_at ih₂ ht₂ hi)
      have etj := rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M₃ (p₃ + q₃) t₃) p₃ p₃ t₃ j ht₂ hj).eqSymm)
        (matEq_at ih₂ ht₂ hj)
      have ett := rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M₃ (p₃ + q₃) t₃) p₃ p₃ t₃ t₃ ht₂ ht₂).eqSymm)
        (matEq_at ih₂ ht₂ ht₂)
      have hnzM := nonzero_of_rationalEq hnz₂ ett
      have hdiv := divide_rationalEq_congr hnzM (rationalEq_of_eq (multiply_rationalEq_congr eti etj)) ett
      have hsub := subtract_rationalEq_congr eij hdiv
      have hfin : Δ₂ ⊢[PRAAx] rationalEq
          (cell (subMat (schurStep (residual M₃ (p₃ + q₃) t₃) (p₃ + q₃) t₃) zero zero p₃ p₃) i j)
          (cell (schurStep (residual M11₃ p₃ t₃) p₃ t₃) i j) :=
        rationalEq_of_eq ((hSubAt.eqTrans hSM).eqTrans (hsub.eqTrans hSS.eqSymm))
      simpa only [Δ₂, M₃, M11₃, p₃, q₃, t₃, Syn.shift, subst_subMat, subst_schurStep, subst_residual,
        PTm.subst_zero, PTm.subst_add] using hfin
    have hsM := residual_succ (Γ := Δ) M₁ (p₁ + q₁) t
    have hsS := residual_succ (Γ := Δ) M11₁ p₁ t
    exact matEq_congr (congrSubMat hsM.eqSymm) hsS.eqSymm (.eqRefl p₁) (.eqRefl p₁) hStepEq

private theorem pivot_prefix_eq (M p q t : PTm n)
    (hPosOr : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p ⋎ positivePivots M (p + q))
    (ht : Γ ⊢[PRAAx] lt t p) :
    Γ ⊢[PRAAx] rationalEq (pivot M (p + q) t) (pivot (subMat M zero zero p p) p t) := by
  have hall := pivot_subMat_prefix M p q hPosOr
  have hm := hall.allE t
  simp only [Fm.subst_imp, subst_le, subst_matEq, subst_subMat, subst_residual,
    subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_zero, PTm.subst_add] at hm
  have hME := hm.impE (le_of_lt ht)
  exact rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M (p + q) t) p p t t ht ht).eqSymm)
    (matEq_at hME ht ht)

private theorem positivePivots_prefix_of_sum (M p q : PTm n)
    (hPos : Γ ⊢[PRAAx] positivePivots M (p + q)) :
    Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p := by
  unfold positivePivots
  refine .allI (.impI ?_)
  let k : PTm (n + 1) := var 0
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let Δ := lt k p₁ :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k p₁ := Prf.hyp0
  have hPos₁ : Δ ⊢[PRAAx] positivePivots M₁ (p₁ + q₁) := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_positivePivots, PTm.subst_add] using
      hPos.shift.wk
  have hPivM := positive_pivot_at hPos₁ (le_trans hk (le_add_right p₁ q₁))
  have hEq := pivot_prefix_eq M₁ p₁ q₁ k (.orI₂ hPos₁) hk
  simpa only [Δ, M₁, p₁, k, Syn.shift, subst_subMat, PTm.subst_zero] using
    positive_of_rationalEq hPivM hEq

private theorem positive_pivot_sum_lt (M p q k : PTm n)
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p)
    (hk : Γ ⊢[PRAAx] lt k p) :
    Γ ⊢[PRAAx] positive (pivot M (p + q) k) := by
  have hPiv1 := positive_pivot_at hPos1 hk
  have hEq := pivot_prefix_eq M p q k (.orI₁ hPos1) hk
  exact positive_of_rationalEq hPiv1 (rationalEq_symm hEq)

private theorem residual_zero_row_prefix (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p) :
    Γ ⊢[PRAAx]
      .all (le (var 0) (Syn.shift p) ⟶
        matEq (subMat (residual (Syn.shift M) (Syn.shift p + Syn.shift q) (var 0))
            zero zero (var 0) (Syn.shift p + Syn.shift q))
          (zeroMat (var 0) (Syn.shift p + Syn.shift q)) (var 0) (Syn.shift p + Syn.shift q)) := by
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let N₁ := p₁ + q₁
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) p₁)
      (matEqB (subMat (residual M₁ N₁ (var 0)) zero zero (var 0) N₁) (zeroMat (var 0) N₁) (var 0) N₁)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) p₁ ⟶
      matEq (subMat (residual M₁ N₁ (var 0)) zero zero (var 0) N₁) (zeroMat (var 0) N₁) (var 0) N₁
  have hform : formula invB = invFm := rfl
  refine induction_of_formula (P := invFm) invB hform ?_ ?_
  · dsimp only [invFm, M₁, p₁, q₁, N₁]
    ipra_ind_simp [subst_le, subst_matEq, subst_subMat, subst_residual, subst_zeroMat, subst_inst_shift]
    refine .impI ?_
    exact matEq_zero_rows _ _ _
  · dsimp only [invFm, M₁, p₁, q₁, N₁]
    ipra_ind_simp [subst_le, subst_matEq, subst_subMat, subst_residual, subst_zeroMat, subst_repl_shift]
    refine .impI ?_
    let t : PTm (n + 1) := var 0
    let Δ := le (succ t) p₁ :: invFm :: Γ.map Fm.shift
    have ht : Δ ⊢[PRAAx] lt t p₁ := Prf.hyp0
    have ih : Δ ⊢[PRAAx] matEq (subMat (residual M₁ N₁ t) zero zero t N₁) (zeroMat t N₁) t N₁ :=
      Prf.hyp1.impE (le_of_lt ht)
    have hSym₁ : Δ ⊢[PRAAx] symmetric M₁ N₁ := by
      simpa only [Δ, M₁, N₁, p₁, q₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add] using
        hSym.shift.wk.wk
    have hPos1₁ : Δ ⊢[PRAAx] positivePivots (subMat M₁ zero zero p₁ p₁) p₁ := by
      simpa only [Δ, M₁, p₁, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat,
        PTm.subst_zero] using hPos1.shift.wk.wk
    have hPivPos : Δ ⊢[PRAAx] positive (pivot M₁ N₁ t) :=
      positive_pivot_sum_lt M₁ p₁ q₁ t hPos1₁ ht
    have hPivNZ : Δ ⊢[PRAAx] nonzero (cell (residual M₁ N₁ t) t t) := positive_nonzero hPivPos
    have hResSym := residual_symmetric M₁ N₁ t hSym₁
    refine matEq_intro _ _ (succ t) N₁ ?_
    let M₃ := Syn.shift (Syn.shift M₁)
    let p₃ := Syn.shift (Syn.shift p₁)
    let q₃ := Syn.shift (Syn.shift q₁)
    let N₃ := p₃ + q₃
    let t₃ := Syn.shift (Syn.shift t)
    let i : PTm (n + 3) := var 1
    let j : PTm (n + 3) := var 0
    let Δ₂ := lt j N₃ :: lt i (succ t₃) :: Δ.map (Fm.shift ∘ Fm.shift)
    have hi : Δ₂ ⊢[PRAAx] lt i (succ t₃) := by
      simpa only [Δ₂, i, t₃, Syn.shift, PTm.subst_succ] using Prf.hyp1
    have hj : Δ₂ ⊢[PRAAx] lt j N₃ := by
      simpa only [Δ₂, j, N₃, p₃, q₃, Syn.shift, PTm.subst_add] using Prf.hyp0
    have ht₃ : Δ₂ ⊢[PRAAx] lt t₃ p₃ := by
      simpa only [Δ₂, t₃, p₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_lt]
        using ht.shift.shift.wk.wk
    have htN₃ : Δ₂ ⊢[PRAAx] lt t₃ N₃ := le_trans ht₃ (le_add_right p₃ q₃)
    have ih₂ : Δ₂ ⊢[PRAAx]
        matEq (subMat (residual M₃ N₃ t₃) zero zero t₃ N₃) (zeroMat t₃ N₃) t₃ N₃ := by
      simpa only [Δ₂, M₃, N₃, N₁, p₃, q₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_matEq, subst_subMat, subst_residual, subst_zeroMat, PTm.subst_zero, PTm.subst_add] using
        ih.shift.shift.wk.wk
    have hnz₂ : Δ₂ ⊢[PRAAx] nonzero (cell (residual M₃ N₃ t₃) t₃ t₃) := by
      simpa only [Δ₂, M₃, N₃, N₁, p₃, q₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_nonzero, subst_cell, subst_residual, PTm.subst_add] using hPivNZ.shift.shift.wk.wk
    have hSym₂ : Δ₂ ⊢[PRAAx] symmetric (residual M₃ N₃ t₃) N₃ := by
      simpa only [Δ₂, M₃, N₃, N₁, p₃, q₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_symmetric, subst_residual, PTm.subst_add] using hResSym.shift.shift.wk.wk
    have hiN : Δ₂ ⊢[PRAAx] lt i N₃ := le_trans hi (le_trans ht₃ (le_add_right p₃ q₃))
    have hSubAt := subMat_zero_at (residual M₃ N₃ (succ t₃)) (succ t₃) N₃ i j hi hj
    have hResSucc := residual_succ (Γ := Δ₂) M₃ N₃ t₃
    have hSC := schur_step_cell (residual M₃ N₃ t₃) N₃ t₃ i j hiN hj
    have hzTarget : Δ₂ ⊢[PRAAx] cell (zeroMat (succ t₃) N₃) i j ≐ scalarZero :=
      zeroMat_at (succ t₃) N₃ i j hi hj
    have hEqZero : Δ₂ ⊢[PRAAx]
        rationalEq (cell (residual M₃ N₃ (succ t₃)) i j) scalarZero := by
      refine .orE (lt_succ_cases hi) ?_ ?_
      · let ΔL := lt i t₃ :: Δ₂
        have hil : ΔL ⊢[PRAAx] lt i t₃ := Prf.hyp0
        have heij : ΔL ⊢[PRAAx] rationalEq (cell (residual M₃ N₃ t₃) i j) scalarZero := by
          have hs := subMat_zero_at (residual M₃ N₃ t₃) t₃ N₃ i j hil hj.wk
          have hz := zeroMat_at (Γ := ΔL) t₃ N₃ i j hil hj.wk
          exact rationalEq_trans (rationalEq_of_eq hs.eqSymm)
            (rationalEq_trans (matEq_at ih₂.wk hil hj.wk) (rationalEq_of_eq hz))
        have heit : ΔL ⊢[PRAAx] rationalEq (cell (residual M₃ N₃ t₃) i t₃) scalarZero := by
          have hs := subMat_zero_at (residual M₃ N₃ t₃) t₃ N₃ i t₃ hil htN₃.wk
          have hz := zeroMat_at (Γ := ΔL) t₃ N₃ i t₃ hil htN₃.wk
          exact rationalEq_trans (rationalEq_of_eq hs.eqSymm)
            (rationalEq_trans (matEq_at ih₂.wk hil htN₃.wk) (rationalEq_of_eq hz))
        have heti : ΔL ⊢[PRAAx] rationalEq (cell (residual M₃ N₃ t₃) t₃ i) scalarZero :=
          rationalEq_trans (symmetric_at hSym₂.wk htN₃.wk (le_trans hil (le_of_lt htN₃.wk))) heit
        have hmul0 : ΔL ⊢[PRAAx] rationalEq
            (multiply (cell (residual M₃ N₃ t₃) t₃ i) (cell (residual M₃ N₃ t₃) t₃ j))
            scalarZero :=
          rationalEq_trans (rationalEq_of_eq (multiply_rationalEq_congr heti (rationalEq_refl _)))
            (rationalEq_of_eq (multiply_zero_left _))
        have hdiv0 : ΔL ⊢[PRAAx] rationalEq
            (divide (multiply (cell (residual M₃ N₃ t₃) t₃ i) (cell (residual M₃ N₃ t₃) t₃ j))
              (cell (residual M₃ N₃ t₃) t₃ t₃))
            scalarZero :=
          rationalEq_trans (divide_rationalEq_congr hnz₂.wk hmul0 (rationalEq_refl _))
            (rationalEq_of_eq (divide_zero_left _))
        have hsub0 : ΔL ⊢[PRAAx] rationalEq
            (subtract (cell (residual M₃ N₃ t₃) i j)
              (divide (multiply (cell (residual M₃ N₃ t₃) t₃ i) (cell (residual M₃ N₃ t₃) t₃ j))
                (cell (residual M₃ N₃ t₃) t₃ t₃)))
            scalarZero :=
          rationalEq_trans (rationalEq_of_eq (subtract_rationalEq_congr heij hdiv0))
            (rationalEq_of_eq (subtract_self scalarZero))
        exact rationalEq_trans
          (rationalEq_of_eq ((cell_congr hResSucc.wk (.eqRefl i) (.eqRefl j)).eqTrans hSC.wk)) hsub0
      · let ΔR := (i ≐ t₃) :: Δ₂
        have hiEq : ΔR ⊢[PRAAx] i ≐ t₃ := Prf.hyp0
        let a := cell (residual M₃ N₃ t₃) t₃ j
        let b := cell (residual M₃ N₃ t₃) t₃ t₃
        have hMul : ΔR ⊢[PRAAx] multiply (cell (residual M₃ N₃ t₃) t₃ i) a ≐ multiply a b :=
          (multiply_congr (cell_congr (.eqRefl _) (.eqRefl t₃) hiEq) (.eqRefl a)).eqTrans
            (multiply_commutative b a)
        have hDiv : ΔR ⊢[PRAAx] divide (multiply a b) b ≐ recode a :=
          ((divide_multiply_right a b b).eqTrans
            (multiply_congr (.eqRefl _) (divide_self b hnz₂.wk))).eqTrans (multiply_one_right _)
        have hDivEq := (divide_congr hMul (.eqRefl b)).eqTrans hDiv
        have hSubEq := rationalEq_trans
          (rationalEq_of_eq (subtract_rationalEq_congr
            (rationalEq_of_eq (cell_congr (.eqRefl _) hiEq (.eqRefl j)))
            (rationalEq_trans (rationalEq_of_eq hDivEq) (rationalEq_recode a))))
          (rationalEq_of_eq (subtract_self a))
        exact rationalEq_trans
          (rationalEq_of_eq ((cell_congr hResSucc.wk (.eqRefl i) (.eqRefl j)).eqTrans hSC.wk)) hSubEq
    have hfin := rationalEq_trans (rationalEq_of_eq hSubAt)
      (rationalEq_trans hEqZero (rationalEq_of_eq hzTarget.eqSymm))
    simpa only [Δ, Δ₂, invFm, M₁, p₁, q₁, N₁, t, M₃, N₃, p₃, q₃, t₃, i, j, Syn.shift,
      subst_subMat, subst_residual, subst_zeroMat, PTm.subst_zero, PTm.subst_add, PTm.subst_succ] using hfin

private theorem residual_zero_row_prefix_at (M p q t i j : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p)
    (ht : Γ ⊢[PRAAx] le t p) (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] rationalEq (cell (residual M (p + q) t) i j) scalarZero := by
  have hall := residual_zero_row_prefix M p q hSym hPos1
  have hm := hall.allE t
  simp only [Fm.subst_imp, subst_le, subst_matEq, subst_subMat, subst_residual, subst_zeroMat,
    subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_zero, PTm.subst_add] at hm
  have hME := hm.impE ht
  exact rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M (p + q) t) t (p + q) i j hi hj).eqSymm)
    (rationalEq_trans (matEq_at hME hi hj) (rationalEq_of_eq (zeroMat_at t (p + q) i j hi hj)))

private def schurStepSumBody : PTm 2 :=
  divide
    (multiply
      (cell (residual (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (var 0) (fstT (sndT (var 1))))
      (cell (residual (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (var 0) (sndT (sndT (var 1)))))
    (pivot (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0))

private def schurStepSum (M N t i j : PTm n) : PTm n :=
  RationalFiniteSum.sum schurStepSumBody t (pairT (pairT M N) (pairT i j))

ipra_subst schurStepSum [RationalFiniteSum.subst_sum, subst_pairT]

private theorem schurStepSum_term (M N k i j : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term schurStepSumBody k (pairT (pairT M N) (pairT i j)) ≐
      divide
        (multiply (cell (residual M N k) k i) (cell (residual M N k) k j))
        (pivot M N k) := by
  simp only [RationalFiniteSum.term, schurStepSumBody, inst2, subst_divide, subst_multiply, subst_cell,
    subst_residual, subst_pivot, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (divide (multiply (cell (residual (var 0) (var 1) (var 4)) (var 4) (var 2))
      (cell (residual (var 0) (var 1) (var 4)) (var 4) (var 3)))
      (pivot (var 0) (var 1) (var 4)) : PTm 5)
    with [(congrFst (fst_pair (pairT M N) (pairT i j))).eqTrans (fst_pair M N),
          (congrSnd (fst_pair (pairT M N) (pairT i j))).eqTrans (snd_pair M N),
          (congrFst (snd_pair (pairT M N) (pairT i j))).eqTrans (fst_pair i j),
          (congrSnd (snd_pair (pairT M N) (pairT i j))).eqTrans (snd_pair i j),
          .eqRefl k]
    using [subst_divide, subst_multiply, subst_cell, subst_residual, subst_pivot]

private theorem scalarZero_eq_integerCode_zero :
    Γ ⊢[PRAAx] (scalarZero : PTm n) ≐ RationalIntegerNormalization.integerCode (ZT.natLit 0) :=
  RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.natLit 0) one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_ofNat, ZT.toZ_mul, ZT.toZ_natLit, Q.mk_zero, Q.mk_one, map_zero, map_one]; ring))

private theorem sum_zero_eq_scalarZero (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] sum f zero x ≐ scalarZero :=
  (RationalFiniteSum.sum_zero f x).eqTrans scalarZero_eq_integerCode_zero.eqSymm

private theorem residual_telescoping_prefix (M p q t i j : PTm n)
    (ht : Γ ⊢[PRAAx] le t p) (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] rationalEq
      (add (schurStepSum M (p + q) t i j) (cell (residual M (p + q) t) i j))
      (cell M i j) := by
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let i₁ := Syn.shift i
  let j₁ := Syn.shift j
  let N₁ := p₁ + q₁
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) p₁)
      (rationalEqB (add (schurStepSum M₁ N₁ (var 0) i₁ j₁) (cell (residual M₁ N₁ (var 0)) i₁ j₁))
        (cell M₁ i₁ j₁))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) p₁ ⟶
      rationalEq (add (schurStepSum M₁ N₁ (var 0) i₁ j₁) (cell (residual M₁ N₁ (var 0)) i₁ j₁))
        (cell M₁ i₁ j₁)
  have hform : formula invB = invFm := rfl
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hform ?_ ?_
    · dsimp only [invFm, M₁, p₁, q₁, i₁, j₁, N₁]
      ipra_ind_simp [subst_le, subst_rationalEq, RationalArithmetic.subst_add, subst_schurStepSum,
        subst_cell, subst_residual, subst_inst_shift]
      refine .impI ?_
      have hs0 := sum_zero_eq_scalarZero (Γ := le zero p :: Γ) schurStepSumBody
        (pairT (pairT M (p + q)) (pairT i j))
      have hr0 := residual_zero (Γ := le zero p :: Γ) M (p + q)
      have ha : (le zero p :: Γ) ⊢[PRAAx]
          add (schurStepSum M (p + q) zero i j) (cell (residual M (p + q) zero) i j) ≐
            add scalarZero (cell M i j) :=
        add_congr hs0 (cell_congr hr0 (.eqRefl i) (.eqRefl j))
      exact rationalEq_trans (rationalEq_of_eq (ha.eqTrans (add_zero_left _))) (rationalEq_recode _)
    · dsimp only [invFm, M₁, p₁, q₁, i₁, j₁, N₁]
      ipra_ind_simp [subst_le, subst_rationalEq, RationalArithmetic.subst_add, subst_schurStepSum,
        subst_cell, subst_residual, subst_repl_shift]
      refine .impI ?_
      let s : PTm (n + 1) := var 0
      let Δ := lt s p₁ :: invFm :: Γ.map Fm.shift
      have hs : Δ ⊢[PRAAx] lt s p₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx]
          rationalEq (add (schurStepSum M₁ N₁ s i₁ j₁) (cell (residual M₁ N₁ s) i₁ j₁))
            (cell M₁ i₁ j₁) :=
        Prf.hyp1.impE (le_of_lt hs)
      have hi₁ : Δ ⊢[PRAAx] lt i₁ N₁ := by
        simpa only [Δ, i₁, N₁, p₁, q₁, Fm.shift, Syn.shift, subst_lt, PTm.subst_add] using
          hi.shift.wk.wk
      have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
        simpa only [Δ, j₁, N₁, p₁, q₁, Fm.shift, Syn.shift, subst_lt, PTm.subst_add] using
          hj.shift.wk.wk
      have hss := RationalFiniteSum.sum_succ (Γ := Δ) schurStepSumBody s (pairT (pairT M₁ N₁) (pairT i₁ j₁))
      have htm := schurStepSum_term (Γ := Δ) M₁ N₁ s i₁ j₁
      have hRes := residual_succ (Γ := Δ) M₁ N₁ s
      have hSC := schur_step_cell (residual M₁ N₁ s) N₁ s i₁ j₁ hi₁ hj₁
      let S := schurStepSum M₁ N₁ s i₁ j₁
      let T := divide (multiply (cell (residual M₁ N₁ s) s i₁) (cell (residual M₁ N₁ s) s j₁)) (pivot M₁ N₁ s)
      let R0 := cell (residual M₁ N₁ s) i₁ j₁
      let R1 := cell (residual M₁ N₁ (succ s)) i₁ j₁
      have hS1 : Δ ⊢[PRAAx] schurStepSum M₁ N₁ (succ s) i₁ j₁ ≐ add S T :=
        hss.eqTrans (add_congr (.eqRefl S) htm)
      have hR1 : Δ ⊢[PRAAx] R1 ≐ subtract R0 T :=
        (cell_congr hRes (.eqRefl i₁) (.eqRefl j₁)).eqTrans hSC
      have hAddSub : Δ ⊢[PRAAx] add T R1 ≐ recode R0 :=
        (add_congr (.eqRefl T) hR1).eqTrans
          ((add_commutative T (subtract R0 T)).eqTrans (add_subtract_cancel R0 T))
      have hReassoc : Δ ⊢[PRAAx] rationalEq
          (add (schurStepSum M₁ N₁ (succ s) i₁ j₁) R1) (add S R0) :=
        rationalEq_trans (rationalEq_of_eq (add_congr hS1 (.eqRefl R1)))
          (rationalEq_trans (rationalEq_of_eq (add_associative S T R1))
            (rationalEq_of_eq (add_rationalEq_congr (rationalEq_refl S)
              (rationalEq_trans (rationalEq_of_eq hAddSub) (rationalEq_recode R0)))))
      exact rationalEq_trans hReassoc ih
  have htHall := hall.allE t
  simp only [invFm, M₁, p₁, q₁, i₁, j₁, N₁, Fm.subst_imp, subst_le, subst_rationalEq,
    RationalArithmetic.subst_add, subst_schurStepSum, subst_cell, subst_residual, subst_inst_shift,
    Syn.subst_var, Syn.inst_zero, PTm.subst_add] at htHall
  exact htHall.impE ht

private def schurUnitRow (M N p : PTm n) : PTm n :=
  table
    (divide (cell (residual (fstT (var 2)) (sndT (var 2)) (var 0)) (var 0) (var 1))
      (pivot (fstT (var 2)) (sndT (var 2)) (var 0)))
    p N (pairT M N)

ipra_subst schurUnitRow [subst_table, subst_divide, subst_cell, subst_residual, subst_pivot,
  subst_fstT, subst_sndT, subst_pairT]

private theorem schurUnitRow_at (M N p k c : PTm n)
    (hk : Γ ⊢[PRAAx] lt k p) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] cell (schurUnitRow M N p) k c ≐
      divide (cell (residual M N k) k c) (pivot M N k) := by
  refine (table_lookup _ p N (pairT M N) k c hk hc).eqTrans ?_
  simp only [inst3, subst_divide, subst_cell, subst_residual, subst_pivot, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (divide (cell (residual (var 0) (var 1) (var 2)) (var 2) (var 3))
      (pivot (var 0) (var 1) (var 2)) : PTm 4)
    with [fst_pair M N, snd_pair M N, .eqRefl k, .eqRefl c]
    using [subst_divide, subst_cell, subst_residual, subst_pivot]

private def pivotSeq (M N p : PTm n) : PTm n :=
  sequence (pivot (fstT (var 1)) (sndT (var 1)) (var 0)) p (pairT M N)

ipra_subst pivotSeq [subst_sequence, subst_pivot, subst_fstT, subst_sndT, subst_pairT]

private theorem pivotSeq_at (M N p k : PTm n) (hk : Γ ⊢[PRAAx] lt k p) :
    Γ ⊢[PRAAx] entry (pivotSeq M N p) k ≐ pivot M N k := by
  refine (sequence_decode _ hk).eqTrans ?_
  simp only [inst2, subst_pivot, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (pivot (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair M N, snd_pair M N, .eqRefl k] using [subst_pivot]

private theorem schurUnitRow_factor_eq (M p q : PTm n)
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p) :
    let N := p + q
    let U := schurUnitRow M N p
    let D := diagMat p (pivotSeq M N p)
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul (transpose U p N) (matMul D U p p N) N p N) (residual M N p) N N) M N N := by
  intro N U D
  refine matEq_intro _ _ N N ?_
  let M₂ := Syn.shift (Syn.shift M)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let N₂ := p₂ + q₂
  let U₂ := schurUnitRow M₂ N₂ p₂
  let D₂ := diagMat p₂ (pivotSeq M₂ N₂ p₂)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j N₂ :: lt i N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i N₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j N₂ := Prf.hyp0
  have hPos1₂ : Δ ⊢[PRAAx] positivePivots (subMat M₂ zero zero p₂ p₂) p₂ := by
    simpa only [Δ, M₂, p₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_positivePivots, subst_subMat, PTm.subst_zero] using hPos1.shift.shift.wk.wk
  have hAddAt := matAdd_at (matMul (transpose U₂ p₂ N₂) (matMul D₂ U₂ p₂ p₂ N₂) N₂ p₂ N₂)
    (residual M₂ N₂ p₂) N₂ N₂ i j hi hj
  have hQuadEq : Δ ⊢[PRAAx]
      rationalEq (cell (matMul (transpose U₂ p₂ N₂) (matMul D₂ U₂ p₂ p₂ N₂) N₂ p₂ N₂) i j)
        (schurStepSum M₂ N₂ p₂ i j) := by
    have hMat := matMul_cell_embedding (Γ := Δ) (transpose U₂ p₂ N₂) (matMul D₂ U₂ p₂ p₂ N₂)
      N₂ p₂ N₂ i j hi hj
    have hSum := embed_sum (Γ := Δ) schurStepSumBody p₂ (pairT (pairT M₂ N₂) (pairT i j))
    have hBody : Δ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody
        (embedBody schurStepSumBody) p₂
        (scalarData (RationalRowSpanGaussianEmbedding.matrix (transpose U₂ p₂ N₂) N₂ p₂)
          (RationalRowSpanGaussianEmbedding.matrix (matMul D₂ U₂ p₂ p₂ N₂) p₂ N₂) i j)
        (pairT (pairT M₂ N₂) (pairT i j)) := by
      refine .allI (.impI ?_)
      let k : PTm (n + 3) := var 0
      let M₃ := Syn.shift M₂
      let p₃ := Syn.shift p₂
      let q₃ := Syn.shift q₂
      let N₃ := p₃ + q₃
      let U₃ := schurUnitRow M₃ N₃ p₃
      let D₃ := diagMat p₃ (pivotSeq M₃ N₃ p₃)
      let i₃ := Syn.shift i
      let j₃ := Syn.shift j
      let Δ₃ := lt k p₃ :: Δ.map Fm.shift
      have hk : Δ₃ ⊢[PRAAx] lt k p₃ := Prf.hyp0
      have hi₃ : Δ₃ ⊢[PRAAx] lt i₃ N₃ := by
        simpa only [Δ₃, i₃, N₃, N₂, p₃, q₃, Fm.shift, Syn.shift, subst_lt, PTm.subst_add] using hi.shift.wk
      have hj₃ : Δ₃ ⊢[PRAAx] lt j₃ N₃ := by
        simpa only [Δ₃, j₃, N₃, N₂, p₃, q₃, Fm.shift, Syn.shift, subst_lt, PTm.subst_add] using hj.shift.wk
      have hPos1₃ : Δ₃ ⊢[PRAAx] positivePivots (subMat M₃ zero zero p₃ p₃) p₃ := by
        simpa only [Δ₃, M₃, p₃, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat,
          PTm.subst_zero] using hPos1₂.shift.wk
      have hPivPos := positive_pivot_sum_lt M₃ p₃ q₃ k hPos1₃ hk
      have hPivNZ : Δ₃ ⊢[PRAAx] nonzero (pivot M₃ N₃ k) := positive_nonzero hPivPos
      have hL1 := RationalRowSpanGaussianEmbedding.matrix_lookup (transpose U₃ p₃ N₃) N₃ p₃ i₃ k hi₃ hk
      have hL2 := embed_congr (transpose_lookup U₃ p₃ N₃ i₃ k hi₃ hk)
      have hUki := schurUnitRow_at M₃ N₃ p₃ k i₃ hk hi₃
      have hUkj := schurUnitRow_at M₃ N₃ p₃ k j₃ hk hj₃
      have hR1 := RationalRowSpanGaussianEmbedding.matrix_lookup (matMul D₃ U₃ p₃ p₃ N₃) p₃ N₃ k j₃ hk hj₃
      have hDiag := matMul_diag_left (pivotSeq M₃ N₃ p₃) U₃ p₃ N₃ k j₃ hk hj₃
      have hPivEq := pivotSeq_at (Γ := Δ₃) M₃ N₃ p₃ k hk
      have hMulDiv : Δ₃ ⊢[PRAAx]
          rationalEq (multiply (entry (pivotSeq M₃ N₃ p₃) k) (cell U₃ k j₃))
            (cell (residual M₃ N₃ k) k j₃) := by
        have h1 := multiply_rationalEq_congr (rationalEq_of_eq hPivEq) (rationalEq_of_eq hUkj)
        have h2 := (multiply_commutative (pivot M₃ N₃ k)
          (divide (cell (residual M₃ N₃ k) k j₃) (pivot M₃ N₃ k))).eqTrans
          (multiply_divide_cancel (cell (residual M₃ N₃ k) k j₃) (pivot M₃ N₃ k) hPivNZ)
        exact rationalEq_trans (rationalEq_of_eq (h1.eqTrans h2)) (rationalEq_recode _)
      have hProd : Δ₃ ⊢[PRAAx]
          rationalEq (multiply (cell U₃ k i₃) (cell (matMul D₃ U₃ p₃ p₃ N₃) k j₃))
            (divide (multiply (cell (residual M₃ N₃ k) k i₃) (cell (residual M₃ N₃ k) k j₃))
              (pivot M₃ N₃ k)) := by
        have h1 := multiply_rationalEq_congr (rationalEq_of_eq hUki)
          (rationalEq_trans hDiag hMulDiv)
        have h3 : Δ₃ ⊢[PRAAx]
            multiply (divide (cell (residual M₃ N₃ k) k i₃) (pivot M₃ N₃ k))
              (cell (residual M₃ N₃ k) k j₃) ≐
            divide (multiply (cell (residual M₃ N₃ k) k i₃) (cell (residual M₃ N₃ k) k j₃))
              (pivot M₃ N₃ k) := by
          have c1 := multiply_commutative (Γ := Δ₃) (divide (cell (residual M₃ N₃ k) k i₃) (pivot M₃ N₃ k))
            (cell (residual M₃ N₃ k) k j₃)
          have c2 := divide_multiply_right (Γ := Δ₃) (cell (residual M₃ N₃ k) k j₃)
            (cell (residual M₃ N₃ k) k i₃) (pivot M₃ N₃ k)
          have c3 := RationalDivision.divide_congr
            (multiply_commutative (Γ := Δ₃) (cell (residual M₃ N₃ k) k j₃) (cell (residual M₃ N₃ k) k i₃))
            (.eqRefl (pivot M₃ N₃ k))
          exact ((c1.eqTrans c2.eqSymm).eqTrans c3)
        exact rationalEq_trans (rationalEq_of_eq h1) (rationalEq_of_eq h3)
      have hRHS_term := embed_congr (schurStepSum_term (Γ := Δ₃) M₃ N₃ k i₃ j₃)
      have hLterm := scalar_body_at (Γ := Δ₃)
        (RationalRowSpanGaussianEmbedding.matrix (transpose U₃ p₃ N₃) N₃ p₃)
        (RationalRowSpanGaussianEmbedding.matrix (matMul D₃ U₃ p₃ p₃ N₃) p₃ N₃) i₃ j₃ k
      have hEmbedEq := (embed_eq_iff _ _).iffMpr hProd
      have hFin := (((hLterm.eqTrans (GaussianRationalSyntheticDivision.qmul_congr (hL1.eqTrans hL2)
        hR1)).eqTrans (embed_multiply _ _).eqSymm).eqTrans hEmbedEq).eqTrans hRHS_term.eqSymm
      simpa only [Δ₃, M₃, p₃, q₃, N₃, N₂, U₃, U₂, D₃, D₂, i₃, j₃, k, embedBody, inst2,
        RationalGaussianEmbedding.subst_embed,
        RationalFiniteSum.term, Syn.shift, subst_scalarData,
        RationalRowSpanGaussianEmbedding.subst_matrix, subst_transpose, subst_matMul,
        subst_diagMat, subst_pivotSeq, subst_schurUnitRow, subst_pairT, PTm.subst_add] using hFin
    exact (embed_eq_iff _ _).iffMp
      ((hMat.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ hBody)).eqTrans hSum.eqSymm)
  have hTele := residual_telescoping_prefix M₂ p₂ q₂ p₂ i j (le_refl p₂) hi hj
  have hFin := rationalEq_trans (rationalEq_of_eq hAddAt)
    (rationalEq_trans (rationalEq_of_eq (add_rationalEq_congr hQuadEq (rationalEq_refl _))) hTele)
  simpa only [Δ, N, U, D, M₂, p₂, q₂, N₂, U₂, D₂, i, j, Syn.shift, subst_matAdd, subst_matMul,
    subst_transpose, subst_schurUnitRow, subst_diagMat, subst_pivotSeq, subst_residual,
    PTm.subst_add] using hFin

theorem subMat_residual_eq_blockSchur (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p) :
    Γ ⊢[PRAAx] matEq (subMat (residual M (p + q) p) p p q q) (blockSchur M p q) q q := by
  let N := p + q
  let M11 := subMat M zero zero p p
  let M12 := subMat M zero p p q
  let M21 := subMat M p zero q p
  let M22 := subMat M p p q q
  let U := schurUnitRow M N p
  let U1 := subMat U zero zero p p
  let U2 := subMat U zero p p q
  let D := diagMat p (pivotSeq M N p)
  have hFac := schurUnitRow_factor_eq M p q hPos1
  have hSym11 : Γ ⊢[PRAAx] symmetric M11 p := subMat_zero_zero_symmetric M p q hSym
  have hM11NZ : Γ ⊢[PRAAx] nonzero (determinant M11 p) := symmetric_positive_nonzero M11 p hSym11 hPos1
  let UD := matMul (transpose U p N) (matMul D U p p N) N p N
  have hzpN : Γ ⊢[PRAAx] le (zero + p) N := le_congr (zero_add p).eqSymm (.eqRefl N) (le_add_right p q)
  have hNle : Γ ⊢[PRAAx] le (p + q) N := le_refl N
  have hM11_eq : Γ ⊢[PRAAx] matEq M11 (matMul (transpose U1 p p) (matMul D U1 p p p) p p p) p p := by
    have hS : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) zero zero p p) M11 p p :=
      matEq_subMat hzpN hzpN hFac
    have hUD11 : Γ ⊢[PRAAx] matEq (subMat UD zero zero p p)
        (matMul (transpose U1 p p) (matMul D U1 p p p) p p p) p p := by
      have s1 := subMat_matMul (Γ := Γ) (transpose U p N) (matMul D U p p N) zero zero p p N p N hzpN hzpN
      have t1 := transpose_subMat (Γ := Γ) U p N zero p hzpN
      have u1 := matMul_subMat_cols (Γ := Γ) D U p p zero p N hzpN
      exact matEq_trans s1 (matMul_congr_matEq t1 (matEq_symm u1))
    have hZero11 : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) zero zero p p)
        (subMat UD zero zero p p) p p := by
      refine matEq_intro _ _ p p ?_
      let M₂ := Syn.shift (Syn.shift M)
      let p₂ := Syn.shift (Syn.shift p)
      let q₂ := Syn.shift (Syn.shift q)
      let N₂ := p₂ + q₂
      let UD₂ := Syn.shift (Syn.shift UD)
      let i : PTm (n + 2) := var 1
      let j : PTm (n + 2) := var 0
      let Δ := lt j p₂ :: lt i p₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hi : Δ ⊢[PRAAx] lt i p₂ := Prf.hyp1
      have hj : Δ ⊢[PRAAx] lt j p₂ := Prf.hyp0
      have hiN : Δ ⊢[PRAAx] lt i N₂ := le_trans hi (le_add_right p₂ q₂)
      have hjN : Δ ⊢[PRAAx] lt j N₂ := le_trans hj (le_add_right p₂ q₂)
      have hSym₂ : Δ ⊢[PRAAx] symmetric M₂ N₂ := by
        simpa only [Δ, M₂, N₂, p₂, q₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_symmetric, PTm.subst_add] using hSym.shift.shift.wk.wk
      have hPos₂ : Δ ⊢[PRAAx] positivePivots (subMat M₂ zero zero p₂ p₂) p₂ := by
        simpa only [Δ, M₂, p₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_positivePivots, subst_subMat, PTm.subst_zero] using hPos1.shift.shift.wk.wk
      have hsL := subMat_zero_at (matAdd UD₂ (residual M₂ N₂ p₂) N₂ N₂) p₂ p₂ i j hi hj
      have hma := matAdd_at UD₂ (residual M₂ N₂ p₂) N₂ N₂ i j hiN hjN
      have hrz := residual_zero_row_prefix_at M₂ p₂ q₂ p₂ i j hSym₂ hPos₂ (le_refl p₂) hi hjN
      have hsR := subMat_zero_at UD₂ p₂ p₂ i j hi hj
      have hAdd0 := rationalEq_trans (rationalEq_of_eq (hsL.eqTrans hma))
        (rationalEq_trans (rationalEq_of_eq (add_rationalEq_congr (rationalEq_refl _) hrz))
          (rationalEq_trans (rationalEq_of_eq (add_zero_right _))
            (rationalEq_trans (rationalEq_recode _) (rationalEq_of_eq hsR.eqSymm))))
      simpa only [Δ, UD₂, M₂, p₂, q₂, N₂, N, i, j, Syn.shift, subst_subMat, subst_matAdd, subst_residual,
        PTm.subst_zero, PTm.subst_add] using hAdd0
    exact matEq_trans (matEq_symm hS) (matEq_trans hZero11 hUD11)
  have hM12_eq : Γ ⊢[PRAAx] matEq M12 (matMul (transpose U1 p p) (matMul D U2 p p q) p p q) p q := by
    have hS : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) zero p p q) M12 p q :=
      matEq_subMat hzpN hNle hFac
    have hUD12 : Γ ⊢[PRAAx] matEq (subMat UD zero p p q)
        (matMul (transpose U1 p p) (matMul D U2 p p q) p p q) p q := by
      have s1 := subMat_matMul (Γ := Γ) (transpose U p N) (matMul D U p p N) zero p p q N p N hzpN hNle
      have t1 := transpose_subMat (Γ := Γ) U p N zero p hzpN
      have u2 := matMul_subMat_cols (Γ := Γ) D U p p p q N hNle
      exact matEq_trans s1 (matMul_congr_matEq t1 (matEq_symm u2))
    have hZero12 : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) zero p p q)
        (subMat UD zero p p q) p q := by
      refine matEq_intro _ _ p q ?_
      let M₂ := Syn.shift (Syn.shift M)
      let p₂ := Syn.shift (Syn.shift p)
      let q₂ := Syn.shift (Syn.shift q)
      let N₂ := p₂ + q₂
      let UD₂ := Syn.shift (Syn.shift UD)
      let i : PTm (n + 2) := var 1
      let j : PTm (n + 2) := var 0
      let Δ := lt j q₂ :: lt i p₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hi : Δ ⊢[PRAAx] lt i p₂ := Prf.hyp1
      have hj : Δ ⊢[PRAAx] lt j q₂ := Prf.hyp0
      have hiN : Δ ⊢[PRAAx] lt i N₂ := le_trans hi (le_add_right p₂ q₂)
      have hpjN : Δ ⊢[PRAAx] lt (p₂ + j) N₂ := add_lt_add_left p₂ hj
      have hSym₂ : Δ ⊢[PRAAx] symmetric M₂ N₂ := by
        simpa only [Δ, M₂, N₂, p₂, q₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_symmetric, PTm.subst_add] using hSym.shift.shift.wk.wk
      have hPos₂ : Δ ⊢[PRAAx] positivePivots (subMat M₂ zero zero p₂ p₂) p₂ := by
        simpa only [Δ, M₂, p₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_positivePivots, subst_subMat, PTm.subst_zero] using hPos1.shift.shift.wk.wk
      have hsL := (subMat_at (matAdd UD₂ (residual M₂ N₂ p₂) N₂ N₂) zero p₂ p₂ q₂ i j hi hj).eqTrans
        (cell_congr (.eqRefl _) (zero_add i) (.eqRefl _))
      have hma := matAdd_at UD₂ (residual M₂ N₂ p₂) N₂ N₂ i (p₂ + j) hiN hpjN
      have hrz := residual_zero_row_prefix_at M₂ p₂ q₂ p₂ i (p₂ + j) hSym₂ hPos₂ (le_refl p₂) hi hpjN
      have hsR := (subMat_at UD₂ zero p₂ p₂ q₂ i j hi hj).eqTrans
        (cell_congr (.eqRefl _) (zero_add i) (.eqRefl _))
      have hAdd0 := rationalEq_trans (rationalEq_of_eq (hsL.eqTrans hma))
        (rationalEq_trans (rationalEq_of_eq (add_rationalEq_congr (rationalEq_refl _) hrz))
          (rationalEq_trans (rationalEq_of_eq (add_zero_right _))
            (rationalEq_trans (rationalEq_recode _) (rationalEq_of_eq hsR.eqSymm))))
      simpa only [Δ, UD₂, M₂, p₂, q₂, N₂, N, i, j, Syn.shift, subst_subMat, subst_matAdd, subst_residual,
        PTm.subst_zero, PTm.subst_add] using hAdd0
    exact matEq_trans (matEq_symm hS) (matEq_trans hZero12 hUD12)
  have hRem22 : Γ ⊢[PRAAx]
      matEq (matAdd (matMul (transpose U2 p q) (matMul D U2 p p q) q p q) (subMat (residual M N p) p p q q) q q)
        M22 q q := by
    have hS : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) p p q q) M22 q q :=
      matEq_subMat hNle hNle hFac
    have hUD22 : Γ ⊢[PRAAx] matEq (subMat UD p p q q)
        (matMul (transpose U2 p q) (matMul D U2 p p q) q p q) q q := by
      have s1 := subMat_matMul (Γ := Γ) (transpose U p N) (matMul D U p p N) p p q q N p N hNle hNle
      have t2 := transpose_subMat (Γ := Γ) U p N p q hNle
      have u2 := matMul_subMat_cols (Γ := Γ) D U p p p q N hNle
      exact matEq_trans s1 (matMul_congr_matEq t2 (matEq_symm u2))
    have hSplit : Γ ⊢[PRAAx] matEq
        (matAdd (subMat UD p p q q) (subMat (residual M N p) p p q q) q q)
        (subMat (matAdd UD (residual M N p) N N) p p q q) q q := by
      refine matEq_intro _ _ q q ?_
      let M₂ := Syn.shift (Syn.shift M)
      let p₂ := Syn.shift (Syn.shift p)
      let q₂ := Syn.shift (Syn.shift q)
      let N₂ := p₂ + q₂
      let UD₂ := Syn.shift (Syn.shift UD)
      let i : PTm (n + 2) := var 1
      let j : PTm (n + 2) := var 0
      let Δ := lt j q₂ :: lt i q₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hi : Δ ⊢[PRAAx] lt i q₂ := Prf.hyp1
      have hj : Δ ⊢[PRAAx] lt j q₂ := Prf.hyp0
      have hpiN : Δ ⊢[PRAAx] lt (p₂ + i) N₂ := add_lt_add_left p₂ hi
      have hpjN : Δ ⊢[PRAAx] lt (p₂ + j) N₂ := add_lt_add_left p₂ hj
      have hL := (matAdd_at (subMat UD₂ p₂ p₂ q₂ q₂) (subMat (residual M₂ N₂ p₂) p₂ p₂ q₂ q₂) q₂ q₂ i j hi hj).eqTrans
        (add_congr (subMat_at UD₂ p₂ p₂ q₂ q₂ i j hi hj)
          (subMat_at (residual M₂ N₂ p₂) p₂ p₂ q₂ q₂ i j hi hj))
      have hR := (subMat_at (matAdd UD₂ (residual M₂ N₂ p₂) N₂ N₂) p₂ p₂ q₂ q₂ i j hi hj).eqTrans
        (matAdd_at UD₂ (residual M₂ N₂ p₂) N₂ N₂ (p₂ + i) (p₂ + j) hpiN hpjN)
      simpa only [Δ, UD₂, M₂, p₂, q₂, N₂, N, i, j, Syn.shift, subst_matAdd, subst_subMat, subst_residual,
        PTm.subst_add] using rationalEq_of_eq (hL.eqTrans hR.eqSymm)
    exact matEq_trans (matAdd_congr_matEq (matEq_symm hUD22) (matEq_refl _ _ _)) (matEq_trans hSplit hS)
  have hU1Unit : Γ ⊢[PRAAx] matEq U1 (unitFactor M11 p) p p := by
    refine matEq_intro U1 (unitFactor M11 p) p p ?_
    let M₂ := Syn.shift (Syn.shift M)
    let p₂ := Syn.shift (Syn.shift p)
    let q₂ := Syn.shift (Syn.shift q)
    let i : PTm (n + 2) := var 1
    let j : PTm (n + 2) := var 0
    let Δ := lt j p₂ :: lt i p₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hi : Δ ⊢[PRAAx] lt i p₂ := Prf.hyp1
    have hj : Δ ⊢[PRAAx] lt j p₂ := Prf.hyp0
    have hPos1₂ : Δ ⊢[PRAAx] positivePivots (subMat M₂ zero zero p₂ p₂) p₂ := by
      simpa only [Δ, M₂, p₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_positivePivots, subst_subMat, PTm.subst_zero] using hPos1.shift.shift.wk.wk
    have hall := pivot_subMat_prefix M₂ p₂ q₂ (.orI₁ hPos1₂)
    have hm := hall.allE i
    simp only [Fm.subst_imp, subst_le, subst_matEq, subst_subMat, subst_residual,
      subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_zero, PTm.subst_add] at hm
    have hME := hm.impE (le_of_lt hi)
    have hsU := subMat_zero_at (schurUnitRow M₂ (p₂ + q₂) p₂) p₂ p₂ i j hi hj
    have huR := schurUnitRow_at M₂ (p₂ + q₂) p₂ i j hi (le_trans hj (le_add_right p₂ q₂))
    have hRij := rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M₂ (p₂ + q₂) i) p₂ p₂ i j hi hj).eqSymm)
      (matEq_at hME hi hj)
    have hPiv := rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M₂ (p₂ + q₂) i) p₂ p₂ i i hi hi).eqSymm)
      (matEq_at hME hi hi)
    have hnz11 : Δ ⊢[PRAAx] nonzero (pivot (subMat M₂ zero zero p₂ p₂) p₂ i) :=
      positive_nonzero (positive_pivot_at hPos1₂ hi)
    have hnzM := nonzero_of_rationalEq hnz11 hPiv
    have hDiv := divide_rationalEq_congr hnzM hRij hPiv
    have hUF := unit_factor_cell (subMat M₂ zero zero p₂ p₂) p₂ i j hi hj
    have hfin := rationalEq_trans (rationalEq_of_eq (hsU.eqTrans huR))
      (rationalEq_trans hDiv (rationalEq_of_eq hUF.eqSymm))
    simpa only [Δ, U1, U, M11, M₂, p₂, q₂, N, i, j, Syn.shift, subst_subMat, subst_schurUnitRow,
      subst_unitFactor, PTm.subst_zero, PTm.subst_add] using hfin
  have hUF_NZ : Γ ⊢[PRAAx] nonzero (determinant (unitFactor M11 p) p) :=
    unit_upper_triangular_nonzero (unitFactor M11 p) p
      (unit_factor_upper_triangular M11 p hSym11 (positive_pivots_nonzero M11 p hPos1))
      (unit_factor_unit_diagonal M11 p (positive_pivots_nonzero M11 p hPos1))
  have hU1NZ : Γ ⊢[PRAAx] nonzero (determinant U1 p) :=
    nonzero_of_rationalEq hUF_NZ (determinant_congr_matEq U1 (unitFactor M11 p) p hU1Unit)
  -- Check `M11 * (U1⁻¹ * U2) = M12`, hence `U1⁻¹ * U2 = M11⁻¹ * M12`:
  have hSolve : Γ ⊢[PRAAx] matEq (matMul (ratInv M11 p) M12 p p q) (matMul (ratInv U1 p) U2 p p q) p q := by
    let X := matMul (ratInv U1 p) U2 p p q
    have p1 : Γ ⊢[PRAAx] matEq (matMul M11 X p p q)
        (matMul (matMul (transpose U1 p p) D p p p) (matMul U1 X p p q) p p q) p q := by
      have s1 := matMul_congr_left X p p q hM11_eq
      have s2 := matMul_congr_left X p p q
        (matEq_symm (matMul_assoc (Γ := Γ) (transpose U1 p p) D U1 p p p p))
      have s3 := matMul_assoc (Γ := Γ) (matMul (transpose U1 p p) D p p p) U1 X p p p q
      exact matEq_trans s1 (matEq_trans s2 s3)
    have p2 : Γ ⊢[PRAAx] matEq (matMul U1 X p p q) U2 p q :=
      matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) U1 (ratInv U1 p) U2 p p p q))
        (matEq_trans (matMul_congr_left U2 p p q (ratInv_mul_right U1 p hU1NZ)) (matMul_id_left U2 p q))
    have p3 : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U1 p p) D p p p) U2 p p q) M12 p q :=
      matEq_trans (matMul_assoc (Γ := Γ) (transpose U1 p p) D U2 p p p q) (matEq_symm hM12_eq)
    have hM11X : Γ ⊢[PRAAx] matEq (matMul M11 X p p q) M12 p q :=
      matEq_trans p1 (matEq_trans (matMul_congr_right (matMul (transpose U1 p p) D p p p) p p q p2) p3)
    have hInvLeft := matMul_congr_right (ratInv M11 p) p p q hM11X
    have hCancel := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) (ratInv M11 p) M11 X p p p q))
      (matEq_trans (matMul_congr_left X p p q (ratInv_mul_left M11 p hM11NZ)) (matMul_id_left X p q))
    exact matEq_trans (matEq_symm hInvLeft) hCancel
  have hM21T : Γ ⊢[PRAAx] matEq M21 (transpose M12 p q) q p := by
    refine matEq_intro _ _ q p ?_
    let M₂ := Syn.shift (Syn.shift M)
    let p₂ := Syn.shift (Syn.shift p)
    let q₂ := Syn.shift (Syn.shift q)
    let i : PTm (n + 2) := var 1
    let j : PTm (n + 2) := var 0
    let Δ := lt j p₂ :: lt i q₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hi : Δ ⊢[PRAAx] lt i q₂ := Prf.hyp1
    have hj : Δ ⊢[PRAAx] lt j p₂ := Prf.hyp0
    have hpi : Δ ⊢[PRAAx] lt (p₂ + i) (p₂ + q₂) := add_lt_add_left p₂ hi
    have hjN : Δ ⊢[PRAAx] lt j (p₂ + q₂) := le_trans hj (le_add_right p₂ q₂)
    have hSym₂ : Δ ⊢[PRAAx] symmetric M₂ (p₂ + q₂) := by
      simpa only [Δ, M₂, p₂, q₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_symmetric, PTm.subst_add] using hSym.shift.shift.wk.wk
    have hs1 := (subMat_at M₂ p₂ zero q₂ p₂ i j hi hj).eqTrans
      (cell_congr (.eqRefl M₂) (.eqRefl (p₂ + i)) (zero_add j))
    have ht1 := transpose_lookup (subMat M₂ zero p₂ p₂ q₂) p₂ q₂ i j hi hj
    have hs2 := (subMat_at M₂ zero p₂ p₂ q₂ j i hj hi).eqTrans
      (cell_congr (.eqRefl M₂) (zero_add j) (.eqRefl (p₂ + i)))
    have hM := symmetric_at hSym₂ hpi hjN
    have hfin := rationalEq_trans (rationalEq_of_eq hs1)
      (rationalEq_trans hM (rationalEq_of_eq (ht1.eqTrans hs2).eqSymm))
    simpa only [Δ, M21, M12, M₂, p₂, q₂, i, j, Syn.shift, subst_subMat, subst_transpose,
      PTm.subst_zero] using hfin
  have hM21Fac : Γ ⊢[PRAAx] matEq M21 (matMul (matMul (transpose U2 p q) D q p p) U1 q p p) q p := by
    have t1 := transpose_congr_matEq hM12_eq
    have t2 := transpose_matMul (Γ := Γ) (transpose U1 p p) (matMul D U2 p p q) p p q
    have t3 := matMul_congr_matEq (transpose_matMul (Γ := Γ) D U2 p p q) (transpose_transpose (Γ := Γ) U1 p p)
    have t4 := matMul_congr_left U1 q p p
      (matMul_congr_right (transpose U2 p q) q p p (transpose_diagMat (Γ := Γ) p (pivotSeq M N p)))
    exact matEq_trans hM21T (matEq_trans t1 (matEq_trans t2 (matEq_trans t3 t4)))
  have hQuadSchur : Γ ⊢[PRAAx]
      matEq (matMul (matMul M21 (ratInv M11 p) q p p) M12 q p q)
        (matMul (transpose U2 p q) (matMul D U2 p p q) q p q) q q := by
    have s0 := matMul_assoc (Γ := Γ) M21 (ratInv M11 p) M12 q p p q
    have s1 := matMul_congr_matEq hM21Fac hSolve
    have s2 := matMul_assoc (Γ := Γ) (matMul (transpose U2 p q) D q p p) U1 (matMul (ratInv U1 p) U2 p p q) q p p q
    have s3 := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) U1 (ratInv U1 p) U2 p p p q))
      (matEq_trans (matMul_congr_left U2 p p q (ratInv_mul_right U1 p hU1NZ)) (matMul_id_left U2 p q))
    have s4 := matMul_congr_right (matMul (transpose U2 p q) D q p p) q p q s3
    have s5 := matMul_assoc (Γ := Γ) (transpose U2 p q) D U2 q p p q
    exact matEq_trans s0 (matEq_trans s1 (matEq_trans s2 (matEq_trans s4 s5)))
  -- Now conclude `subMat (R(p)) p p q q = M22 - (M21 * M11⁻¹) * M12 = blockSchur M p q`:
  have hStep := matEq_trans
    (matEq_symm (matSub_add_cancel (Γ := Γ) (subMat (residual M N p) p p q q)
      (matMul (transpose U2 p q) (matMul D U2 p p q) q p q) q q))
    (matSub_congr_matEq
      (matEq_trans (matAdd_comm (subMat (residual M N p) p p q q)
        (matMul (transpose U2 p q) (matMul D U2 p p q) q p q) q q) hRem22)
      (matEq_symm hQuadSchur))
  exact hStep

private theorem residual_subMat_tail (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p)
    (hPosOr : Γ ⊢[PRAAx] positivePivots (blockSchur M p q) q ⋎ positivePivots M (p + q)) :
    Γ ⊢[PRAAx]
      .all (le (var 0) (Syn.shift q) ⟶
        matEq (subMat (residual (Syn.shift M) (Syn.shift p + Syn.shift q) (Syn.shift p + var 0))
            (Syn.shift p) (Syn.shift p) (Syn.shift q) (Syn.shift q))
          (residual (blockSchur (Syn.shift M) (Syn.shift p) (Syn.shift q)) (Syn.shift q) (var 0))
          (Syn.shift q) (Syn.shift q)) := by
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let N₁ := p₁ + q₁
  let S₁ := blockSchur M₁ p₁ q₁
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) q₁)
      (matEqB (subMat (residual M₁ N₁ (p₁ + var 0)) p₁ p₁ q₁ q₁) (residual S₁ q₁ (var 0)) q₁ q₁)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) q₁ ⟶
      matEq (subMat (residual M₁ N₁ (p₁ + var 0)) p₁ p₁ q₁ q₁) (residual S₁ q₁ (var 0)) q₁ q₁
  have hform : formula invB = invFm := rfl
  refine induction_of_formula (P := invFm) invB hform ?_ ?_
  · dsimp only [invFm, M₁, p₁, q₁, N₁, S₁]
    ipra_ind_simp [subst_le, subst_matEq, subst_subMat, subst_residual, subst_blockSchur, subst_inst_shift]
    refine .impI ?_
    have hBase := subMat_residual_eq_blockSchur (Γ := le zero q :: Γ) M p q hSym.wk hPos1.wk
    have h0R := residual_zero (Γ := le zero q :: Γ) (blockSchur M p q) q
    exact matEq_congr (congrSubMat (residual_congr (.eqRefl _) (.eqRefl _) (add_zero p).eqSymm))
      h0R.eqSymm (.eqRefl q) (.eqRefl q) hBase
  · dsimp only [invFm, M₁, p₁, q₁, N₁, S₁]
    ipra_ind_simp [subst_le, subst_matEq, subst_subMat, subst_residual, subst_blockSchur, subst_repl_shift]
    refine .impI ?_
    let s : PTm (n + 1) := var 0
    let Δ := le (succ s) q₁ :: invFm :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] lt s q₁ := Prf.hyp0
    have ih : Δ ⊢[PRAAx]
        matEq (subMat (residual M₁ N₁ (p₁ + s)) p₁ p₁ q₁ q₁) (residual S₁ q₁ s) q₁ q₁ :=
      Prf.hyp1.impE (le_of_lt hs)
    have hOr₁ : Δ ⊢[PRAAx] positivePivots S₁ q₁ ⋎ positivePivots M₁ N₁ := by
      simpa only [Δ, S₁, M₁, N₁, p₁, q₁, Fm.shift, Syn.shift, Fm.subst_or, subst_positivePivots,
        subst_blockSchur, PTm.subst_add] using hPosOr.shift.wk.wk
    have hnz : Δ ⊢[PRAAx] nonzero (cell (residual S₁ q₁ s) s s) := by
      refine .orE hOr₁ ?_ ?_
      · exact positive_nonzero (positive_pivot_at Prf.hyp0 hs.wk)
      · have hPosM : (positivePivots M₁ N₁ :: Δ) ⊢[PRAAx] positive (pivot M₁ N₁ (p₁ + s)) :=
          positive_pivot_at Prf.hyp0 (add_lt_add_left p₁ hs.wk)
        have hs0 := subMat_at (Γ := positivePivots M₁ N₁ :: Δ)
          (residual M₁ N₁ (p₁ + s)) p₁ p₁ q₁ q₁ s s hs.wk hs.wk
        have hEq := rationalEq_trans (rationalEq_of_eq hs0.eqSymm) (matEq_at ih.wk hs.wk hs.wk)
        exact positive_nonzero (positive_of_rationalEq hPosM hEq)
    have hStepEq : Δ ⊢[PRAAx]
        matEq (subMat (schurStep (residual M₁ N₁ (p₁ + s)) N₁ (p₁ + s)) p₁ p₁ q₁ q₁)
          (schurStep (residual S₁ q₁ s) q₁ s) q₁ q₁ := by
      refine matEq_intro _ _ q₁ q₁ ?_
      let M₃ := Syn.shift (Syn.shift M₁)
      let S₃ := Syn.shift (Syn.shift S₁)
      let p₃ := Syn.shift (Syn.shift p₁)
      let q₃ := Syn.shift (Syn.shift q₁)
      let N₃ := p₃ + q₃
      let s₃ := Syn.shift (Syn.shift s)
      let i : PTm (n + 3) := var 1
      let j : PTm (n + 3) := var 0
      let Δ₂ := lt j q₃ :: lt i q₃ :: Δ.map (Fm.shift ∘ Fm.shift)
      have hi : Δ₂ ⊢[PRAAx] lt i q₃ := Prf.hyp1
      have hj : Δ₂ ⊢[PRAAx] lt j q₃ := Prf.hyp0
      have hpi : Δ₂ ⊢[PRAAx] lt (p₃ + i) N₃ := add_lt_add_left p₃ hi
      have hpj : Δ₂ ⊢[PRAAx] lt (p₃ + j) N₃ := add_lt_add_left p₃ hj
      have hs₂ : Δ₂ ⊢[PRAAx] lt s₃ q₃ := by
        simpa only [Δ₂, s₃, q₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_lt]
          using hs.shift.shift.wk.wk
      have ih₂ : Δ₂ ⊢[PRAAx]
          matEq (subMat (residual M₃ N₃ (p₃ + s₃)) p₃ p₃ q₃ q₃) (residual S₃ q₃ s₃) q₃ q₃ := by
        simpa only [Δ₂, M₃, S₃, N₃, N₁, p₃, q₃, s₃, Fm.shift, Syn.shift, List.map_map,
          Function.comp_apply, subst_matEq, subst_subMat, subst_residual,
          PTm.subst_add] using ih.shift.shift.wk.wk
      have hnz₂ : Δ₂ ⊢[PRAAx] nonzero (cell (residual S₃ q₃ s₃) s₃ s₃) := by
        simpa only [Δ₂, S₃, q₃, s₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_nonzero, subst_cell, subst_residual] using hnz.shift.shift.wk.wk
      have hSM := schur_step_cell (residual M₃ N₃ (p₃ + s₃)) N₃ (p₃ + s₃) (p₃ + i) (p₃ + j) hpi hpj
      have hSS := schur_step_cell (residual S₃ q₃ s₃) q₃ s₃ i j hi hj
      have hSubAt := subMat_at (schurStep (residual M₃ N₃ (p₃ + s₃)) N₃ (p₃ + s₃)) p₃ p₃ q₃ q₃ i j hi hj
      have eij := rationalEq_trans
        (rationalEq_of_eq (subMat_at (residual M₃ N₃ (p₃ + s₃)) p₃ p₃ q₃ q₃ i j hi hj).eqSymm)
        (matEq_at ih₂ hi hj)
      have eti := rationalEq_trans
        (rationalEq_of_eq (subMat_at (residual M₃ N₃ (p₃ + s₃)) p₃ p₃ q₃ q₃ s₃ i hs₂ hi).eqSymm)
        (matEq_at ih₂ hs₂ hi)
      have etj := rationalEq_trans
        (rationalEq_of_eq (subMat_at (residual M₃ N₃ (p₃ + s₃)) p₃ p₃ q₃ q₃ s₃ j hs₂ hj).eqSymm)
        (matEq_at ih₂ hs₂ hj)
      have ett := rationalEq_trans
        (rationalEq_of_eq (subMat_at (residual M₃ N₃ (p₃ + s₃)) p₃ p₃ q₃ q₃ s₃ s₃ hs₂ hs₂).eqSymm)
        (matEq_at ih₂ hs₂ hs₂)
      have hnzM := nonzero_of_rationalEq hnz₂ ett
      have hdiv := divide_rationalEq_congr hnzM (rationalEq_of_eq (multiply_rationalEq_congr eti etj)) ett
      have hsub := subtract_rationalEq_congr eij hdiv
      have hfin : Δ₂ ⊢[PRAAx] rationalEq
          (cell (subMat (schurStep (residual M₃ N₃ (p₃ + s₃)) N₃ (p₃ + s₃)) p₃ p₃ q₃ q₃) i j)
          (cell (schurStep (residual S₃ q₃ s₃) q₃ s₃) i j) :=
        rationalEq_of_eq ((hSubAt.eqTrans hSM).eqTrans (hsub.eqTrans hSS.eqSymm))
      simpa only [Δ₂, M₃, S₃, N₃, N₁, p₃, q₃, s₃, i, j, Syn.shift, subst_subMat, subst_schurStep,
        subst_residual, PTm.subst_add] using hfin
    have hpsEq : Δ ⊢[PRAAx] p₁ + succ s ≐ succ (p₁ + s) := add_succ p₁ s
    have hsM := (residual_congr (.eqRefl M₁) (.eqRefl N₁) hpsEq).eqTrans (residual_succ M₁ N₁ (p₁ + s))
    have hsS := residual_succ (Γ := Δ) S₁ q₁ s
    exact matEq_congr (congrSubMat hsM.eqSymm) hsS.eqSymm (.eqRefl q₁) (.eqRefl q₁) hStepEq

theorem positivePivots_bordered_mp (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p)
    (hPosS : Γ ⊢[PRAAx] positivePivots (blockSchur M p q) q) :
    Γ ⊢[PRAAx] positivePivots M (p + q) := by
  unfold positivePivots
  refine .allI (.impI ?_)
  let k : PTm (n + 1) := var 0
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let Δ := lt k (p₁ + q₁) :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k (p₁ + q₁) := Prf.hyp0
  have hSym₁ : Δ ⊢[PRAAx] symmetric M₁ (p₁ + q₁) := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add] using
      hSym.shift.wk
  have hPos1₁ : Δ ⊢[PRAAx] positivePivots (subMat M₁ zero zero p₁ p₁) p₁ := by
    simpa only [Δ, M₁, p₁, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat,
      PTm.subst_zero] using hPos1.shift.wk
  have hPosS₁ : Δ ⊢[PRAAx] positivePivots (blockSchur M₁ p₁ q₁) q₁ := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_positivePivots, subst_blockSchur] using
      hPosS.shift.wk
  refine .orE (lt_or_le k p₁) ?_ ?_
  · simpa only [Δ, M₁, p₁, q₁, k, Syn.shift, PTm.subst_add] using
      positive_pivot_sum_lt M₁ p₁ q₁ k hPos1₁.wk Prf.hyp0
  · let ΔR := le p₁ k :: Δ
    have hklt : ΔR ⊢[PRAAx] lt (PTm.monus k p₁) q₁ := ipra_add_monus_lt Prf.hyp0 hk.wk
    have hall := residual_subMat_tail (Γ := ΔR) M₁ p₁ q₁ hSym₁.wk hPos1₁.wk (.orI₁ hPosS₁.wk)
    have hm := hall.allE (PTm.monus k p₁)
    simp only [Fm.subst_imp, subst_le, subst_matEq, subst_subMat, subst_residual, subst_blockSchur,
      subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_add] at hm
    have hME := hm.impE (le_of_lt hklt)
    have hsAt := subMat_at (residual M₁ (p₁ + q₁) (p₁ + PTm.monus k p₁)) p₁ p₁ q₁ q₁
      (PTm.monus k p₁) (PTm.monus k p₁) hklt hklt
    have hkEq : ΔR ⊢[PRAAx] p₁ + PTm.monus k p₁ ≐ k := (eq_add_of_le Prf.hyp0).eqSymm
    have hPivEq := rationalEq_trans
      (rationalEq_of_eq (cell_congr (residual_congr (.eqRefl _) (.eqRefl _) hkEq.eqSymm) hkEq.eqSymm hkEq.eqSymm))
      (rationalEq_trans (rationalEq_of_eq hsAt.eqSymm) (matEq_at hME hklt hklt))
    simpa only [ΔR, Δ, M₁, p₁, q₁, k, Syn.shift, PTm.subst_add, pivot] using
      positive_of_rationalEq (positive_pivot_at hPosS₁.wk hklt) (rationalEq_symm hPivEq)

theorem positivePivots_bordered_mpr (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPosM : Γ ⊢[PRAAx] positivePivots M (p + q)) :
    Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p ⋏ positivePivots (blockSchur M p q) q := by
  have hPos1 := positivePivots_prefix_of_sum M p q hPosM
  refine .andI hPos1 ?_
  unfold positivePivots
  refine .allI (.impI ?_)
  let s : PTm (n + 1) := var 0
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let Δ := lt s q₁ :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] lt s q₁ := Prf.hyp0
  have hSym₁ : Δ ⊢[PRAAx] symmetric M₁ (p₁ + q₁) := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add] using hSym.shift.wk
  have hPos1₁ : Δ ⊢[PRAAx] positivePivots (subMat M₁ zero zero p₁ p₁) p₁ := by
    simpa only [Δ, M₁, p₁, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat,
      PTm.subst_zero] using hPos1.shift.wk
  have hPosM₁ : Δ ⊢[PRAAx] positivePivots M₁ (p₁ + q₁) := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_positivePivots, PTm.subst_add] using
      hPosM.shift.wk
  have hall := residual_subMat_tail M₁ p₁ q₁ hSym₁ hPos1₁ (.orI₂ hPosM₁)
  have hm := hall.allE s
  simp only [Fm.subst_imp, subst_le, subst_matEq, subst_subMat, subst_residual, subst_blockSchur,
    subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_add] at hm
  have hME := hm.impE (le_of_lt hs)
  have hsAt := subMat_at (residual M₁ (p₁ + q₁) (p₁ + s)) p₁ p₁ q₁ q₁ s s hs hs
  have hEq := rationalEq_trans (rationalEq_of_eq hsAt.eqSymm) (matEq_at hME hs hs)
  have hPivM := positive_pivot_at hPosM₁ (add_lt_add_left p₁ hs)
  simpa only [Δ, M₁, p₁, q₁, s, Syn.shift, PTm.subst_add, subst_blockSchur, pivot] using
    positive_of_rationalEq hPivM hEq

theorem positivePivots_bordered (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q)) :
    Γ ⊢[PRAAx]
      Fm.iff (positivePivots (subMat M zero zero p p) p ⋏ positivePivots (blockSchur M p q) q)
        (positivePivots M (p + q)) :=
  .andI (.impI (positivePivots_bordered_mp M p q hSym.wk Prf.hyp0.andE₁ Prf.hyp0.andE₂))
    (.impI (positivePivots_bordered_mpr M p q hSym.wk Prf.hyp0))

/-! ## Section 1 (Batch 2): Columns, Orthogonal Residuals, Bordered Gram Pivots, and Full-Rank Completion -/

private theorem monus_add_self_right (a b : PTm n) :
    Γ ⊢[PRAAx] PTm.monus (a + b) a ≐ b := by
  have h : Γ ⊢[PRAAx] PTm.monus (a + b) a ≐ PTm.monus (b + a) a := by
    ipra_congr (PTm.monus (var 0) (var 1) : PTm 2) with [add_comm a b, .eqRefl a]
      using [PTm.subst_monus]
  exact h.eqTrans (add_monus b a)

theorem subMat_hcat_left (A B M P Q : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M P Q) zero zero M P) A M P := by
  refine matEq_intro _ _ M P ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let P₂ := Syn.shift (Syn.shift P)
  let Q₂ := Syn.shift (Syn.shift Q)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j P₂ :: lt i M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j P₂ := Prf.hyp0
  have eq := (subMat_zero_at (hcatMat A₂ B₂ M₂ P₂ Q₂) M₂ P₂ i j hi hj).eqTrans
    (hcatMat_left A₂ B₂ M₂ P₂ Q₂ i j hi hj)
  simpa only [Δ, A₂, B₂, M₂, P₂, Q₂, i, j, Syn.shift, subst_subMat, subst_hcatMat,
    PTm.subst_zero] using rationalEq_of_eq eq

theorem subMat_hcat_right (A B M P Q : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M P Q) zero P M Q) B M Q := by
  refine matEq_intro _ _ M Q ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let P₂ := Syn.shift (Syn.shift P)
  let Q₂ := Syn.shift (Syn.shift Q)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j Q₂ :: lt i M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j Q₂ := Prf.hyp0
  have hPj : Δ ⊢[PRAAx] lt (P₂ + j) (P₂ + Q₂) := add_lt_add_left P₂ hj
  have hs := (subMat_at (hcatMat A₂ B₂ M₂ P₂ Q₂) zero P₂ M₂ Q₂ i j hi hj).eqTrans
    (cell_congr (.eqRefl _) (zero_add i) (.eqRefl (P₂ + j)))
  have hr := (hcatMat_right A₂ B₂ M₂ P₂ Q₂ i (P₂ + j) hi (le_add_right P₂ j) hPj).eqTrans
    (cell_congr (.eqRefl B₂) (.eqRefl i) (monus_add_self_right P₂ j))
  simpa only [Δ, A₂, B₂, M₂, P₂, Q₂, i, j, Syn.shift, subst_subMat, subst_hcatMat,
    PTm.subst_zero] using rationalEq_of_eq (hs.eqTrans hr)

theorem subMat_vcat_top (A B P Q N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (vcatMat A B P Q N) zero zero P N) A P N := by
  refine matEq_intro _ _ P N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let P₂ := Syn.shift (Syn.shift P)
  let Q₂ := Syn.shift (Syn.shift Q)
  let N₂ := Syn.shift (Syn.shift N)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j N₂ :: lt i P₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i P₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j N₂ := Prf.hyp0
  have eq := (subMat_zero_at (vcatMat A₂ B₂ P₂ Q₂ N₂) P₂ N₂ i j hi hj).eqTrans
    (vcatMat_top A₂ B₂ P₂ Q₂ N₂ i j hi hj)
  simpa only [Δ, A₂, B₂, P₂, Q₂, N₂, i, j, Syn.shift, subst_subMat, subst_vcatMat,
    PTm.subst_zero] using rationalEq_of_eq eq

theorem subMat_vcat_bot (A B P Q N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (vcatMat A B P Q N) P zero Q N) B Q N := by
  refine matEq_intro _ _ Q N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let P₂ := Syn.shift (Syn.shift P)
  let Q₂ := Syn.shift (Syn.shift Q)
  let N₂ := Syn.shift (Syn.shift N)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j N₂ :: lt i Q₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i Q₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j N₂ := Prf.hyp0
  have hPi : Δ ⊢[PRAAx] lt (P₂ + i) (P₂ + Q₂) := add_lt_add_left P₂ hi
  have hs := (subMat_at (vcatMat A₂ B₂ P₂ Q₂ N₂) P₂ zero Q₂ N₂ i j hi hj).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl (P₂ + i)) (zero_add j))
  have hb := (vcatMat_bot A₂ B₂ P₂ Q₂ N₂ (P₂ + i) j (le_add_right P₂ i) hPi hj).eqTrans
    (cell_congr (.eqRefl B₂) (monus_add_self_right P₂ i) (.eqRefl j))
  simpa only [Δ, A₂, B₂, P₂, Q₂, N₂, i, j, Syn.shift, subst_subMat, subst_vcatMat,
    PTm.subst_zero] using rationalEq_of_eq (hs.eqTrans hb)

theorem subMat_full (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat A zero zero M N) A M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j N₂ :: lt i M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  simpa only [Δ, A₂, M₂, N₂, i, j, Syn.shift, subst_subMat, PTm.subst_zero] using
    rationalEq_of_eq (subMat_zero_at A₂ M₂ N₂ i j Prf.hyp1 Prf.hyp0)

theorem positivePivots_congr {A A' m m' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hm : Γ ⊢[PRAAx] m ≐ m')
    (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] positivePivots A' m' := by
  ipra_eqSubsts (positivePivots (var 0) (var 1) : Fm PTm 2) with [hA, hm] from hPos using
    [subst_positivePivots]

theorem metricGram_congr_cols {G V m r r' : PTm n}
    (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] metricGram G V m r ≐ metricGram G V m r' := by
  ipra_congr (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl G, .eqRefl V, .eqRefl m, hr] using [subst_metricGram]

private theorem metricGram_congr_matEq {G G' V V' m r : PTm n}
    (hG : Γ ⊢[PRAAx] matEq G G' m m) (hV : Γ ⊢[PRAAx] matEq V V' m r) :
    Γ ⊢[PRAAx] matEq (metricGram G V m r) (metricGram G' V' m r) r r := by
  unfold metricGram
  exact matMul_congr_matEq
    (matMul_congr_matEq (transpose_congr_matEq hV) hG) hV

private theorem matEq_of_matSub_zero {A B M N : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matSub A B M N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] matEq A B M N := by
  have h1 := matAdd_congr_matEq h (matEq_refl B M N)
  have hLHS : Γ ⊢[PRAAx] matEq (matAdd (matSub A B M N) B M N) A M N := by
    unfold matSub
    exact matEq_trans (matAdd_assoc A (matNeg B M N) B M N)
      (matEq_trans (matAdd_congr_matEq (matEq_refl A M N)
        (matEq_trans (matAdd_comm (matNeg B M N) B M N) (matAdd_neg_cancel B M N)))
        (matAdd_zero_right A M N))
  exact matEq_trans (matEq_symm hLHS) (matEq_trans h1 (matAdd_zero_left B M N))

theorem positivePivots_one_iff (S : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (positivePivots S one) (positive (cell S zero zero)) := by
  refine .andI (.impI ?_) (.impI ?_)
  · have hp := positive_pivot_at (Prf.hyp0 : (positivePivots S one :: Γ) ⊢[PRAAx] positivePivots S one)
      (zero_lt_one (Γ := positivePivots S one :: Γ))
    have hEq := cell_congr (residual_zero (Γ := positivePivots S one :: Γ) S one) (.eqRefl zero) (.eqRefl zero)
    exact positive_congr hEq hp
  · refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let S₁ := Syn.shift S
    let Δ := lt k (Syn.shift (one : PTm n)) :: (positive (cell S zero zero) :: Γ).map Fm.shift
    have hk0 : Δ ⊢[PRAAx] k ≐ zero := by
      have hlt : Δ ⊢[PRAAx] lt k one := by
        simpa only [Δ, shift_one_eq] using Prf.hyp0
      exact lt_one_eq_zero hlt
    have hP0 : Δ ⊢[PRAAx] positive (cell S₁ zero zero) := by
      simpa only [Δ, S₁, Fm.shift, Syn.shift, subst_positive, subst_cell, PTm.subst_zero] using
        (Prf.hyp0 : (positive (cell S zero zero) :: Γ) ⊢[PRAAx] positive (cell S zero zero)).shift.wk
    have hEq : Δ ⊢[PRAAx] cell S₁ zero zero ≐ pivot S₁ (Syn.shift (one : PTm n)) k := by
      have hr0 := residual_zero (Γ := Δ) S₁ (Syn.shift (one : PTm n))
      have hrk := residual_congr (.eqRefl S₁) (.eqRefl (Syn.shift (one : PTm n))) hk0.eqSymm
      have hc := cell_congr (hr0.eqSymm.eqTrans hrk) hk0.eqSymm hk0.eqSymm
      exact hc
    simpa only [Δ, S₁, k, Syn.shift] using positive_congr hEq hP0

/-- Extract column `j` of an `m`-row matrix `W` as an `m × 1` column vector. -/
def colVec (W m j : PTm n) : PTm n := subMat W zero j m one

ipra_subst colVec [subst_subMat, PTm.subst_zero, PTm.subst_succ]

theorem colVec_at (W m j i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (colVec W m j) i zero ≐ cell W i j :=
  (subMat_at W zero j m one i zero hi zero_lt_one).eqTrans
    (cell_congr (.eqRefl W) (zero_add i) (add_zero j))

theorem colVec_congr_matEq {W W' m N j : PTm n}
    (hW : Γ ⊢[PRAAx] matEq W W' m N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (colVec W m j) (colVec W' m j) m one :=
  matEq_subMat (le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m))
    (le_congr (add_one_eq_succ j).eqSymm (.eqRefl N) hj) hW

/-- Append column vector `w` (`m × 1`) to matrix `V` (`m × r`), producing an `m × (r + 1)` matrix. -/
def appendCol (V w m r : PTm n) : PTm n := hcatMat V w m r one

ipra_subst appendCol [subst_hcatMat, PTm.subst_succ, PTm.subst_zero]

private theorem subMat_cols_succ (V m k : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat V zero zero m (succ k))
      (appendCol (subMat V zero zero m k) (colVec V m k) m k) m (succ k) := by
  refine matEq_intro _ _ m (succ k) ?_
  let V₂ := Syn.shift (Syn.shift V)
  let m₂ := Syn.shift (Syn.shift m)
  let k₂ := Syn.shift (Syn.shift k)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j (succ k₂) :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j (succ k₂) := Prf.hyp0
  have eq : Δ ⊢[PRAAx] cell (subMat V₂ zero zero m₂ (succ k₂)) i j ≐
      cell (hcatMat (subMat V₂ zero zero m₂ k₂) (subMat V₂ zero k₂ m₂ one) m₂ k₂ one) i j := by
    have hs := subMat_zero_at V₂ m₂ (succ k₂) i j hi hj
    refine .orE (lt_succ_cases hj) ?_ ?_
    · have hl := hcatMat_left (subMat V₂ zero zero m₂ k₂) (subMat V₂ zero k₂ m₂ one) m₂ k₂ one
        i j hi.wk Prf.hyp0
      have hs0 := subMat_zero_at V₂ m₂ k₂ i j hi.wk Prf.hyp0
      exact hs.wk.eqTrans (hs0.eqSymm.eqTrans hl.eqSymm)
    · let ΔR := (j ≐ k₂) :: Δ
      have hjk : ΔR ⊢[PRAAx] j ≐ k₂ := Prf.hyp0
      have hjSum : ΔR ⊢[PRAAx] lt j (k₂ + one) :=
        lt_congr (.eqRefl j) (add_one_eq_succ k₂).eqSymm hj.wk
      have hkj : ΔR ⊢[PRAAx] le k₂ j := le_congr (.eqRefl k₂) hjk.eqSymm (le_refl k₂)
      have hr := hcatMat_right (subMat V₂ zero zero m₂ k₂) (subMat V₂ zero k₂ m₂ one) m₂ k₂ one
        i j hi.wk hkj hjSum
      have hmon : ΔR ⊢[PRAAx] PTm.monus j k₂ ≐ zero := by
        have h1 : ΔR ⊢[PRAAx] PTm.monus j k₂ ≐ PTm.monus (zero + k₂) k₂ := by
          ipra_congr (PTm.monus (var 0) (var 1) : PTm 2)
            with [hjk.eqTrans (zero_add k₂).eqSymm, .eqRefl k₂] using [PTm.subst_monus]
        exact h1.eqTrans (add_monus zero k₂)
      have hc : ΔR ⊢[PRAAx] cell (subMat V₂ zero k₂ m₂ one) i zero ≐ cell V₂ i k₂ :=
        (subMat_at V₂ zero k₂ m₂ one i zero hi.wk zero_lt_one).eqTrans
          (cell_congr (.eqRefl V₂) (zero_add i) (add_zero k₂))
      have hR := hr.eqTrans ((cell_congr (.eqRefl _) (.eqRefl i) hmon).eqTrans hc)
      exact hs.wk.eqTrans ((cell_congr (.eqRefl V₂) (.eqRefl i) hjk).eqTrans hR.eqSymm)
  simpa only [Δ, V₂, m₂, k₂, i, j, Syn.shift, appendCol, colVec, subst_subMat, subst_hcatMat,
    PTm.subst_zero, PTm.subst_succ] using rationalEq_of_eq eq

/-- Orthogonal residual `(I_m - P_{V,G}) w` of `w` (`m × 1`) relative to `V` (`m × r`) in metric `G`. -/
def orthResidual (G V w m r : PTm n) : PTm n :=
  matMul (metricComplementProjector G V m r) w m m one

ipra_subst orthResidual [subst_matMul, subst_metricComplementProjector, PTm.subst_succ, PTm.subst_zero]

/-- Squared `G`-norm `uᵀ G u` of the orthogonal residual `u = orthResidual G V w m r`. -/
def orthResidualNormSq (G V w m r : PTm n) : PTm n :=
  quadForm G (orthResidual G V w m r) m

ipra_subst orthResidualNormSq [subst_quadForm, subst_orthResidual]

theorem quadForm_pos_or_zero (G v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] positive (quadForm G v m) ⋎ rationalEq (quadForm G v m) scalarZero :=
  .orE (quadForm_pos_or_vecZero G v m hSym hPos)
    (.orI₂ ((quadForm_zero_iff_vecZero G v m hSym.wk hPos.wk).iffMpr Prf.hyp0))
    (.orI₁ Prf.hyp0)

private theorem metricProjector_eq_explicit (G V m r : PTm n) :
    Γ ⊢[PRAAx] matEq (metricProjector G V m r)
      (matMul V (matMul (ratInv (metricGram G V m r) r) (matMul (transpose V m r) G r m m) r r m) m r m)
      m m := by
  unfold metricProjector
  let M := metricGram G V m r
  have a1 := matMul_assoc (Γ := Γ) (matMul V (ratInv M r) m r r) (transpose V m r) G m r m m
  have a2 := matMul_assoc (Γ := Γ) V (ratInv M r) (matMul (transpose V m r) G r m m) m r r m
  exact matEq_trans a1 a2

theorem blockSchur_metricGram_appendCol (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (blockSchur (metricGram G (appendCol V w m r) m (r + one)) r one) zero zero)
      (orthResidualNormSq G V w m r) := by
  let V' := appendCol V w m r
  let R := r + one
  let M := metricGram G V' m R
  let LV := matMul (transpose V m r) G r m m
  let Lv := matMul (transpose w m one) G one m m
  let P := metricProjector G V m r
  let Q := metricComplementProjector G V m r
  have hV'T : Γ ⊢[PRAAx] matEq (transpose V' m R)
      (vcatMat (transpose V m r) (transpose w m one) r one m) R m :=
    transpose_hcatMat V w m r one
  let L_M := matMul (transpose V' m R) G R m m
  have hL : Γ ⊢[PRAAx] matEq L_M (vcatMat LV Lv r one m) R m :=
    matEq_trans (matMul_congr_left G R m m hV'T)
      (matMul_vcat_left (transpose V m r) (transpose w m one) G r one m m)
  have hzr : Γ ⊢[PRAAx] le (zero + r) R :=
    le_congr (zero_add r).eqSymm (.eqRefl R) (le_add_right r one)
  have hr1 : Γ ⊢[PRAAx] le (r + one) R := le_refl R
  have hzm : Γ ⊢[PRAAx] le (zero + m) m :=
    le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)
  have hLTop : Γ ⊢[PRAAx] matEq (subMat L_M zero zero r m) LV r m :=
    matEq_trans (matEq_subMat hzr hzm hL) (subMat_vcat_top LV Lv r one m)
  have hLBot : Γ ⊢[PRAAx] matEq (subMat L_M r zero one m) Lv one m :=
    matEq_trans (matEq_subMat hr1 hzm hL) (subMat_vcat_bot LV Lv r one m)
  have hM11 : Γ ⊢[PRAAx] matEq (subMat M zero zero r r) (metricGram G V m r) r r := by
    unfold M metricGram
    exact matEq_trans (subMat_matMul L_M V' zero zero r r R m R hzr hzr)
      (matMul_congr_matEq hLTop (subMat_hcat_left V w m r one))
  have hM12 : Γ ⊢[PRAAx] matEq (subMat M zero r r one) (matMul LV w r m one) r one := by
    unfold M metricGram
    exact matEq_trans (subMat_matMul L_M V' zero r r one R m R hzr hr1)
      (matMul_congr_matEq hLTop (subMat_hcat_right V w m r one))
  have hM21 : Γ ⊢[PRAAx] matEq (subMat M r zero one r) (matMul Lv V one m r) one r := by
    unfold M metricGram
    exact matEq_trans (subMat_matMul L_M V' r zero one r R m R hr1 hzr)
      (matMul_congr_matEq hLBot (subMat_hcat_left V w m r one))
  have hM22 : Γ ⊢[PRAAx] matEq (subMat M r r one one) (matMul Lv w one m one) one one := by
    unfold M metricGram
    exact matEq_trans (subMat_matMul L_M V' r r one one R m R hr1 hr1)
      (matMul_congr_matEq hLBot (subMat_hcat_right V w m r one))
  have hM11NZ : Γ ⊢[PRAAx] nonzero (determinant (subMat M zero zero r r) r) :=
    nonzero_of_rationalEq hGramNZ (determinant_congr_matEq _ _ r hM11)
  have hInv : Γ ⊢[PRAAx] matEq (ratInv (subMat M zero zero r r) r) (ratInv (metricGram G V m r) r) r r :=
    ratInv_congr_matEq hM11 hM11NZ
  -- Show `(Q w)ᵀ G (Q w) = wᵀ G w - (wᵀ G V) (Vᵀ G V)⁻¹ (Vᵀ G w) = blockSchur M r one`:
  let u := orthResidual G V w m r
  have huT : Γ ⊢[PRAAx] matEq (transpose u m one) (matMul (transpose w m one) (transpose Q m m) one m m) one m :=
    transpose_matMul Q w m m one
  have hQSA : Γ ⊢[PRAAx] matEq (matMul (transpose Q m m) G m m m) (matMul G Q m m m) m m :=
    matEq_symm (metricComplement_self_adjoint G V m r hGsym hGramNZ)
  have hQ2 : Γ ⊢[PRAAx] matEq (matMul Q Q m m m) Q m m :=
    metricComplement_idempotent G V m r hGramNZ
  have huTuG : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose u m one) G one m m) u one m one)
      (matMul Lv u one m one) one one := by
    have s1 := matMul_congr_left u one m one (matMul_congr_left G one m m huT)
    have s2 := matMul_congr_left u one m one
      (matEq_trans (matMul_assoc (transpose w m one) (transpose Q m m) G one m m m)
        (matEq_trans (matMul_congr_right (transpose w m one) one m m hQSA)
          (matEq_symm (matMul_assoc (transpose w m one) G Q one m m m))))
    have hQu : Γ ⊢[PRAAx] matEq (matMul Q u m m one) u m one :=
      matEq_trans (matEq_symm (matMul_assoc Q Q w m m m one)) (matMul_congr_left w m m one hQ2)
    have s3 := matEq_trans (matMul_assoc Lv Q u one m m one) (matMul_congr_right Lv one m one hQu)
    exact matEq_trans s1 (matEq_trans s2 s3)
  have huSub : Γ ⊢[PRAAx] matEq u (matSub w (matMul P w m m one) m one) m one := by
    unfold u orthResidual metricComplementProjector P
    exact matEq_trans (matMul_sub_left (identityMat m) (metricProjector G V m r) w m m one)
      (matSub_congr_matEq (matMul_id_left w m one) (matEq_refl _ m one))
  have hLvU : Γ ⊢[PRAAx] matEq (matMul Lv u one m one)
      (matSub (matMul Lv w one m one) (matMul Lv (matMul P w m m one) one m one) one one) one one :=
    matEq_trans (matMul_congr_right Lv one m one huSub)
      (matMul_sub_right Lv w (matMul P w m m one) one m one)
  have hPw : Γ ⊢[PRAAx] matEq (matMul P w m m one)
      (matMul V (matMul (ratInv (metricGram G V m r) r) (matMul LV w r m one) r r one) m r one) m one := by
    have t1 := matMul_congr_left w m m one (metricProjector_eq_explicit (Γ := Γ) G V m r)
    have t2 := matMul_assoc (Γ := Γ) V (matMul (ratInv (metricGram G V m r) r) LV r r m) w m r m one
    have t3 := matMul_congr_right V m r one (matMul_assoc (Γ := Γ) (ratInv (metricGram G V m r) r) LV w r r m one)
    exact matEq_trans t1 (matEq_trans t2 t3)
  have hLvPw : Γ ⊢[PRAAx] matEq (matMul Lv (matMul P w m m one) one m one)
      (matMul (matMul (subMat M r zero one r) (ratInv (subMat M zero zero r r) r) one r r)
        (subMat M zero r r one) one r one) one one := by
    have a1 := matMul_congr_right Lv one m one hPw
    have a2 := matEq_symm (matMul_assoc (Γ := Γ) Lv V
      (matMul (ratInv (metricGram G V m r) r) (matMul LV w r m one) r r one) one m r one)
    have a3 := matEq_symm (matMul_assoc (Γ := Γ) (matMul Lv V one m r) (ratInv (metricGram G V m r) r)
      (matMul LV w r m one) one r r one)
    have a4 := matMul_congr_matEq (matMul_congr_matEq (matEq_symm hM21) (matEq_symm hInv))
      (matEq_symm hM12)
    exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 a4))
  have hBlock : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose u m one) G one m m) u one m one)
      (blockSchur M r one) one one := by
    unfold blockSchur
    exact matEq_trans huTuG (matEq_trans hLvU (matSub_congr_matEq (matEq_symm hM22) hLvPw))
  have hAt := matEq_at (matEq_symm hBlock) zero_lt_one zero_lt_one
  unfold orthResidualNormSq quadForm bilinearForm
  exact hAt

theorem gram_appendCol_positivePivots (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (hResPos : Γ ⊢[PRAAx] positive (orthResidualNormSq G V w m r)) :
    Γ ⊢[PRAAx] positivePivots (metricGram G (appendCol V w m r) m (r + one)) (r + one) := by
  let V' := appendCol V w m r
  let R := r + one
  let M := metricGram G V' m R
  let LV := matMul (transpose V m r) G r m m
  let Lv := matMul (transpose w m one) G one m m
  let L_M := matMul (transpose V' m R) G R m m
  have hV'T := transpose_hcatMat (Γ := Γ) V w m r one
  have hL : Γ ⊢[PRAAx] matEq L_M (vcatMat LV Lv r one m) R m :=
    matEq_trans (matMul_congr_left G R m m hV'T)
      (matMul_vcat_left (transpose V m r) (transpose w m one) G r one m m)
  have hzr : Γ ⊢[PRAAx] le (zero + r) R :=
    le_congr (zero_add r).eqSymm (.eqRefl R) (le_add_right r one)
  have hzm : Γ ⊢[PRAAx] le (zero + m) m :=
    le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)
  have hLTop : Γ ⊢[PRAAx] matEq (subMat L_M zero zero r m) LV r m :=
    matEq_trans (matEq_subMat hzr hzm hL) (subMat_vcat_top LV Lv r one m)
  have hM11 : Γ ⊢[PRAAx] matEq (subMat M zero zero r r) (metricGram G V m r) r r := by
    unfold M metricGram
    exact matEq_trans (subMat_matMul L_M V' zero zero r r R m R hzr hzr)
      (matMul_congr_matEq hLTop (subMat_hcat_left V w m r one))
  have hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero r r) r :=
    positivePivots_congr_matEq (matEq_symm hM11) hGramPos
  have hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r) :=
    symmetric_positive_nonzero (metricGram G V m r) r (metricGram_symmetric G V m r hGsym) hGramPos
  have hSchurEq := blockSchur_metricGram_appendCol G V w m r hGsym hGramNZ
  have hCellPos : Γ ⊢[PRAAx] positive (cell (blockSchur M r one) zero zero) :=
    positive_of_rationalEq hResPos (rationalEq_symm hSchurEq)
  have hPosS : Γ ⊢[PRAAx] positivePivots (blockSchur M r one) one :=
    (positivePivots_one_iff (blockSchur M r one)).iffMpr hCellPos
  exact positivePivots_bordered_mp M r one (metricGram_symmetric G V' m R hGsym) hPos1 hPosS

theorem gram_appendCol_positivePivots_succ (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (hResPos : Γ ⊢[PRAAx] positive (orthResidualNormSq G V w m r)) :
    Γ ⊢[PRAAx] positivePivots (metricGram G (appendCol V w m r) m (succ r)) (succ r) :=
  positivePivots_congr (metricGram_congr_cols (add_one_eq_succ r)) (add_one_eq_succ r)
    (gram_appendCol_positivePivots G V w m r hGsym hGramPos hResPos)

/-- Expansion coefficients `(Vᵀ G V)⁻¹ Vᵀ G w` (`r × 1`) expressing `P_{V,G} w = V * spanCoeff`. -/
def spanCoeff (G V w m r : PTm n) : PTm n :=
  matMul (ratInv (metricGram G V m r) r) (matMul (transpose V m r) (matMul G w m m one) r m one) r r one

ipra_subst spanCoeff [subst_matMul, subst_ratInv, subst_metricGram, subst_transpose]

private theorem matEq_zeroMat_of_vecZero {v m : PTm n}
    (hv : Γ ⊢[PRAAx] vecZero v m) : Γ ⊢[PRAAx] matEq v (zeroMat m one) m one := by
  refine matEq_intro v (zeroMat m one) m one ?_
  let v₂ := Syn.shift (Syn.shift v)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) (Syn.shift (Syn.shift (one : PTm n))) :: lt (var 1) m₂ ::
    Γ.map (Fm.shift ∘ Fm.shift)
  have hj0 : Δ ⊢[PRAAx] (var 0) ≐ zero := by
    have hlt1 : Δ ⊢[PRAAx] lt (var 0) one := by
      simpa only [Δ, shift_one_eq] using Prf.hyp0
    exact lt_one_eq_zero hlt1
  have hv_at : Δ ⊢[PRAAx] rationalEq (cell v₂ (var 1) zero) scalarZero := by
    have hvv : Δ ⊢[PRAAx] vecZero v₂ m₂ := by
      simpa only [Δ, v₂, m₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_vecZero] using hv.shift.shift.wk.wk
    unfold vecZero at hvv
    have hE := hvv.allE (var 1)
    simp only [v₂, m₂, Fm.subst_imp, subst_lt, subst_rationalEq, subst_cell,
      subst_scalarZero, subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_zero] at hE
    exact hE.impE Prf.hyp1
  have hz := zeroMat_at (Γ := Δ) m₂ (Syn.shift (Syn.shift (one : PTm n))) (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have heq := rationalEq_trans
    (rationalEq_of_eq (cell_congr (.eqRefl v₂) (.eqRefl (var 1)) hj0))
    (rationalEq_trans hv_at (rationalEq_of_eq hz.eqSymm))
  simpa only [Δ, v₂, m₂, Syn.shift, subst_zeroMat] using heq

theorem orthResidualNormSq_zero_implies_in_span (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r))
    (hz : Γ ⊢[PRAAx] rationalEq (orthResidualNormSq G V w m r) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul V (spanCoeff G V w m r) m r one) w m one := by
  have _ := hGramNZ
  let u := orthResidual G V w m r
  have hVec : Γ ⊢[PRAAx] vecZero u m :=
    (quadForm_zero_iff_vecZero G u m hGsym hGpos).iffMp hz
  have huZero : Γ ⊢[PRAAx] matEq u (zeroMat m one) m one :=
    matEq_zeroMat_of_vecZero hVec
  let P := metricProjector G V m r
  have huSub : Γ ⊢[PRAAx] matEq u (matSub w (matMul P w m m one) m one) m one := by
    unfold u orthResidual metricComplementProjector P
    exact matEq_trans (matMul_sub_left (identityMat m) (metricProjector G V m r) w m m one)
      (matSub_congr_matEq (matMul_id_left w m one) (matEq_refl _ m one))
  have hwPw : Γ ⊢[PRAAx] matEq w (matMul P w m m one) m one :=
    matEq_of_matSub_zero (matEq_trans (matEq_symm huSub) huZero)
  have hPwSpan : Γ ⊢[PRAAx] matEq (matMul P w m m one) (matMul V (spanCoeff G V w m r) m r one) m one := by
    let LV := matMul (transpose V m r) G r m m
    have t1 := matMul_congr_left w m m one (metricProjector_eq_explicit (Γ := Γ) G V m r)
    have t2 := matMul_assoc (Γ := Γ) V (matMul (ratInv (metricGram G V m r) r) LV r r m) w m r m one
    have t3 := matMul_congr_right V m r one (matMul_assoc (Γ := Γ) (ratInv (metricGram G V m r) r) LV w r r m one)
    have t4 := matMul_congr_right V m r one
      (matMul_congr_right (ratInv (metricGram G V m r) r) r r one
        (matMul_assoc (Γ := Γ) (transpose V m r) G w r m m one))
    exact matEq_trans t1 (matEq_trans t2 (matEq_trans t3 t4))
  exact matEq_trans (matEq_symm hPwSpan) (matEq_symm hwPw)

theorem metricProjector_eq_id_of_full_rank (G V m : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m m) m)) :
    Γ ⊢[PRAAx] matEq (metricProjector G V m m) (identityMat m) m m := by
  have hDet1 : Γ ⊢[PRAAx] rationalEq (determinant (metricGram G V m m) m)
      (multiply (determinant (matMul (transpose V m m) G m m m) m) (determinant V m)) := by
    unfold metricGram
    exact determinant_matMul (matMul (transpose V m m) G m m m) V m
  have hProdNZ : Γ ⊢[PRAAx]
      nonzero (multiply (determinant (matMul (transpose V m m) G m m m) m) (determinant V m)) :=
    nonzero_of_rationalEq hGramNZ (rationalEq_symm hDet1)
  have hVnz : Γ ⊢[PRAAx] nonzero (determinant V m) :=
    ((nonzero_multiply_iff _ _).iffMp hProdNZ).andE₂
  have hPV : Γ ⊢[PRAAx] matEq (matMul (metricProjector G V m m) V m m m) V m m :=
    metricProjector_mul_V G V m m hGramNZ
  have hVInv := ratInv_mul_right V m hVnz
  have s1 := matEq_symm (matMul_id_right (Γ := Γ) (metricProjector G V m m) m m)
  have s2 := matMul_congr_right (metricProjector G V m m) m m m (matEq_symm hVInv)
  have s3 := matEq_symm (matMul_assoc (Γ := Γ) (metricProjector G V m m) V (ratInv V m) m m m m)
  have s4 := matMul_congr_left (ratInv V m) m m m hPV
  exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 hVInv)))

theorem metricProjector_eq_id_of_gram_pos (G V m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m m) m) :
    Γ ⊢[PRAAx] matEq (metricProjector G V m m) (identityMat m) m m :=
  metricProjector_eq_id_of_full_rank G V m
    (symmetric_positive_nonzero (metricGram G V m m) m (metricGram_symmetric G V m m hGsym) hGramPos)

/-- Bounded formula encoding positivity of a rational expression. -/
def positiveB {k : ℕ} (x : PTm k) : BFm k :=
  .lt (numeratorOf x).neg (numeratorOf x).pos

/-- Bounded formula encoding `positivePivots M m`. -/
def positivePivotsB {k : ℕ} (M m : PTm k) : BFm k :=
  .all m (positiveB (pivot (Syn.shift M) (Syn.shift m) (var 0)))

private theorem formula_positivePivotsB {k : ℕ} (M m : PTm k) :
    formula (positivePivotsB M m) = positivePivots M m := rfl

private theorem zero_row_subIdentity_mul (r k c : PTm n) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (subMat (identityMat r) zero zero r k) c r k one) k zero) scalarZero := by
  let ISub := subMat (identityMat r) zero zero r k
  have hEmb := matMul_cell_embedding (Γ := Γ) ISub c r k one k zero hk zero_lt_one
  have hTerms : Γ ⊢[PRAAx] GaussianRationalMatrixFiniteSums.zeroTerms
      GaussianRationalMatrixFiniteSums.scalarBody k
      (GaussianRationalMatrixFiniteSums.scalarData
        (RationalRowSpanGaussianEmbedding.matrix ISub r k)
        (RationalRowSpanGaussianEmbedding.matrix c k one) k zero) := by
    ipra_enter [hj]
    let j : PTm (n + 1) := var 0
    let k' := Syn.shift k
    let r' := Syn.shift r
    let Δ := lt j k' :: Γ.map Fm.shift
    have hjlt : Δ ⊢[PRAAx] lt j k' := Prf.hyp0
    have hklt : Δ ⊢[PRAAx] lt k' r' := by
      simpa only [Δ, k', r', Fm.shift, subst_lt, Syn.shift] using hk.shift.wk
    have hjr : Δ ⊢[PRAAx] lt j r' := le_trans hjlt (le_of_lt hklt)
    have hne : Δ ⊢[PRAAx] neg (k' ≐ j) := by
      refine .impI ?_
      have hlt := lt_congr (Prf.hyp0 : ((k' ≐ j) :: Δ) ⊢[PRAAx] k' ≐ j).eqSymm (.eqRefl k') hjlt.wk
      exact lt_irrefl k' _ hlt
    have hI0 := (subMat_zero_at (identityMat r') r' k' k' j hklt hjlt).eqTrans
      (identityMat_off r' k' j hklt hjr hne)
    have hMat0 : Δ ⊢[PRAAx]
        cell (Syn.shift (RationalRowSpanGaussianEmbedding.matrix ISub r k)) k' j ≐
          GaussianRationalHorner.qzero := by
      simpa only [Δ, ISub, r', k', j, Syn.shift, RationalRowSpanGaussianEmbedding.subst_matrix,
        subst_subMat, subst_identityMat, PTm.subst_zero] using
        (RationalRowSpanGaussianEmbedding.matrix_lookup (subMat (identityMat r') zero zero r' k')
          r' k' k' j hklt hjlt).eqTrans ((embed_congr hI0).eqTrans embed_zero)
    have hBod := scalar_body_at (Γ := Δ)
      (Syn.shift (RationalRowSpanGaussianEmbedding.matrix ISub r k))
      (Syn.shift (RationalRowSpanGaussianEmbedding.matrix c k one)) k' (Syn.shift (zero : PTm n)) j
    have hZ := hBod.eqTrans
      ((GaussianRationalSyntheticDivision.qmul_congr hMat0 (.eqRefl _)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_left _))
    simpa only [Δ, ISub, k', r', j, Syn.shift, subst_scalarData,
      RationalRowSpanGaussianEmbedding.subst_matrix, PTm.subst_zero, PTm.subst_succ] using hZ
  have hSum0 := GaussianRationalMatrixFiniteSums.sum_zero_of_terms
    GaussianRationalMatrixFiniteSums.scalarBody k _ hTerms
  exact (embed_eq_iff _ _).iffMp (hEmb.eqTrans (hSum0.eqTrans embed_zero.eqSymm))

theorem positivePivots_metricGram_of_leftInv (G L V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hLeft : Γ ⊢[PRAAx] matEq (matMul L V r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r := by
  let G₁ := Syn.shift G
  let L₁ := Syn.shift L
  let V₁ := Syn.shift V
  let m₁ := Syn.shift m
  let r₁ := Syn.shift r
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) r₁)
      (positivePivotsB (metricGram G₁ (subMat V₁ zero zero m₁ (var 0)) m₁ (var 0)) (var 0))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) r₁ ⟶
      positivePivots (metricGram G₁ (subMat V₁ zero zero m₁ (var 0)) m₁ (var 0)) (var 0)
  have hform : formula invB = invFm := rfl
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hform ?_ ?_
    · dsimp only [invFm, G₁, L₁, V₁, m₁, r₁]
      ipra_ind_simp [subst_le, subst_positivePivots, subst_metricGram, subst_subMat,
        PTm.subst_zero, subst_inst_shift]
      exact .impI (positivePivots_zero _)
    · dsimp only [invFm, G₁, L₁, V₁, m₁, r₁]
      ipra_ind_simp [subst_le, subst_positivePivots, subst_metricGram, subst_subMat,
        PTm.subst_zero, subst_repl_shift]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let Δ := lt k r₁ :: invFm :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k r₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] positivePivots (metricGram G₁ (subMat V₁ zero zero m₁ k) m₁ k) k :=
        Prf.hyp1.impE (le_of_lt hk)
      have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hGsym.shift.wk.wk
      have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hGpos.shift.wk.wk
      have hLeft₁ : Δ ⊢[PRAAx] matEq (matMul L₁ V₁ r₁ m₁ r₁) (identityMat r₁) r₁ r₁ := by
        simpa only [Δ, L₁, V₁, r₁, m₁, Fm.shift, Syn.shift, subst_matEq, subst_matMul,
          subst_identityMat] using hLeft.shift.wk.wk
      let Vk := subMat V₁ zero zero m₁ k
      let vk := colVec V₁ m₁ k
      let Vnext := appendCol Vk vk m₁ k
      have hVsucc : Δ ⊢[PRAAx] matEq (subMat V₁ zero zero m₁ (succ k)) Vnext m₁ (succ k) :=
        subMat_cols_succ V₁ m₁ k
      have hGsucc : Δ ⊢[PRAAx]
          matEq (metricGram G₁ (subMat V₁ zero zero m₁ (succ k)) m₁ (succ k))
            (metricGram G₁ Vnext m₁ (succ k)) (succ k) (succ k) :=
        metricGram_congr_matEq (matEq_refl G₁ m₁ m₁) hVsucc
      refine .orE (quadForm_pos_or_zero G₁ (orthResidual G₁ Vk vk m₁ k) m₁ hGsym₁ hGpos₁) ?_ ?_
      · have hResPos : (positive (quadForm G₁ (orthResidual G₁ Vk vk m₁ k) m₁) :: Δ) ⊢[PRAAx]
            positive (orthResidualNormSq G₁ Vk vk m₁ k) := Prf.hyp0
        have hPosNext := gram_appendCol_positivePivots_succ G₁ Vk vk m₁ k hGsym₁.wk ih.wk hResPos
        exact positivePivots_congr_matEq (matEq_symm hGsucc.wk) hPosNext
      · let ΔZ := rationalEq (quadForm G₁ (orthResidual G₁ Vk vk m₁ k) m₁) scalarZero :: Δ
        have hGramNZ : ΔZ ⊢[PRAAx] nonzero (determinant (metricGram G₁ Vk m₁ k) k) :=
          symmetric_positive_nonzero (metricGram G₁ Vk m₁ k) k
            (metricGram_symmetric G₁ Vk m₁ k hGsym₁.wk) ih.wk
        have hz : ΔZ ⊢[PRAAx] rationalEq (orthResidualNormSq G₁ Vk vk m₁ k) scalarZero := Prf.hyp0
        have hSpan := orthResidualNormSq_zero_implies_in_span G₁ Vk vk m₁ k
          hGsym₁.wk hGpos₁.wk hGramNZ hz
        let c := spanCoeff G₁ Vk vk m₁ k
        have hMulL := matMul_congr_right L₁ r₁ m₁ one hSpan
        have hAssoc : ΔZ ⊢[PRAAx]
            matEq (matMul (matMul L₁ Vk r₁ m₁ k) c r₁ k one) (matMul L₁ vk r₁ m₁ one) r₁ one :=
          matEq_trans (matMul_assoc L₁ Vk c r₁ m₁ k one) hMulL
        have hLeSucc : ΔZ ⊢[PRAAx] le (k + one) r₁ :=
          le_congr (add_one_eq_succ k).eqSymm (.eqRefl r₁) hk.wk
        have hLvk : ΔZ ⊢[PRAAx] matEq (matMul L₁ vk r₁ m₁ one) (colVec (identityMat r₁) r₁ k) r₁ one :=
          matEq_trans (matMul_subMat_cols L₁ V₁ r₁ m₁ k one r₁ hLeSucc)
            (colVec_congr_matEq hLeft₁.wk hk.wk)
        have hOne : ΔZ ⊢[PRAAx] rationalEq (cell (matMul L₁ vk r₁ m₁ one) k zero) scalarOne :=
          rationalEq_trans (matEq_at hLvk hk.wk zero_lt_one)
            (rationalEq_of_eq ((colVec_at (identityMat r₁) r₁ k k hk.wk).eqTrans
              (identityMat_diag r₁ k k hk.wk hk.wk (.eqRefl k))))
        have hLek : ΔZ ⊢[PRAAx] le (zero + k) r₁ :=
          le_congr (zero_add k).eqSymm (.eqRefl r₁) (le_of_lt hk.wk)
        have hLVk : ΔZ ⊢[PRAAx] matEq (matMul L₁ Vk r₁ m₁ k) (subMat (identityMat r₁) zero zero r₁ k) r₁ k :=
          matEq_trans (matMul_subMat_cols L₁ V₁ r₁ m₁ zero k r₁ hLek)
            (matEq_subMat (le_congr (zero_add r₁).eqSymm (.eqRefl r₁) (le_refl r₁)) hLek hLeft₁.wk)
        have hZeroRow := zero_row_subIdentity_mul (Γ := ΔZ) r₁ k c hk.wk
        have hZero := rationalEq_trans (matEq_at (matMul_congr_left c r₁ k one hLVk) hk.wk zero_lt_one) hZeroRow
        have hOneZero : ΔZ ⊢[PRAAx] rationalEq scalarOne scalarZero :=
          rationalEq_trans (rationalEq_symm hOne)
            (rationalEq_trans (rationalEq_symm (matEq_at hAssoc hk.wk zero_lt_one)) hZero)
        exact not_nonzero_of_rationalEq_zero hOneZero scalar_one_nonzero
  have hr := hall.allE r
  simp only [invFm, G₁, L₁, V₁, m₁, r₁, Fm.subst_imp, subst_le, subst_positivePivots,
    subst_metricGram, subst_subMat, PTm.subst_zero, subst_inst_shift, Syn.subst_var, Syn.inst_zero] at hr
  have hSubPos := hr.impE (le_refl r)
  have hFull := metricGram_congr_matEq (matEq_refl (Γ := Γ) G m m) (subMat_full V m r)
  exact positivePivots_congr_matEq hFull hSubPos

theorem matEq_gramMatrix_metricGram (G B m : PTm n) :
    Γ ⊢[PRAAx] matEq (gramMatrix G B m) (metricGram G B m m) m m := by
  unfold gramMatrix metricGram
  have h1 := matEq_symm (matEq_matMul_product (Γ := Γ) (transpose B m m) G m)
  have h2 := matEq_symm (matEq_matMul_product (Γ := Γ) (RationalMatrixProductDeterminant.product (transpose B m m) G m) B m)
  exact matEq_trans h2 (matMul_congr_left B m m m h1)

theorem positivePivots_gramMatrix_of_nonzero_det (G B m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hBnz : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] positivePivots (gramMatrix G B m) m :=
  positivePivots_congr_matEq (matEq_symm (matEq_gramMatrix_metricGram G B m))
    (positivePivots_metricGram_of_leftInv G (ratInv B m) B m m hGsym hGpos (ratInv_mul_left B m hBnz))

/-! ## Section 2: `G`-Orthogonal Projector Uniqueness and Subspace Algebra -/

private theorem matNeg_neg (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg (matNeg A M N) M N) A M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j N₂ :: lt i M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j N₂ := Prf.hyp0
  have eq := (matNeg_at (matNeg A₂ M₂ N₂) M₂ N₂ i j hi hj).eqTrans
    ((negative_congr (matNeg_at A₂ M₂ N₂ i j hi hj)).eqTrans
      (negative_involution (cell A₂ i j)))
  simpa only [Δ, A₂, M₂, N₂, i, j, Syn.shift, subst_matNeg] using
    rationalEq_trans (rationalEq_of_eq eq) (rationalEq_recode (cell A₂ i j))

private theorem matMul_neg_right (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matNeg B K N) M K N) (matNeg (matMul A B M K N) M N) M N := by
  have hSubB := matSub_zero_left (Γ := Γ) B K N
  have hSubAB := matSub_zero_left (Γ := Γ) (matMul A B M K N) M N
  have h1 := matMul_congr_right A M K N (matEq_symm hSubB)
  have h2 := matMul_sub_right (Γ := Γ) A (zeroMat K N) B M K N
  have h3 := matSub_congr_matEq (matMul_zero_right (Γ := Γ) M K N A) (matEq_refl (Γ := Γ) (matMul A B M K N) M N)
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 hSubAB))

private theorem matMul_neg_left (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matNeg A M K) B M K N) (matNeg (matMul A B M K N) M N) M N := by
  have hSubA := matSub_zero_left (Γ := Γ) A M K
  have hSubAB := matSub_zero_left (Γ := Γ) (matMul A B M K N) M N
  have h1 := matMul_congr_left B M K N (matEq_symm hSubA)
  have h2 := matMul_sub_left (Γ := Γ) (zeroMat M K) A B M K N
  have h3 := matSub_congr_matEq (matMul_zero_left (Γ := Γ) M K N B) (matEq_refl (Γ := Γ) (matMul A B M K N) M N)
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 hSubAB))

private theorem matMul_add_right (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matAdd B C K N) M K N)
      (matAdd (matMul A B M K N) (matMul A C M K N) M N) M N := by
  have hB : Γ ⊢[PRAAx] matEq (matAdd B C K N) (matSub B (matNeg C K N) K N) K N := by
    unfold matSub
    exact matEq_symm (matAdd_congr_matEq (matEq_refl B K N) (matNeg_neg C K N))
  have h1 := matMul_congr_right A M K N hB
  have h2 := matMul_sub_right (Γ := Γ) A B (matNeg C K N) M K N
  have h3 := matSub_congr_matEq (matEq_refl (Γ := Γ) (matMul A B M K N) M N) (matMul_neg_right (Γ := Γ) A C M K N)
  have h4 : Γ ⊢[PRAAx] matEq (matSub (matMul A B M K N) (matNeg (matMul A C M K N) M N) M N)
      (matAdd (matMul A B M K N) (matMul A C M K N) M N) M N := by
    unfold matSub
    exact matAdd_congr_matEq (matEq_refl (matMul A B M K N) M N) (matNeg_neg (matMul A C M K N) M N)
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 h4))

private theorem matMul_add_left (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matAdd A B M K) C M K N)
      (matAdd (matMul A C M K N) (matMul B C M K N) M N) M N := by
  have hA : Γ ⊢[PRAAx] matEq (matAdd A B M K) (matSub A (matNeg B M K) M K) M K := by
    unfold matSub
    exact matEq_symm (matAdd_congr_matEq (matEq_refl A M K) (matNeg_neg B M K))
  have h1 := matMul_congr_left C M K N hA
  have h2 := matMul_sub_left (Γ := Γ) A (matNeg B M K) C M K N
  have h3 := matSub_congr_matEq (matEq_refl (Γ := Γ) (matMul A C M K N) M N) (matMul_neg_left (Γ := Γ) B C M K N)
  have h4 : Γ ⊢[PRAAx] matEq (matSub (matMul A C M K N) (matNeg (matMul B C M K N) M N) M N)
      (matAdd (matMul A C M K N) (matMul B C M K N) M N) M N := by
    unfold matSub
    exact matAdd_congr_matEq (matEq_refl (matMul A C M K N) M N) (matNeg_neg (matMul B C M K N) M N)
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 h4))

private theorem cancel_G_left {G A B m : PTm n}
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (h : Γ ⊢[PRAAx] matEq (matMul G A m m m) (matMul G B m m m) m m) :
    Γ ⊢[PRAAx] matEq A B m m := by
  have hMul := matMul_congr_right (ratInv G m) m m m h
  have hInvL := ratInv_mul_left G m hGnz
  have hL := matEq_trans (matEq_symm (matMul_id_left (Γ := Γ) A m m))
    (matEq_trans (matMul_congr_left A m m m (matEq_symm hInvL))
      (matMul_assoc (Γ := Γ) (ratInv G m) G A m m m m))
  have hR := matEq_trans (matEq_symm (matMul_id_left (Γ := Γ) B m m))
    (matEq_trans (matMul_congr_left B m m m (matEq_symm hInvL))
      (matMul_assoc (Γ := Γ) (ratInv G m) G B m m m m))
  exact matEq_trans hL (matEq_trans hMul (matEq_symm hR))

theorem orthProjector_congr_matEq {G P P' m : PTm n}
    (hPP' : Γ ⊢[PRAAx] matEq P P' m m) (hP : Γ ⊢[PRAAx] orthProjector G P m) :
    Γ ⊢[PRAAx] orthProjector G P' m :=
  .andI (matEq_trans (matMul_congr_matEq (matEq_symm hPP') (matEq_symm hPP'))
    (matEq_trans hP.andE₁ hPP')) (selfAdjoint_congr_matEq hPP' hP.andE₂)

theorem orthProjector_absorb_right_of_left (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m) :
    Γ ⊢[PRAAx] matEq (matMul Q P m m m) Q m m := by
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hQTPT : Γ ⊢[PRAAx] matEq (matMul (transpose Q m m) (transpose P m m) m m m) (transpose Q m m) m m :=
    matEq_trans (matEq_symm (transpose_matMul P Q m m m)) (transpose_congr_matEq hPQ)
  have hGQP : Γ ⊢[PRAAx] matEq (matMul G (matMul Q P m m m) m m m) (matMul G Q m m m) m m := by
    have s1 := matEq_symm (matMul_assoc (Γ := Γ) G Q P m m m m)
    have s2 := matMul_congr_left P m m m hQ.andE₂
    have s3 := matMul_assoc (Γ := Γ) (transpose Q m m) G P m m m m
    have s4 := matMul_congr_right (transpose Q m m) m m m hP.andE₂
    have s5 := matEq_symm (matMul_assoc (Γ := Γ) (transpose Q m m) (transpose P m m) G m m m m)
    have s6 := matMul_congr_left G m m m hQTPT
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
      (matEq_trans s5 (matEq_trans s6 (matEq_symm hQ.andE₂))))))
  exact cancel_G_left hGnz hGQP

theorem orthProjector_absorb_left_of_right (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hQP : Γ ⊢[PRAAx] matEq (matMul Q P m m m) Q m m) :
    Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m := by
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hPTQT : Γ ⊢[PRAAx] matEq (matMul (transpose P m m) (transpose Q m m) m m m) (transpose Q m m) m m :=
    matEq_trans (matEq_symm (transpose_matMul Q P m m m)) (transpose_congr_matEq hQP)
  have hGPQ : Γ ⊢[PRAAx] matEq (matMul G (matMul P Q m m m) m m m) (matMul G Q m m m) m m := by
    have s1 := matEq_symm (matMul_assoc (Γ := Γ) G P Q m m m m)
    have s2 := matMul_congr_left Q m m m hP.andE₂
    have s3 := matMul_assoc (Γ := Γ) (transpose P m m) G Q m m m m
    have s4 := matMul_congr_right (transpose P m m) m m m hQ.andE₂
    have s5 := matEq_symm (matMul_assoc (Γ := Γ) (transpose P m m) (transpose Q m m) G m m m m)
    have s6 := matMul_congr_left G m m m hPTQT
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
      (matEq_trans s5 (matEq_trans s6 (matEq_symm hQ.andE₂))))))
  exact cancel_G_left hGnz hGPQ

theorem orthProjector_eq_of_mutual_absorb (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m)
    (hQP : Γ ⊢[PRAAx] matEq (matMul Q P m m m) P m m) :
    Γ ⊢[PRAAx] matEq P Q m m :=
  matEq_trans (matEq_symm hQP) (orthProjector_absorb_right_of_left G P Q m hGsym hGpos hP hQ hPQ)

theorem orthProjector_sub_of_absorb (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m) :
    Γ ⊢[PRAAx]
      orthProjector G (matSub P Q m m) m ⋏
      matEq (matMul (matSub P Q m m) Q m m m) (zeroMat m m) m m ⋏
      matEq (matMul Q (matSub P Q m m) m m m) (zeroMat m m) m m := by
  let R := matSub P Q m m
  have hQP := orthProjector_absorb_right_of_left G P Q m hGsym hGpos hP hQ hPQ
  have hRQ : Γ ⊢[PRAAx] matEq (matMul R Q m m m) (zeroMat m m) m m :=
    matEq_trans (matMul_sub_left P Q Q m m m)
      (matEq_trans (matSub_congr_matEq hPQ hQ.andE₁) (matSub_self Q m m))
  have hQR : Γ ⊢[PRAAx] matEq (matMul Q R m m m) (zeroMat m m) m m :=
    matEq_trans (matMul_sub_right Q P Q m m m)
      (matEq_trans (matSub_congr_matEq hQP hQ.andE₁) (matSub_self Q m m))
  have hPR : Γ ⊢[PRAAx] matEq (matMul P R m m m) R m m :=
    matEq_trans (matMul_sub_right P P Q m m m) (matSub_congr_matEq hP.andE₁ hPQ)
  have hR2 : Γ ⊢[PRAAx] matEq (matMul R R m m m) R m m :=
    matEq_trans (matMul_sub_left P Q R m m m)
      (matEq_trans (matSub_congr_matEq hPR hQR) (matSub_zero_right R m m))
  have hRSA : Γ ⊢[PRAAx] selfAdjoint G R m := selfAdjoint_sub hP.andE₂ hQ.andE₂
  exact .andI (.andI hR2 hRSA) (.andI hRQ hQR)

theorem metricProjector_prefix_absorb (G V1 V2 m p q : PTm n)
    (hGram12NZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G (hcatMat V1 V2 m p q) m (p + q)) (p + q))) :
    Γ ⊢[PRAAx] matEq
      (matMul (metricProjector G (hcatMat V1 V2 m p q) m (p + q)) (metricProjector G V1 m p) m m m)
      (metricProjector G V1 m p) m m := by
  let V := hcatMat V1 V2 m p q
  let P12 := metricProjector G V m (p + q)
  have hPV : Γ ⊢[PRAAx] matEq (matMul P12 V m m (p + q)) V m (p + q) :=
    metricProjector_mul_V G V m (p + q) hGram12NZ
  have hzp : Γ ⊢[PRAAx] le (zero + p) (p + q) :=
    le_congr (zero_add p).eqSymm (.eqRefl (p + q)) (le_add_right p q)
  have hzm : Γ ⊢[PRAAx] le (zero + m) m :=
    le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)
  have hV1Sub : Γ ⊢[PRAAx] matEq (subMat V zero zero m p) V1 m p :=
    subMat_hcat_left V1 V2 m p q
  have hPV1 : Γ ⊢[PRAAx] matEq (matMul P12 V1 m m p) V1 m p := by
    have s1 := matMul_congr_right P12 m m p (matEq_symm hV1Sub)
    have s2 := matMul_subMat_cols P12 V m m zero p (p + q) hzp
    have s3 := matEq_subMat hzm hzp hPV
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 hV1Sub))
  let Tail := matMul (ratInv (metricGram G V1 m p) p) (matMul (transpose V1 m p) G p m m) p p m
  have hP1 := metricProjector_eq_explicit (Γ := Γ) G V1 m p
  have a1 := matMul_congr_right P12 m m m hP1
  have a2 := matEq_symm (matMul_assoc (Γ := Γ) P12 V1 Tail m m p m)
  have a3 := matMul_congr_left Tail m p m hPV1
  exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 (matEq_symm hP1)))

theorem metricProjector_suffix_absorb (G V1 V2 m p q : PTm n)
    (hGram12NZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G (hcatMat V1 V2 m p q) m (p + q)) (p + q))) :
    Γ ⊢[PRAAx] matEq
      (matMul (metricProjector G (hcatMat V1 V2 m p q) m (p + q)) (metricProjector G V2 m q) m m m)
      (metricProjector G V2 m q) m m := by
  let V := hcatMat V1 V2 m p q
  let P12 := metricProjector G V m (p + q)
  have hPV : Γ ⊢[PRAAx] matEq (matMul P12 V m m (p + q)) V m (p + q) :=
    metricProjector_mul_V G V m (p + q) hGram12NZ
  have hpq : Γ ⊢[PRAAx] le (p + q) (p + q) := le_refl (p + q)
  have hzm : Γ ⊢[PRAAx] le (zero + m) m :=
    le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)
  have hV2Sub : Γ ⊢[PRAAx] matEq (subMat V zero p m q) V2 m q :=
    subMat_hcat_right V1 V2 m p q
  have hPV2 : Γ ⊢[PRAAx] matEq (matMul P12 V2 m m q) V2 m q := by
    have s1 := matMul_congr_right P12 m m q (matEq_symm hV2Sub)
    have s2 := matMul_subMat_cols P12 V m m p q (p + q) hpq
    have s3 := matEq_subMat hzm hpq hPV
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 hV2Sub))
  let Tail := matMul (ratInv (metricGram G V2 m q) q) (matMul (transpose V2 m q) G q m m) q q m
  have hP2 := metricProjector_eq_explicit (Γ := Γ) G V2 m q
  have a1 := matMul_congr_right P12 m m m hP2
  have a2 := matEq_symm (matMul_assoc (Γ := Γ) P12 V2 Tail m m q m)
  have a3 := matMul_congr_left Tail m q m hPV2
  exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 (matEq_symm hP2)))

theorem orthProjector_zero_comm (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ0 : Γ ⊢[PRAAx] matEq (matMul P Q m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul Q P m m m) (zeroMat m m) m m := by
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hQTPT : Γ ⊢[PRAAx] matEq (matMul (transpose Q m m) (transpose P m m) m m m) (zeroMat m m) m m :=
    matEq_trans (matEq_symm (transpose_matMul P Q m m m))
      (matEq_trans (transpose_congr_matEq hPQ0) (transpose_zeroMat m m))
  have hGQP : Γ ⊢[PRAAx] matEq (matMul G (matMul Q P m m m) m m m) (matMul G (zeroMat m m) m m m) m m := by
    have s1 := matEq_symm (matMul_assoc (Γ := Γ) G Q P m m m m)
    have s2 := matMul_congr_left P m m m hQ.andE₂
    have s3 := matMul_assoc (Γ := Γ) (transpose Q m m) G P m m m m
    have s4 := matMul_congr_right (transpose Q m m) m m m hP.andE₂
    have s5 := matEq_symm (matMul_assoc (Γ := Γ) (transpose Q m m) (transpose P m m) G m m m m)
    have s6 := matMul_congr_left G m m m hQTPT
    have s7 := matMul_zero_left (Γ := Γ) m m m G
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
      (matEq_trans s5 (matEq_trans s6 (matEq_trans s7 (matEq_symm (matMul_zero_right m m m G))))))))
  exact cancel_G_left hGnz hGQP

theorem orthProjector_sum_orthogonal (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ0 : Γ ⊢[PRAAx] matEq (matMul P Q m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] orthProjector G (matAdd P Q m m) m := by
  have hQP0 := orthProjector_zero_comm G P Q m hGsym hGpos hP hQ hPQ0
  have hExp1 := matMul_add_left (Γ := Γ) P Q (matAdd P Q m m) m m m
  have hL1 := matEq_trans (matMul_add_right (Γ := Γ) P P Q m m m)
    (matEq_trans (matAdd_congr_matEq hP.andE₁ hPQ0) (matAdd_zero_right P m m))
  have hL2 := matEq_trans (matMul_add_right (Γ := Γ) Q P Q m m m)
    (matEq_trans (matAdd_congr_matEq hQP0 hQ.andE₁) (matAdd_zero_left Q m m))
  have hIdem := matEq_trans hExp1 (matAdd_congr_matEq hL1 hL2)
  exact .andI hIdem (selfAdjoint_add hP.andE₂ hQ.andE₂)

/-! ## Section 3: Primitive-Recursive Column-Block Absorption and Kernel-Complement Projector -/

/-- Characteristic indicator `1` if `0 < x` (rationally), `0` otherwise. -/
def isPos (x : PTm n) : PTm n :=
  isLt (numeratorOf x).neg (numeratorOf x).pos

ipra_subst isPos [subst_isLt, numeratorOf, subst_fstT, subst_sndT]

theorem isPos_of_positive {x : PTm n} (h : Γ ⊢[PRAAx] positive x) :
    Γ ⊢[PRAAx] isPos x ≐ one :=
  isLt_of_lt h

theorem isPos_of_nonpos {x : PTm n}
    (h : Γ ⊢[PRAAx] le (numeratorOf x).pos (numeratorOf x).neg) :
    Γ ⊢[PRAAx] isPos x ≐ zero :=
  isLt_of_le h

theorem isPos_of_rationalEq_zero {x : PTm n} (h : Γ ⊢[PRAAx] rationalEq x scalarZero) :
    Γ ⊢[PRAAx] isPos x ≐ zero := by
  have hZ : ZT.toZ Γ (numeratorOf x) = 0 :=
    toZ_numeratorOf_zero_of_zabs_zero (zabs_eq_zero_of_rationalEq_zero h)
  have hEq : Γ ⊢[PRAAx] (numeratorOf x).pos ≐ (numeratorOf x).neg := by
    apply deriveNat
    simp only [ZT.toZ] at hZ
    linear_combination hZ
  exact isPos_of_nonpos (le_congr hEq.eqSymm (.eqRefl _) (le_refl _))

/-- Constant `1 × 1` matrix with `(0, 0)` entry equal to `c`. -/
def const1x1 (c : PTm n) : PTm n := table (var 2) one one c

ipra_subst const1x1 [subst_table, PTm.subst_succ, PTm.subst_zero]

theorem const1x1_at (c : PTm n) : Γ ⊢[PRAAx] cell (const1x1 c) zero zero ≐ c := by
  refine (table_lookup (var 2) one one c zero zero zero_lt_one zero_lt_one).eqTrans ?_
  simp only [inst3, Syn.subst_var, Matrix.cons_val_two]
  exact .eqRefl c

theorem metricProjector_zero_cols (G K m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricProjector G K m zero) (zeroMat m m) m m := by
  have hP := metricProjector_eq_explicit (Γ := Γ) G K m zero
  have hZ := matMul_zero_inner (Γ := Γ) K
    (matMul (ratInv (metricGram G K m zero) zero) (matMul (transpose K m zero) G zero m m) zero zero m) m m
  exact matEq_trans hP hZ

private theorem colVec_appendCol_left (V w m r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] matEq (colVec (appendCol V w m r) m j) (colVec V m j) m one := by
  let V' := appendCol V w m r
  have hzm : Γ ⊢[PRAAx] le (zero + m) m := le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)
  have hjr : Γ ⊢[PRAAx] le (j + one) r :=
    le_congr (add_one_eq_succ j).eqSymm (.eqRefl r) hj
  have hNest := matEq_subMat_subMat (Γ := Γ) (A := V') (r0 := zero) (c0 := zero) (M0 := m) (N0 := r)
    (r1 := zero) (c1 := j) (M := m) (N := one) hzm hjr
  have hClean : Γ ⊢[PRAAx]
      subMat V' (zero + zero) (zero + j) m one ≐ colVec V' m j := by
    unfold colVec
    ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl V', zero_add zero, zero_add j, .eqRefl m, .eqRefl one] using [subst_subMat]
  have hSub := matEq_subMat hzm hjr (subMat_hcat_left V w m r one)
  exact matEq_trans (matEq_congr hClean (.eqRefl _) (.eqRefl m) (.eqRefl one) (matEq_symm hNest)) hSub

private theorem colVec_appendCol_right (V w m r : PTm n) :
    Γ ⊢[PRAAx] matEq (colVec (appendCol V w m r) m r) w m one :=
  subMat_hcat_right V w m r one

theorem metricProjector_congr_cols {G V m r r' : PTm n} (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] metricProjector G V m r ≐ metricProjector G V m r' := by
  ipra_congr (metricProjector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl G, .eqRefl V, .eqRefl m, hr] using [subst_metricProjector]

private theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N :=
  matEq_congr (.eqRefl A) h (.eqRefl M) (.eqRefl N) (matEq_refl A M N)

private theorem quadForm_congr_vec {G u u' m : PTm n}
    (h : Γ ⊢[PRAAx] matEq u u' m one) :
    Γ ⊢[PRAAx] rationalEq (quadForm G u m) (quadForm G u' m) :=
  matEq_at (matMul_congr_matEq (matMul_congr_left G one m m (transpose_congr_matEq h)) h)
    zero_lt_one zero_lt_one

private theorem positive_metricGram_1x1 {G u m : PTm n}
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (huPos : Γ ⊢[PRAAx] positive (quadForm G u m)) :
    Γ ⊢[PRAAx] positivePivots (metricGram G u m one) one ⋏
      nonzero (determinant (metricGram G u m one) one) := by
  have hp : Γ ⊢[PRAAx] positive (cell (metricGram G u m one) zero zero) := by
    unfold metricGram
    exact huPos
  have hPos : Γ ⊢[PRAAx] positivePivots (metricGram G u m one) one :=
    (positivePivots_one_iff (metricGram G u m one)).iffMpr hp
  have hNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G u m one) one) :=
    symmetric_positive_nonzero (metricGram G u m one) one (metricGram_symmetric G u m one hGsym) hPos
  exact .andI hPos hNZ

theorem metricProjector_appendCol_eq_add (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (hResPos : Γ ⊢[PRAAx] positive (orthResidualNormSq G V w m r)) :
    let u := orthResidual G V w m r
    Γ ⊢[PRAAx] matEq (metricProjector G (appendCol V w m r) m (succ r))
      (matAdd (metricProjector G V m r) (metricProjector G u m one) m m) m m := by
  intro u
  let V' := appendCol V w m r
  let PV := metricProjector G V m r
  let Pu := metricProjector G u m one
  let PV'sum := metricProjector G V' m (r + one)
  have hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r) :=
    symmetric_positive_nonzero (metricGram G V m r) r (metricGram_symmetric G V m r hGsym) hGramPos
  have huNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G u m one) one) :=
    (positive_metricGram_1x1 hGsym hResPos).andE₂
  have hV'Pos : Γ ⊢[PRAAx] positivePivots (metricGram G V' m (r + one)) (r + one) :=
    gram_appendCol_positivePivots G V w m r hGsym hGramPos hResPos
  have hV'NZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V' m (r + one)) (r + one)) :=
    symmetric_positive_nonzero (metricGram G V' m (r + one)) (r + one)
      (metricGram_symmetric G V' m (r + one) hGsym) hV'Pos
  have hPV : Γ ⊢[PRAAx] orthProjector G PV m := orthProjector_metricProjector G V m r hGsym hGramNZ
  have hPu : Γ ⊢[PRAAx] orthProjector G Pu m := orthProjector_metricProjector G u m one hGsym huNZ
  have hPV'sum : Γ ⊢[PRAAx] orthProjector G PV'sum m := orthProjector_metricProjector G V' m (r + one) hGsym hV'NZ
  -- Show `PV * Pu ≈ 0` using `PV * u = PV * Q * w = 0`:
  have hPVu0 : Γ ⊢[PRAAx] matEq (matMul PV u m m one) (zeroMat m one) m one := by
    have hPQ0 := (metricProjector_complement_zero G V m r hGramNZ).andE₁
    unfold u orthResidual
    exact matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) PV (metricComplementProjector G V m r) w m m m one))
      (matEq_trans (matMul_congr_left w m m one hPQ0) (matMul_zero_left m m one w))
  have hPVPu0 : Γ ⊢[PRAAx] matEq (matMul PV Pu m m m) (zeroMat m m) m m := by
    let Tu := matMul (ratInv (metricGram G u m one) one) (matMul (transpose u m one) G one m m) one one m
    have h1 := matMul_congr_right PV m m m (metricProjector_eq_explicit (Γ := Γ) G u m one)
    have h2 := matEq_symm (matMul_assoc (Γ := Γ) PV u Tu m m one m)
    have h3 := matMul_congr_left Tu m one m hPVu0
    exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matMul_zero_left m one m Tu)))
  have hPuPV0 : Γ ⊢[PRAAx] matEq (matMul Pu PV m m m) (zeroMat m m) m m :=
    orthProjector_zero_comm G PV Pu m hGsym hGpos hPV hPu hPVPu0
  have hSumProj : Γ ⊢[PRAAx] orthProjector G (matAdd PV Pu m m) m :=
    orthProjector_sum_orthogonal G PV Pu m hGsym hGpos hPV hPu hPVPu0
  -- Direction 1: `(PV + Pu) * PV'sum ≈ PV'sum`:
  have hPuV0 : Γ ⊢[PRAAx] matEq (matMul Pu V m m r) (zeroMat m r) m r := by
    have s1 := matMul_congr_right Pu m m r (matEq_symm (metricProjector_mul_V G V m r hGramNZ))
    have s2 := matEq_symm (matMul_assoc (Γ := Γ) Pu PV V m m m r)
    have s3 := matMul_congr_left V m m r hPuPV0
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matMul_zero_left m m r V)))
  have hSumV : Γ ⊢[PRAAx] matEq (matMul (matAdd PV Pu m m) V m m r) V m r :=
    matEq_trans (matMul_add_left (Γ := Γ) PV Pu V m m r)
      (matEq_trans (matAdd_congr_matEq (metricProjector_mul_V G V m r hGramNZ) hPuV0)
        (matAdd_zero_right V m r))
  have hwDecomp : Γ ⊢[PRAAx] matEq (matAdd (matMul PV w m m one) u m one) w m one := by
    have huSub : Γ ⊢[PRAAx] matEq u (matSub w (matMul PV w m m one) m one) m one := by
      unfold u orthResidual metricComplementProjector PV
      exact matEq_trans (matMul_sub_left (Γ := Γ) (identityMat m) (metricProjector G V m r) w m m one)
        (matSub_congr_matEq (matMul_id_left w m one) (matEq_refl (matMul (metricProjector G V m r) w m m one) m one))
    have h1 := matAdd_congr_matEq (matEq_refl (matMul PV w m m one) m one) huSub
    exact matEq_trans h1 (matEq_trans (matAdd_comm _ _ m one) (matAdd_sub_cancel w (matMul PV w m m one) m one))
  have hPuw : Γ ⊢[PRAAx] matEq (matMul Pu w m m one) u m one := by
    have s1 := matMul_congr_right Pu m m one (matEq_symm hwDecomp)
    have s2 := matMul_add_right (Γ := Γ) Pu (matMul PV w m m one) u m m one
    have s3 := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) Pu PV w m m m one))
      (matEq_trans (matMul_congr_left w m m one hPuPV0) (matMul_zero_left m m one w))
    have s4 := metricProjector_mul_V G u m one huNZ
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans (matAdd_congr_matEq s3 s4) (matAdd_zero_left u m one)))
  have hSumw : Γ ⊢[PRAAx] matEq (matMul (matAdd PV Pu m m) w m m one) w m one :=
    matEq_trans (matMul_add_left (Γ := Γ) PV Pu w m m one)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ m one) hPuw) hwDecomp)
  have hSumV' : Γ ⊢[PRAAx] matEq (matMul (matAdd PV Pu m m) V' m m (r + one)) V' m (r + one) :=
    matEq_trans (matMul_hcat_right (matAdd PV Pu m m) V w m m r one)
      (matEq_hcatMat hSumV hSumw)
  have hLeftAbsorb : Γ ⊢[PRAAx] matEq (matMul (matAdd PV Pu m m) PV'sum m m m) PV'sum m m := by
    let TV' := matMul (ratInv (metricGram G V' m (r + one)) (r + one))
      (matMul (transpose V' m (r + one)) G (r + one) m m) (r + one) (r + one) m
    have e1 := matMul_congr_right (matAdd PV Pu m m) m m m (metricProjector_eq_explicit (Γ := Γ) G V' m (r + one))
    have e2 := matEq_symm (matMul_assoc (Γ := Γ) (matAdd PV Pu m m) V' TV' m m (r + one) m)
    have e3 := matMul_congr_left TV' m (r + one) m hSumV'
    exact matEq_trans e1 (matEq_trans e2 (matEq_trans e3 (matEq_symm (metricProjector_eq_explicit (Γ := Γ) G V' m (r + one)))))
  -- Direction 2: `PV'sum * (PV + Pu) ≈ PV + Pu`:
  have hPV'PV : Γ ⊢[PRAAx] matEq (matMul PV'sum PV m m m) PV m m :=
    metricProjector_prefix_absorb G V w m r one hV'NZ
  have hPV'w : Γ ⊢[PRAAx] matEq (matMul PV'sum w m m one) w m one := by
    have hV'mul := metricProjector_mul_V G V' m (r + one) hV'NZ
    have hzm : Γ ⊢[PRAAx] le (zero + m) m := le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)
    have hr1 : Γ ⊢[PRAAx] le (r + one) (r + one) := le_refl (r + one)
    have hSubW : Γ ⊢[PRAAx] matEq (subMat V' zero r m one) w m one := subMat_hcat_right V w m r one
    have s1 := matMul_congr_right PV'sum m m one (matEq_symm hSubW)
    have s2 := matMul_subMat_cols PV'sum V' m m r one (r + one) hr1
    have s3 := matEq_subMat hzm hr1 hV'mul
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 hSubW))
  have hPV'u : Γ ⊢[PRAAx] matEq (matMul PV'sum u m m one) u m one := by
    have huSub : Γ ⊢[PRAAx] matEq u (matSub w (matMul PV w m m one) m one) m one := by
      unfold u orthResidual metricComplementProjector PV
      exact matEq_trans (matMul_sub_left (Γ := Γ) (identityMat m) (metricProjector G V m r) w m m one)
        (matSub_congr_matEq (matMul_id_left w m one) (matEq_refl (matMul (metricProjector G V m r) w m m one) m one))
    have s1 := matMul_congr_right PV'sum m m one huSub
    have s2 := matMul_sub_right (Γ := Γ) PV'sum w (matMul PV w m m one) m m one
    have s3 := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) PV'sum PV w m m m one))
      (matMul_congr_left w m m one hPV'PV)
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans (matSub_congr_matEq hPV'w s3) (matEq_symm huSub)))
  have hPV'Pu : Γ ⊢[PRAAx] matEq (matMul PV'sum Pu m m m) Pu m m := by
    let Tu := matMul (ratInv (metricGram G u m one) one) (matMul (transpose u m one) G one m m) one one m
    have e1 := matMul_congr_right PV'sum m m m (metricProjector_eq_explicit (Γ := Γ) G u m one)
    have e2 := matEq_symm (matMul_assoc (Γ := Γ) PV'sum u Tu m m one m)
    have e3 := matMul_congr_left Tu m one m hPV'u
    exact matEq_trans e1 (matEq_trans e2 (matEq_trans e3 (matEq_symm (metricProjector_eq_explicit (Γ := Γ) G u m one))))
  have hRightAbsorb : Γ ⊢[PRAAx] matEq (matMul PV'sum (matAdd PV Pu m m) m m m) (matAdd PV Pu m m) m m :=
    matEq_trans (matMul_add_right (Γ := Γ) PV'sum PV Pu m m m) (matAdd_congr_matEq hPV'PV hPV'Pu)
  have hEqSum := orthProjector_eq_of_mutual_absorb G (matAdd PV Pu m m) PV'sum m
    hGsym hGpos hSumProj hPV'sum hLeftAbsorb hRightAbsorb
  exact matEq_congr (metricProjector_congr_cols (add_one_eq_succ r)) (.eqRefl _) (.eqRefl m) (.eqRefl m)
    (matEq_symm hEqSum)

theorem metricProjector_appendCol_orth_eq_add (G K u m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G K m r) r)
    (huPos : Γ ⊢[PRAAx] positive (quadForm G u m))
    (hOrth : Γ ⊢[PRAAx] matEq (matMul (metricProjector G K m r) u m m one) (zeroMat m one) m one) :
    Γ ⊢[PRAAx] matEq (metricProjector G (appendCol K u m r) m (succ r))
      (matAdd (metricProjector G K m r) (metricProjector G u m one) m m) m m := by
  let res := orthResidual G K u m r
  have hResEq : Γ ⊢[PRAAx] matEq res u m one := by
    unfold res orthResidual metricComplementProjector
    exact matEq_trans (matMul_sub_left (Γ := Γ) (identityMat m) (metricProjector G K m r) u m m one)
      (matEq_trans (matSub_congr_matEq (matMul_id_left u m one) hOrth) (matSub_zero_right u m one))
  have hNormEq : Γ ⊢[PRAAx] rationalEq (orthResidualNormSq G K u m r) (quadForm G u m) := by
    unfold orthResidualNormSq
    exact quadForm_congr_vec hResEq
  have hResPos : Γ ⊢[PRAAx] positive (orthResidualNormSq G K u m r) :=
    positive_of_rationalEq huPos (rationalEq_symm hNormEq)
  have hMain := metricProjector_appendCol_eq_add G K u m r hGsym hGpos hGramPos hResPos
  have huNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G res m one) one) :=
    (positive_metricGram_1x1 hGsym hResPos).andE₂
  have hGres : Γ ⊢[PRAAx] matEq (metricGram G res m one) (metricGram G u m one) one one :=
    metricGram_congr_matEq (matEq_refl G m m) hResEq
  have hInvEq : Γ ⊢[PRAAx] matEq (ratInv (metricGram G res m one) one)
      (ratInv (metricGram G u m one) one) one one :=
    ratInv_congr_matEq hGres huNZ
  have hPResEq : Γ ⊢[PRAAx] matEq (metricProjector G res m one) (metricProjector G u m one) m m := by
    have e1 := metricProjector_eq_explicit (Γ := Γ) G res m one
    have e2 := metricProjector_eq_explicit (Γ := Γ) G u m one
    have eMid := matMul_congr_matEq hResEq
      (matMul_congr_matEq hInvEq (matMul_congr_left G one m m (transpose_congr_matEq hResEq)))
    exact matEq_trans e1 (matEq_trans eMid (matEq_symm e2))
  exact matEq_trans hMain (matAdd_congr_matEq (matEq_refl _ m m) hPResEq)

/-! ### Primitive-recursive column-block absorption (`absorbCols`) -/

private def absorbBase : PTm 1 :=
  pairT (pairT (fstT (fstT (sndT (var 0)))) (sndT (fstT (sndT (var 0)))))
    (pairT (pairT (zeroMat (sndT (fstT (var 0))) zero) zero) (zeroMat one zero))

private def absorbStep : PTm 3 :=
  let t := var 0
  let st := var 1
  let param := var 2
  let G := fstT (fstT param)
  let m := sndT (fstT param)
  let W := sndT (sndT param)
  let V := fstT (fstT st)
  let r := sndT (fstT st)
  let K := fstT (fstT (sndT st))
  let gain := sndT (fstT (sndT st))
  let idx := sndT (sndT st)
  let w := colVec W m t
  let u := orthResidual G V w m r
  let flag := isPos (quadForm G u m)
  pairT
    (pairT (condVal flag (appendCol V w m r) V) (condVal flag (succ r) r))
    (pairT
      (pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain))
      (condVal flag (hcatMat idx (const1x1 t) one gain one) idx))

private def absorbF : PR 2 := rec2 absorbBase absorbStep

/-- Primitive-recursive column-block absorption state `( (V, r), ( (K, gain), idx ) )` after `t` steps. -/
def absorbCols (G V₀ W m r₀ t : PTm n) : PTm n :=
  ap2 absorbF t (pairT (pairT G m) (pairT (pairT V₀ r₀) W))

ipra_subst absorbCols [subst_ap2, subst_pairT]

/-- Basis `V_t` (`m × r_t`) produced after scanning `t` columns of `W`. -/
def absorbBasis (G V₀ W m r₀ t : PTm n) : PTm n :=
  fstT (fstT (absorbCols G V₀ W m r₀ t))

ipra_subst absorbBasis [subst_absorbCols, subst_fstT]

/-- Basis rank `r_t = r₀ + gain_t` after scanning `t` columns of `W`. -/
def absorbRank (G V₀ W m r₀ t : PTm n) : PTm n :=
  sndT (fstT (absorbCols G V₀ W m r₀ t))

ipra_subst absorbRank [subst_absorbCols, subst_sndT, subst_fstT]

/-- Orthogonal complement basis `K_t` (`m × gain_t`) relative to `V₀`. -/
def kernelCompBasis (G V₀ W m r₀ t : PTm n) : PTm n :=
  fstT (fstT (sndT (absorbCols G V₀ W m r₀ t)))

ipra_subst kernelCompBasis [subst_absorbCols, subst_fstT, subst_sndT]

/-- Number `gain_t` of newly absorbed independent columns after scanning `t` columns of `W`. -/
def absorbGain (G V₀ W m r₀ t : PTm n) : PTm n :=
  sndT (fstT (sndT (absorbCols G V₀ W m r₀ t)))

ipra_subst absorbGain [subst_absorbCols, subst_sndT, subst_fstT]

/-- Selected source column index row vector `1 × gain_t` after `t` steps. -/
def absorbIdx (G V₀ W m r₀ t : PTm n) : PTm n :=
  sndT (sndT (absorbCols G V₀ W m r₀ t))

ipra_subst absorbIdx [subst_absorbCols, subst_sndT]

/-- Exact `G`-orthogonal kernel-complement projector `P_{K_t, G}`. -/
def kernelCompProj (G V₀ W m r₀ t : PTm n) : PTm n :=
  metricProjector G (kernelCompBasis G V₀ W m r₀ t) m (absorbGain G V₀ W m r₀ t)

ipra_subst kernelCompProj [subst_metricProjector, subst_kernelCompBasis, subst_absorbGain]

private theorem absorbCols_zero_pair (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbCols G V₀ W m r₀ zero ≐
      pairT (pairT V₀ r₀) (pairT (pairT (zeroMat m zero) zero) (zeroMat one zero)) := by
  let param := pairT (pairT G m) (pairT (pairT V₀ r₀) W)
  have hRec := rec2_zero (Γ := Γ) absorbBase absorbStep param
  simp only [absorbBase, subst_pairT, subst_fstT, subst_sndT, subst_zeroMat, PTm.subst_zero,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero] at hRec
  have hG : Γ ⊢[PRAAx] fstT (fstT param) ≐ G := (congrFst (fst_pair _ _)).eqTrans (fst_pair G m)
  have hm : Γ ⊢[PRAAx] sndT (fstT param) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair G m)
  have hV₀ : Γ ⊢[PRAAx] fstT (fstT (sndT param)) ≐ V₀ :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ W)).eqTrans (fst_pair V₀ r₀))
  have hr₀ : Γ ⊢[PRAAx] sndT (fstT (sndT param)) ≐ r₀ :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ W)).eqTrans (snd_pair V₀ r₀))
  have hC := by
    ipra_congr (pairT (pairT (var 0) (var 1)) (pairT (pairT (zeroMat (var 2) zero) zero) (zeroMat one zero)) : PTm 3)
      with [hV₀, hr₀, hm] using [subst_pairT, subst_zeroMat, PTm.subst_zero, PTm.subst_succ]
  exact hRec.eqTrans hC

private theorem absorbBasis_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbBasis G V₀ W m r₀ zero ≐ V₀ := by
  unfold absorbBasis
  exact (congrFst (congrFst (absorbCols_zero_pair G V₀ W m r₀))).eqTrans
    ((congrFst (fst_pair (pairT V₀ r₀) _)).eqTrans (fst_pair V₀ r₀))

private theorem absorbRank_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbRank G V₀ W m r₀ zero ≐ r₀ := by
  unfold absorbRank
  exact (congrSnd (congrFst (absorbCols_zero_pair G V₀ W m r₀))).eqTrans
    ((congrSnd (fst_pair (pairT V₀ r₀) _)).eqTrans (snd_pair V₀ r₀))

private theorem kernelCompBasis_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] kernelCompBasis G V₀ W m r₀ zero ≐ zeroMat m zero := by
  unfold kernelCompBasis
  exact (congrFst (congrFst (congrSnd (absorbCols_zero_pair G V₀ W m r₀)))).eqTrans
    ((congrFst (congrFst (snd_pair (pairT V₀ r₀) _))).eqTrans
      ((congrFst (fst_pair (pairT (zeroMat m zero) zero) _)).eqTrans (fst_pair (zeroMat m zero) zero)))

private theorem absorbGain_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbGain G V₀ W m r₀ zero ≐ zero := by
  unfold absorbGain
  exact (congrSnd (congrFst (congrSnd (absorbCols_zero_pair G V₀ W m r₀)))).eqTrans
    ((congrSnd (congrFst (snd_pair (pairT V₀ r₀) _))).eqTrans
      ((congrSnd (fst_pair (pairT (zeroMat m zero) zero) _)).eqTrans (snd_pair (zeroMat m zero) zero)))

private theorem absorbIdx_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbIdx G V₀ W m r₀ zero ≐ zeroMat one zero := by
  unfold absorbIdx
  exact (congrSnd (congrSnd (absorbCols_zero_pair G V₀ W m r₀))).eqTrans
    ((congrSnd (snd_pair (pairT V₀ r₀) _)).eqTrans (snd_pair (pairT (zeroMat m zero) zero) (zeroMat one zero)))

private theorem absorbCols_succ_pair (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let K := kernelCompBasis G V₀ W m r₀ t
    let gain := absorbGain G V₀ W m r₀ t
    let idx := absorbIdx G V₀ W m r₀ t
    let w := colVec W m t
    let u := orthResidual G V w m r
    let flag := isPos (quadForm G u m)
    Γ ⊢[PRAAx] absorbCols G V₀ W m r₀ (succ t) ≐
      pairT
        (pairT (condVal flag (appendCol V w m r) V) (condVal flag (succ r) r))
        (pairT
          (pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain))
          (condVal flag (hcatMat idx (const1x1 t) one gain one) idx)) := by
  let param := pairT (pairT G m) (pairT (pairT V₀ r₀) W)
  have hRec := rec2_succ (Γ := Γ) absorbBase absorbStep t param
  simp only [absorbStep, subst_pairT, subst_condVal, subst_isPos, subst_quadForm,
    subst_orthResidual, subst_appendCol, subst_colVec, subst_hcatMat, subst_const1x1,
    subst_fstT, subst_sndT, PTm.subst_succ, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hRec
  have hG : Γ ⊢[PRAAx] fstT (fstT param) ≐ G := (congrFst (fst_pair _ _)).eqTrans (fst_pair G m)
  have hm : Γ ⊢[PRAAx] sndT (fstT param) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair G m)
  have hW : Γ ⊢[PRAAx] sndT (sndT param) ≐ W := (congrSnd (snd_pair _ _)).eqTrans (snd_pair (pairT V₀ r₀) W)
  let V := absorbBasis G V₀ W m r₀ t
  let r := absorbRank G V₀ W m r₀ t
  let K := kernelCompBasis G V₀ W m r₀ t
  let gain := absorbGain G V₀ W m r₀ t
  let idx := absorbIdx G V₀ W m r₀ t
  let G0 := fstT (fstT param)
  let m0 := sndT (fstT param)
  let W0 := sndT (sndT param)
  let w0 := colVec W0 m0 t
  let w := colVec W m t
  let u0 := orthResidual G0 V w0 m0 r
  let u := orthResidual G V w m r
  let flag0 := isPos (quadForm G0 u0 m0)
  let flag := isPos (quadForm G u m)
  have hw0 : Γ ⊢[PRAAx] w0 ≐ w := by
    ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3) with [hW, hm, .eqRefl t] using [subst_colVec]
  have hu0 : Γ ⊢[PRAAx] u0 ≐ u := by
    ipra_congr (orthResidual (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [hG, .eqRefl V, hw0, hm, .eqRefl r] using [subst_orthResidual]
  have hflag0 : Γ ⊢[PRAAx] flag0 ≐ flag := by
    ipra_congr (isPos (quadForm (var 0) (var 1) (var 2)) : PTm 3)
      with [hG, hu0, hm] using [subst_isPos, subst_quadForm]
  have hAppV : Γ ⊢[PRAAx] appendCol V w0 m0 r ≐ appendCol V w m r := by
    ipra_congr (appendCol (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl V, hw0, hm, .eqRefl r] using [subst_appendCol]
  have hAppK : Γ ⊢[PRAAx] appendCol K u0 m0 gain ≐ appendCol K u m gain := by
    ipra_congr (appendCol (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K, hu0, hm, .eqRefl gain] using [subst_appendCol]
  have hLeft : Γ ⊢[PRAAx]
      pairT (condVal flag0 (appendCol V w0 m0 r) V) (condVal flag0 (succ r) r) ≐
      pairT (condVal flag (appendCol V w m r) V) (condVal flag (succ r) r) := by
    have p1 := condVal_congr hflag0 hAppV (.eqRefl V)
    have p2 := condVal_congr hflag0 (.eqRefl (succ r)) (.eqRefl r)
    ipra_congr (pairT (var 0) (var 1) : PTm 2) with [p1, p2] using [subst_pairT]
  have hRight : Γ ⊢[PRAAx]
      pairT (pairT (condVal flag0 (appendCol K u0 m0 gain) K) (condVal flag0 (succ gain) gain))
        (condVal flag0 (hcatMat idx (const1x1 t) one gain one) idx) ≐
      pairT (pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain))
        (condVal flag (hcatMat idx (const1x1 t) one gain one) idx) := by
    have q1 := condVal_congr hflag0 hAppK (.eqRefl K)
    have q2 := condVal_congr hflag0 (.eqRefl (succ gain)) (.eqRefl gain)
    have q12 : Γ ⊢[PRAAx]
        pairT (condVal flag0 (appendCol K u0 m0 gain) K) (condVal flag0 (succ gain) gain) ≐
        pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain) := by
      ipra_congr (pairT (var 0) (var 1) : PTm 2) with [q1, q2] using [subst_pairT]
    have q3 := condVal_congr hflag0 (.eqRefl (hcatMat idx (const1x1 t) one gain one)) (.eqRefl idx)
    ipra_congr (pairT (var 0) (var 1) : PTm 2) with [q12, q3] using [subst_pairT]
  have hStep : Γ ⊢[PRAAx]
      pairT (pairT (condVal flag0 (appendCol V w0 m0 r) V) (condVal flag0 (succ r) r))
        (pairT (pairT (condVal flag0 (appendCol K u0 m0 gain) K) (condVal flag0 (succ gain) gain))
          (condVal flag0 (hcatMat idx (const1x1 t) one gain one) idx)) ≐
      pairT (pairT (condVal flag (appendCol V w m r) V) (condVal flag (succ r) r))
        (pairT (pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain))
          (condVal flag (hcatMat idx (const1x1 t) one gain one) idx)) := by
    ipra_congr (pairT (var 0) (var 1) : PTm 2) with [hLeft, hRight] using [subst_pairT]
  exact hRec.eqTrans hStep

private theorem absorbBasis_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let w := colVec W m t
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] absorbBasis G V₀ W m r₀ (succ t) ≐ condVal flag (appendCol V w m r) V := by
  unfold absorbBasis
  exact (congrFst (congrFst (absorbCols_succ_pair G V₀ W m r₀ t))).eqTrans
    ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))

private theorem absorbRank_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let w := colVec W m t
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] absorbRank G V₀ W m r₀ (succ t) ≐ condVal flag (succ r) r := by
  unfold absorbRank
  exact (congrSnd (congrFst (absorbCols_succ_pair G V₀ W m r₀ t))).eqTrans
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))

private theorem kernelCompBasis_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let K := kernelCompBasis G V₀ W m r₀ t
    let gain := absorbGain G V₀ W m r₀ t
    let w := colVec W m t
    let u := orthResidual G V w m r
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] kernelCompBasis G V₀ W m r₀ (succ t) ≐ condVal flag (appendCol K u m gain) K := by
  unfold kernelCompBasis
  exact (congrFst (congrFst (congrSnd (absorbCols_succ_pair G V₀ W m r₀ t)))).eqTrans
    ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))

private theorem absorbGain_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let gain := absorbGain G V₀ W m r₀ t
    let w := colVec W m t
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] absorbGain G V₀ W m r₀ (succ t) ≐ condVal flag (succ gain) gain := by
  unfold absorbGain
  exact (congrSnd (congrFst (congrSnd (absorbCols_succ_pair G V₀ W m r₀ t)))).eqTrans
    ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))

/-- Primitive-recursive column absorption adds at most `k` columns when scanning `k` candidates. -/
theorem absorbGain_le_cols (G V₀ W m r₀ k : PTm n) :
    Γ ⊢[PRAAx] le (absorbGain G V₀ W m r₀ k) k := by
  let G₁ := Syn.shift G
  let V₀₁ := Syn.shift V₀
  let W₁ := Syn.shift W
  let m₁ := Syn.shift m
  let r₀₁ := Syn.shift r₀
  let P : Fm PTm (n + 1) := le (absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (var 0)
  have hMain : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    refine (PRA.qfInd P (le_QF _ _) ?_ ?_).allE k
    · simp only [P, G₁, V₀₁, W₁, m₁, r₀₁, subst_le, subst_absorbGain, Syn.subst_var,
        Syn.inst_zero, subst_inst_shift]
      exact le_congr (absorbGain_zero G V₀ W m r₀).eqSymm (.eqRefl zero) (le_refl zero)
    · simp only [P, G₁, V₀₁, W₁, m₁, r₀₁, subst_le, subst_absorbGain, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      let t : PTm (n + 1) := var 0
      let Δ := P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] le (absorbGain G₁ V₀₁ W₁ m₁ r₀₁ t) t := Prf.hyp0
      let V := absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ t
      let r := absorbRank G₁ V₀₁ W₁ m₁ r₀₁ t
      let gain := absorbGain G₁ V₀₁ W₁ m₁ r₀₁ t
      let x := orthResidualNormSq G₁ V (colVec W₁ m₁ t) m₁ r
      have hSucc := absorbGain_succ (Γ := Δ) G₁ V₀₁ W₁ m₁ r₀₁ t
      change Δ ⊢[PRAAx] absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐
          condVal (isPos x) (succ gain) gain at hSucc
      refine .orE (lt_or_le (numeratorOf x).neg (numeratorOf x).pos) ?_ ?_
      · have hFlag : (lt (numeratorOf x).neg (numeratorOf x).pos :: Δ) ⊢[PRAAx] isPos x ≐ one :=
          isPos_of_positive Prf.hyp0
        have hEq := hSucc.wk.eqTrans ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans
          (condVal_one (.eqRefl one)))
        exact le_congr hEq.eqSymm (.eqRefl (succ t)) (Order.succ_le_succ ih.wk)
      · have hFlag : (le (numeratorOf x).pos (numeratorOf x).neg :: Δ) ⊢[PRAAx] isPos x ≐ zero :=
          isPos_of_nonpos Prf.hyp0
        have hEq := hSucc.wk.eqTrans ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans
          (condVal_zero (.eqRefl zero)))
        exact le_congr hEq.eqSymm (.eqRefl (succ t)) (le_trans ih.wk (le_of_lt (le_refl (succ t))))
  simpa only [P, G₁, V₀₁, W₁, m₁, r₀₁, subst_le, subst_absorbGain, Syn.subst_var,
    Syn.inst_zero, subst_inst_shift] using hMain

private theorem absorbIdx_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let gain := absorbGain G V₀ W m r₀ t
    let idx := absorbIdx G V₀ W m r₀ t
    let w := colVec W m t
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] absorbIdx G V₀ W m r₀ (succ t) ≐
      condVal flag (hcatMat idx (const1x1 t) one gain one) idx := by
  unfold absorbIdx
  exact (congrSnd (congrSnd (absorbCols_succ_pair G V₀ W m r₀ t))).eqTrans
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

/-- Column-index correspondence: for every newly added slot `s < gain`,
`idx[0, s] < t` and column `r₀ + s` of `V` agrees with column `idx[0, s]` of `W`. -/
def absorbIdxMatch (V W m r₀ idx gain t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift gain) ⟶
    lt (cell (Syn.shift idx) zero (var 0)) (Syn.shift t) ⋏
    matEq (colVec (Syn.shift V) (Syn.shift m) (Syn.shift r₀ + var 0))
      (colVec (Syn.shift W) (Syn.shift m) (cell (Syn.shift idx) zero (var 0)))
      (Syn.shift m) one)

ipra_subst absorbIdxMatch [subst_cell, subst_matEq, subst_colVec, PTm.subst_zero, PTm.subst_add,
  PTm.subst_succ, Syn.subst_shift, Syn.shift_subst]

private def absorbIdxMatchB {k : ℕ} (V W m r₀ idx gain t : PTm k) : BFm k :=
  .all gain (.and (.lt (cell (Syn.shift idx) zero (var 0)) (Syn.shift t))
    (matEqB (colVec (Syn.shift V) (Syn.shift m) (Syn.shift r₀ + var 0))
      (colVec (Syn.shift W) (Syn.shift m) (cell (Syn.shift idx) zero (var 0)))
      (Syn.shift m) one))

private theorem formula_absorbIdxMatchB {k : ℕ} (V W m r₀ idx gain t : PTm k) :
    formula (absorbIdxMatchB V W m r₀ idx gain t) = absorbIdxMatch V W m r₀ idx gain t := rfl

private theorem absorbIdxMatch_congr {V V' W m r₀ idx idx' gain gain' t t' : PTm n}
    (hV : Γ ⊢[PRAAx] V ≐ V') (hidx : Γ ⊢[PRAAx] idx ≐ idx')
    (hgain : Γ ⊢[PRAAx] gain ≐ gain') (ht : Γ ⊢[PRAAx] t ≐ t')
    (h : Γ ⊢[PRAAx] absorbIdxMatch V W m r₀ idx gain t) :
    Γ ⊢[PRAAx] absorbIdxMatch V' W m r₀ idx' gain' t' := by
  unfold absorbIdxMatch
  refine .allI (.impI ?_)
  let s : PTm (n + 1) := var 0
  let Δ := lt s (Syn.shift gain') :: Γ.map Fm.shift
  have hlt : Δ ⊢[PRAAx] lt s (Syn.shift gain) :=
    lt_congr (.eqRefl s) (Order.shift_eq hgain).eqSymm.wk Prf.hyp0
  have hAt : Δ ⊢[PRAAx] lt (cell (Syn.shift idx) zero s) (Syn.shift t) ⋏
      matEq (colVec (Syn.shift V) (Syn.shift m) (Syn.shift r₀ + s))
        (colVec (Syn.shift W) (Syn.shift m) (cell (Syn.shift idx) zero s))
        (Syn.shift m) one := by
    exact (h.allOpen.wk (ψ := lt s (Syn.shift gain'))).impE hlt
  have hc : Δ ⊢[PRAAx] cell (Syn.shift idx) zero s ≐ cell (Syn.shift idx') zero s :=
    cell_congr (Order.shift_eq hidx).wk (.eqRefl zero) (.eqRefl s)
  have hLt' : Δ ⊢[PRAAx] lt (cell (Syn.shift idx') zero s) (Syn.shift t') :=
    lt_congr hc (Order.shift_eq ht).wk hAt.andE₁
  have hCol1 : Δ ⊢[PRAAx] colVec (Syn.shift V) (Syn.shift m) (Syn.shift r₀ + s) ≐
      colVec (Syn.shift V') (Syn.shift m) (Syn.shift r₀ + s) := by
    ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3)
      with [(Order.shift_eq hV).wk, .eqRefl _, .eqRefl _] using [subst_colVec]
  have hCol2 : Δ ⊢[PRAAx] colVec (Syn.shift W) (Syn.shift m) (cell (Syn.shift idx) zero s) ≐
      colVec (Syn.shift W) (Syn.shift m) (cell (Syn.shift idx') zero s) := by
    ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl _, .eqRefl _, hc] using [subst_colVec]
  exact .andI hLt' (matEq_congr hCol1 hCol2 (.eqRefl _) (.eqRefl one) hAt.andE₂)

private def absorbInv (G V₀ W m r₀ V r K gain idx t : PTm n) : Fm PTm n :=
  positivePivots (metricGram G V m r) r ⋏
  positivePivots (metricGram G K m gain) gain ⋏
  (r ≐ r₀ + gain) ⋏
  matEq (subMat V zero zero m r₀) V₀ m r₀ ⋏
  matEq (matMul (metricProjector G V m r) (subMat W zero zero m t) m m t)
    (subMat W zero zero m t) m t ⋏
  matEq (metricProjector G V m r)
    (matAdd (metricProjector G V₀ m r₀) (metricProjector G K m gain) m m) m m ⋏
  matEq (matMul (metricProjector G V₀ m r₀) (metricProjector G K m gain) m m m) (zeroMat m m) m m ⋏
  absorbIdxMatch V W m r₀ idx gain t

ipra_subst absorbInv [subst_positivePivots, subst_metricGram, subst_subMat, subst_matEq,
  subst_matMul, subst_metricProjector, subst_matAdd, subst_zeroMat, subst_absorbIdxMatch,
  PTm.subst_zero, PTm.subst_add]

private def absorbInvB {k : ℕ} (G V₀ W m r₀ V r K gain idx t : PTm k) : BFm k :=
  .and (positivePivotsB (metricGram G V m r) r)
    (.and (positivePivotsB (metricGram G K m gain) gain)
      (.and (.eq r (r₀ + gain))
        (.and (matEqB (subMat V zero zero m r₀) V₀ m r₀)
          (.and (matEqB (matMul (metricProjector G V m r) (subMat W zero zero m t) m m t)
              (subMat W zero zero m t) m t)
            (.and (matEqB (metricProjector G V m r)
                (matAdd (metricProjector G V₀ m r₀) (metricProjector G K m gain) m m) m m)
              (.and (matEqB (matMul (metricProjector G V₀ m r₀) (metricProjector G K m gain) m m m)
                  (zeroMat m m) m m)
                (absorbIdxMatchB V W m r₀ idx gain t)))))))

private theorem formula_absorbInvB {k : ℕ} (G V₀ W m r₀ V r K gain idx t : PTm k) :
    formula (absorbInvB G V₀ W m r₀ V r K gain idx t) = absorbInv G V₀ W m r₀ V r K gain idx t := rfl

private theorem absorbInv_congr_state {G V₀ W m r₀ V V' r r' K K' gain gain' idx idx' t : PTm n}
    (hV : Γ ⊢[PRAAx] V ≐ V') (hr : Γ ⊢[PRAAx] r ≐ r')
    (hK : Γ ⊢[PRAAx] K ≐ K') (hgain : Γ ⊢[PRAAx] gain ≐ gain')
    (hidx : Γ ⊢[PRAAx] idx ≐ idx')
    (h : Γ ⊢[PRAAx] absorbInv G V₀ W m r₀ V r K gain idx t) :
    Γ ⊢[PRAAx] absorbInv G V₀ W m r₀ V' r' K' gain' idx' t := by
  have hMGV : Γ ⊢[PRAAx] metricGram G V m r ≐ metricGram G V' m r' := by
    ipra_congr (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl G, hV, .eqRefl m, hr] using [subst_metricGram]
  have hMGK : Γ ⊢[PRAAx] metricGram G K m gain ≐ metricGram G K' m gain' := by
    ipra_congr (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl G, hK, .eqRefl m, hgain] using [subst_metricGram]
  have hSubV : Γ ⊢[PRAAx] subMat V zero zero m r₀ ≐ subMat V' zero zero m r₀ :=
    congrSubMat hV
  have hPV : Γ ⊢[PRAAx] metricProjector G V m r ≐ metricProjector G V' m r' := by
    ipra_congr (metricProjector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl G, hV, .eqRefl m, hr] using [subst_metricProjector]
  have hPK : Γ ⊢[PRAAx] metricProjector G K m gain ≐ metricProjector G K' m gain' := by
    ipra_congr (metricProjector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl G, hK, .eqRefl m, hgain] using [subst_metricProjector]
  have c1 := positivePivots_congr hMGV hr h.andE₁
  have hRest1 := h.andE₂
  have c2 := positivePivots_congr hMGK hgain hRest1.andE₁
  have hRest2 := hRest1.andE₂
  have c3 : Γ ⊢[PRAAx] r' ≐ r₀ + gain' :=
    hr.eqSymm.eqTrans (hRest2.andE₁.eqTrans (congrAdd (.eqRefl r₀) hgain))
  have hRest3 := hRest2.andE₂
  have c4 := matEq_congr hSubV (.eqRefl V₀) (.eqRefl m) (.eqRefl r₀) hRest3.andE₁
  have hRest4 := hRest3.andE₂
  have hMulW : Γ ⊢[PRAAx] matMul (metricProjector G V m r) (subMat W zero zero m t) m m t ≐
      matMul (metricProjector G V' m r') (subMat W zero zero m t) m m t := by
    ipra_congr (matMul (var 0) (subMat (var 1) zero zero (var 2) (var 3)) (var 2) (var 2) (var 3) : PTm 4)
      with [hPV, .eqRefl W, .eqRefl m, .eqRefl t] using [subst_matMul, subst_subMat, PTm.subst_zero]
  have c5 := matEq_congr hMulW (.eqRefl _) (.eqRefl m) (.eqRefl t) hRest4.andE₁
  have hRest5 := hRest4.andE₂
  have hAddP : Γ ⊢[PRAAx] matAdd (metricProjector G V₀ m r₀) (metricProjector G K m gain) m m ≐
      matAdd (metricProjector G V₀ m r₀) (metricProjector G K' m gain') m m := by
    ipra_congr (matAdd (var 0) (var 1) (var 2) (var 2) : PTm 3)
      with [.eqRefl _, hPK, .eqRefl m] using [subst_matAdd]
  have c6 := matEq_congr hPV hAddP (.eqRefl m) (.eqRefl m) hRest5.andE₁
  have hRest6 := hRest5.andE₂
  have hMulP : Γ ⊢[PRAAx] matMul (metricProjector G V₀ m r₀) (metricProjector G K m gain) m m m ≐
      matMul (metricProjector G V₀ m r₀) (metricProjector G K' m gain') m m m := by
    ipra_congr (matMul (var 0) (var 1) (var 2) (var 2) (var 2) : PTm 3)
      with [.eqRefl _, hPK, .eqRefl m] using [subst_matMul]
  have c7 := matEq_congr hMulP (.eqRefl _) (.eqRefl m) (.eqRefl m) hRest6.andE₁
  have c8 := absorbIdxMatch_congr hV hidx hgain (.eqRefl t) hRest6.andE₂
  exact .andI c1 (.andI c2 (.andI c3 (.andI c4 (.andI c5 (.andI c6 (.andI c7 c8))))))

private theorem absorbCols_invariant (G V₀ W m r₀ k : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    Γ ⊢[PRAAx] absorbInv G V₀ W m r₀
      (absorbBasis G V₀ W m r₀ k) (absorbRank G V₀ W m r₀ k)
      (kernelCompBasis G V₀ W m r₀ k) (absorbGain G V₀ W m r₀ k)
      (absorbIdx G V₀ W m r₀ k) k := by
  let G₁ := Syn.shift G
  let V₀₁ := Syn.shift V₀
  let W₁ := Syn.shift W
  let m₁ := Syn.shift m
  let r₀₁ := Syn.shift r₀
  let k₁ := Syn.shift k
  let invB : BFm (n + 1) :=
    .imp (.le (var 0) k₁)
      (absorbInvB G₁ V₀₁ W₁ m₁ r₀₁
        (absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (absorbRank G₁ V₀₁ W₁ m₁ r₀₁ (var 0))
        (kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (var 0))
        (absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (var 0))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) k₁ ⟶
      absorbInv G₁ V₀₁ W₁ m₁ r₀₁
        (absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (absorbRank G₁ V₀₁ W₁ m₁ r₀₁ (var 0))
        (kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (var 0))
        (absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (var 0)
  have hform : formula invB = invFm := rfl
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hform ?_ ?_
    · dsimp only [invFm, G₁, V₀₁, W₁, m₁, r₀₁, k₁]
      ipra_ind_simp [subst_le, subst_absorbInv, subst_absorbBasis, subst_absorbRank,
        subst_kernelCompBasis, subst_absorbGain, subst_absorbIdx, subst_inst_shift]
      refine .impI ?_
      let Δ0 := le zero k :: Γ
      have c1 : Δ0 ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀ := hPos0.wk
      have c2 : Δ0 ⊢[PRAAx] positivePivots (metricGram G (zeroMat m zero) m zero) zero :=
        positivePivots_zero _
      have c3 : Δ0 ⊢[PRAAx] r₀ ≐ r₀ + zero := (add_zero r₀).eqSymm
      have c4 : Δ0 ⊢[PRAAx] matEq (subMat V₀ zero zero m r₀) V₀ m r₀ := subMat_full V₀ m r₀
      have c5 : Δ0 ⊢[PRAAx] matEq (matMul (metricProjector G V₀ m r₀) (subMat W zero zero m zero) m m zero)
          (subMat W zero zero m zero) m zero := matEq_zero_cols _ _ m
      have c6 : Δ0 ⊢[PRAAx] matEq (metricProjector G V₀ m r₀)
          (matAdd (metricProjector G V₀ m r₀) (metricProjector G (zeroMat m zero) m zero) m m) m m :=
        matEq_symm (matEq_trans (matAdd_congr_matEq (matEq_refl (Γ := Δ0) (metricProjector G V₀ m r₀) m m)
          (metricProjector_zero_cols G (zeroMat m zero) m)) (matAdd_zero_right _ m m))
      have c7 : Δ0 ⊢[PRAAx] matEq (matMul (metricProjector G V₀ m r₀)
          (metricProjector G (zeroMat m zero) m zero) m m m) (zeroMat m m) m m :=
        matEq_trans (matMul_congr_right (metricProjector G V₀ m r₀) m m m
          (metricProjector_zero_cols G (zeroMat m zero) m)) (matMul_zero_right m m m _)
      have c8 : Δ0 ⊢[PRAAx] absorbIdxMatch V₀ W m r₀ (zeroMat one zero) zero zero := by
        unfold absorbIdxMatch
        refine .allI (.impI ?_)
        have hzLt : (lt (var 0) (Syn.shift (zero : PTm n)) :: Δ0.map Fm.shift) ⊢[PRAAx]
            lt (var 0) zero := by
          simp only [Syn.shift, PTm.subst_zero]
          exact Prf.hyp0
        exact lt_zero_absurd hzLt
      have hBase : Δ0 ⊢[PRAAx] absorbInv G V₀ W m r₀ V₀ r₀ (zeroMat m zero) zero (zeroMat one zero) zero :=
        .andI c1 (.andI c2 (.andI c3 (.andI c4 (.andI c5 (.andI c6 (.andI c7 c8))))))
      exact absorbInv_congr_state
        (absorbBasis_zero G V₀ W m r₀).eqSymm (absorbRank_zero G V₀ W m r₀).eqSymm
        (kernelCompBasis_zero G V₀ W m r₀).eqSymm (absorbGain_zero G V₀ W m r₀).eqSymm
        (absorbIdx_zero G V₀ W m r₀).eqSymm hBase
    · dsimp only [invFm, G₁, V₀₁, W₁, m₁, r₀₁, k₁]
      ipra_ind_simp [subst_le, subst_absorbInv, subst_absorbBasis, subst_absorbRank,
        subst_kernelCompBasis, subst_absorbGain, subst_absorbIdx, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := lt t k₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t k₁ := Prf.hyp0
      let V := absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ t
      let r := absorbRank G₁ V₀₁ W₁ m₁ r₀₁ t
      let K := kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ t
      let gain := absorbGain G₁ V₀₁ W₁ m₁ r₀₁ t
      let idx := absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ t
      have ih : Δ ⊢[PRAAx] absorbInv G₁ V₀₁ W₁ m₁ r₀₁ V r K gain idx t :=
        Prf.hyp1.impE (le_of_lt ht)
      have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hGsym.shift.wk.wk
      have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hGpos.shift.wk.wk
      have hPos0₁ : Δ ⊢[PRAAx] positivePivots (metricGram G₁ V₀₁ m₁ r₀₁) r₀₁ := by
        simpa only [Δ, G₁, V₀₁, m₁, r₀₁, Fm.shift, Syn.shift, subst_positivePivots,
          subst_metricGram] using hPos0.shift.wk.wk
      let w := colVec W₁ m₁ t
      let u := orthResidual G₁ V w m₁ r
      let flag := isPos (quadForm G₁ u m₁)
      refine .orE (quadForm_pos_or_zero G₁ u m₁ hGsym₁ hGpos₁) ?_ ?_
      · let ΔP := positive (quadForm G₁ u m₁) :: Δ
        have hFlag : ΔP ⊢[PRAAx] flag ≐ one := isPos_of_positive Prf.hyp0
        have hV : ΔP ⊢[PRAAx] absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ appendCol V w m₁ r :=
          (absorbBasis_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_one (.eqRefl one)))
        have hr : ΔP ⊢[PRAAx] absorbRank G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ succ r :=
          (absorbRank_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_one (.eqRefl one)))
        have hK : ΔP ⊢[PRAAx] kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ appendCol K u m₁ gain :=
          (kernelCompBasis_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_one (.eqRefl one)))
        have hgain : ΔP ⊢[PRAAx] absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ succ gain :=
          (absorbGain_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_one (.eqRefl one)))
        have hidx : ΔP ⊢[PRAAx] absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐
            hcatMat idx (const1x1 t) one gain one :=
          (absorbIdx_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_one (.eqRefl one)))
        have ih1 := ih.wk (ψ := positive (quadForm G₁ u m₁))
        have ihVpos := ih1.andE₁
        have ihKpos := ih1.andE₂.andE₁
        have ihR := ih1.andE₂.andE₂.andE₁
        have ihSub := ih1.andE₂.andE₂.andE₂.andE₁
        have ihW := ih1.andE₂.andE₂.andE₂.andE₂.andE₁
        have ihAdd := ih1.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        have ihOrth := ih1.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        have ihIdx := ih1.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
        let V' := appendCol V w m₁ r
        let r' := succ r
        let K' := appendCol K u m₁ gain
        let gain' := succ gain
        let idx' := hcatMat idx (const1x1 t) one gain one
        have hVnz : ΔP ⊢[PRAAx] nonzero (determinant (metricGram G₁ V m₁ r) r) :=
          symmetric_positive_nonzero (metricGram G₁ V m₁ r) r
            (metricGram_symmetric G₁ V m₁ r hGsym₁.wk) ihVpos
        have hKnz : ΔP ⊢[PRAAx] nonzero (determinant (metricGram G₁ K m₁ gain) gain) :=
          symmetric_positive_nonzero (metricGram G₁ K m₁ gain) gain
            (metricGram_symmetric G₁ K m₁ gain hGsym₁.wk) ihKpos
        have hV0nz : ΔP ⊢[PRAAx] nonzero (determinant (metricGram G₁ V₀₁ m₁ r₀₁) r₀₁) :=
          symmetric_positive_nonzero (metricGram G₁ V₀₁ m₁ r₀₁) r₀₁
            (metricGram_symmetric G₁ V₀₁ m₁ r₀₁ hGsym₁.wk) (hPos0₁.wk)
        have hPVorth : ΔP ⊢[PRAAx] orthProjector G₁ (metricProjector G₁ V m₁ r) m₁ :=
          orthProjector_metricProjector G₁ V m₁ r hGsym₁.wk hVnz
        have hPKorth : ΔP ⊢[PRAAx] orthProjector G₁ (metricProjector G₁ K m₁ gain) m₁ :=
          orthProjector_metricProjector G₁ K m₁ gain hGsym₁.wk hKnz
        have hPV0orth : ΔP ⊢[PRAAx] orthProjector G₁ (metricProjector G₁ V₀₁ m₁ r₀₁) m₁ :=
          orthProjector_metricProjector G₁ V₀₁ m₁ r₀₁ hGsym₁.wk hV0nz
        have hPVu0 : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ V m₁ r) u m₁ m₁ one) (zeroMat m₁ one) m₁ one := by
          unfold u orthResidual
          exact matEq_trans
            (matEq_symm (matMul_assoc (Γ := ΔP) (metricProjector G₁ V m₁ r) (metricComplementProjector G₁ V m₁ r) w m₁ m₁ m₁ one))
            (matEq_trans (matMul_congr_left w m₁ m₁ one (metricProjector_complement_zero G₁ V m₁ r hVnz).andE₁)
              (matMul_zero_left m₁ m₁ one w))
        have hPKPV0 : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ K m₁ gain) (metricProjector G₁ V₀₁ m₁ r₀₁) m₁ m₁ m₁)
            (zeroMat m₁ m₁) m₁ m₁ :=
          orthProjector_zero_comm G₁ (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K m₁ gain) m₁
            hGsym₁.wk hGpos₁.wk hPV0orth hPKorth ihOrth
        have hPKPV : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ K m₁ gain) (metricProjector G₁ V m₁ r) m₁ m₁ m₁)
            (metricProjector G₁ K m₁ gain) m₁ m₁ :=
          matEq_trans (matMul_congr_right (metricProjector G₁ K m₁ gain) m₁ m₁ m₁ ihAdd)
            (matEq_trans (matMul_add_right (Γ := ΔP) (metricProjector G₁ K m₁ gain)
              (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K m₁ gain) m₁ m₁ m₁)
              (matEq_trans (matAdd_congr_matEq hPKPV0 hPKorth.andE₁) (matAdd_zero_left _ m₁ m₁)))
        have hPKu0 : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ K m₁ gain) u m₁ m₁ one) (zeroMat m₁ one) m₁ one :=
          matEq_trans (matMul_congr_left u m₁ m₁ one (matEq_symm hPKPV))
            (matEq_trans (matMul_assoc (Γ := ΔP) (metricProjector G₁ K m₁ gain) (metricProjector G₁ V m₁ r) u m₁ m₁ m₁ one)
              (matEq_trans (matMul_congr_right (metricProjector G₁ K m₁ gain) m₁ m₁ one hPVu0)
                (matMul_zero_right m₁ m₁ one _)))
        have hPV0PV : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ V m₁ r) m₁ m₁ m₁)
            (metricProjector G₁ V₀₁ m₁ r₀₁) m₁ m₁ :=
          matEq_trans (matMul_congr_right (metricProjector G₁ V₀₁ m₁ r₀₁) m₁ m₁ m₁ ihAdd)
            (matEq_trans (matMul_add_right (Γ := ΔP) (metricProjector G₁ V₀₁ m₁ r₀₁)
              (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K m₁ gain) m₁ m₁ m₁)
              (matEq_trans (matAdd_congr_matEq hPV0orth.andE₁ ihOrth) (matAdd_zero_right _ m₁ m₁)))
        have hPV0u0 : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ V₀₁ m₁ r₀₁) u m₁ m₁ one) (zeroMat m₁ one) m₁ one :=
          matEq_trans (matMul_congr_left u m₁ m₁ one (matEq_symm hPV0PV))
            (matEq_trans (matMul_assoc (Γ := ΔP) (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ V m₁ r) u m₁ m₁ m₁ one)
              (matEq_trans (matMul_congr_right (metricProjector G₁ V₀₁ m₁ r₀₁) m₁ m₁ one hPVu0)
                (matMul_zero_right m₁ m₁ one _)))
        have huResNorm : ΔP ⊢[PRAAx] positive (orthResidualNormSq G₁ V w m₁ r) := Prf.hyp0
        have hc1 : ΔP ⊢[PRAAx] positivePivots (metricGram G₁ V' m₁ r') r' :=
          gram_appendCol_positivePivots_succ G₁ V w m₁ r hGsym₁.wk ihVpos huResNorm
        have hResKeq : ΔP ⊢[PRAAx] matEq (orthResidual G₁ K u m₁ gain) u m₁ one := by
          unfold orthResidual metricComplementProjector
          exact matEq_trans (matMul_sub_left (Γ := ΔP) (identityMat m₁) (metricProjector G₁ K m₁ gain) u m₁ m₁ one)
            (matEq_trans (matSub_congr_matEq (matMul_id_left u m₁ one) hPKu0) (matSub_zero_right u m₁ one))
        have hNormKeq : ΔP ⊢[PRAAx] rationalEq (orthResidualNormSq G₁ K u m₁ gain) (quadForm G₁ u m₁) := by
          unfold orthResidualNormSq
          exact quadForm_congr_vec hResKeq
        have huPosK : ΔP ⊢[PRAAx] positive (orthResidualNormSq G₁ K u m₁ gain) :=
          positive_of_rationalEq Prf.hyp0 (rationalEq_symm hNormKeq)
        have hc2 : ΔP ⊢[PRAAx] positivePivots (metricGram G₁ K' m₁ gain') gain' :=
          gram_appendCol_positivePivots_succ G₁ K u m₁ gain hGsym₁.wk ihKpos huPosK
        have hc3 : ΔP ⊢[PRAAx] r' ≐ r₀₁ + gain' :=
          (congrSucc ihR).eqTrans (add_succ r₀₁ gain).eqSymm
        have hc4 : ΔP ⊢[PRAAx] matEq (subMat V' zero zero m₁ r₀₁) V₀₁ m₁ r₀₁ := by
          have hzm : ΔP ⊢[PRAAx] le (zero + m₁) m₁ := le_congr (zero_add m₁).eqSymm (.eqRefl m₁) (le_refl m₁)
          have hr0r : ΔP ⊢[PRAAx] le (zero + r₀₁) r :=
            le_congr (zero_add r₀₁).eqSymm ihR.eqSymm (le_add_right r₀₁ gain)
          have hNest := matEq_subMat_subMat (Γ := ΔP) (A := V') (r0 := zero) (c0 := zero)
            (M0 := m₁) (N0 := r) (r1 := zero) (c1 := zero) (M := m₁) (N := r₀₁) hzm hr0r
          have hClean : ΔP ⊢[PRAAx] subMat V' (zero + zero) (zero + zero) m₁ r₀₁ ≐
              subMat V' zero zero m₁ r₀₁ := by
            ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
              with [.eqRefl V', zero_add zero, zero_add zero, .eqRefl m₁, .eqRefl r₀₁] using [subst_subMat]
          have hSub := matEq_subMat hzm hr0r (subMat_hcat_left V w m₁ r one)
          exact matEq_trans (matEq_congr hClean (.eqRefl _) (.eqRefl m₁) (.eqRefl r₀₁) (matEq_symm hNest))
            (matEq_trans hSub ihSub)
        have hc6PV' : ΔP ⊢[PRAAx] matEq (metricProjector G₁ V' m₁ r')
            (matAdd (metricProjector G₁ V m₁ r) (metricProjector G₁ u m₁ one) m₁ m₁) m₁ m₁ :=
          metricProjector_appendCol_eq_add G₁ V w m₁ r hGsym₁.wk hGpos₁.wk ihVpos huResNorm
        have hc6PK' : ΔP ⊢[PRAAx] matEq (metricProjector G₁ K' m₁ gain')
            (matAdd (metricProjector G₁ K m₁ gain) (metricProjector G₁ u m₁ one) m₁ m₁) m₁ m₁ :=
          metricProjector_appendCol_orth_eq_add G₁ K u m₁ gain hGsym₁.wk hGpos₁.wk ihKpos Prf.hyp0 hPKu0
        have hc6 : ΔP ⊢[PRAAx] matEq (metricProjector G₁ V' m₁ r')
            (matAdd (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K' m₁ gain') m₁ m₁) m₁ m₁ :=
          matEq_trans hc6PV'
            (matEq_trans (matAdd_congr_matEq ihAdd (matEq_refl _ m₁ m₁))
              (matEq_trans (matAdd_assoc (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K m₁ gain)
                  (metricProjector G₁ u m₁ one) m₁ m₁)
                (matAdd_congr_matEq (matEq_refl _ m₁ m₁) (matEq_symm hc6PK'))))
        have hV'sum : ΔP ⊢[PRAAx] positivePivots (metricGram G₁ V' m₁ (r + one)) (r + one) :=
          gram_appendCol_positivePivots G₁ V w m₁ r hGsym₁.wk ihVpos huResNorm
        have hV'sumNZ : ΔP ⊢[PRAAx] nonzero (determinant (metricGram G₁ V' m₁ (r + one)) (r + one)) :=
          symmetric_positive_nonzero (metricGram G₁ V' m₁ (r + one)) (r + one)
            (metricGram_symmetric G₁ V' m₁ (r + one) hGsym₁.wk) hV'sum
        have hPV'sum_eq : ΔP ⊢[PRAAx] metricProjector G₁ V' m₁ r' ≐ metricProjector G₁ V' m₁ (r + one) :=
          metricProjector_congr_cols (add_one_eq_succ r).eqSymm
        have hPV'sum_V' : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ V' m₁ (r + one)) V' m₁ m₁ (r + one))
            V' m₁ (r + one) := metricProjector_mul_V G₁ V' m₁ (r + one) hV'sumNZ
        have hPV'w : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ V' m₁ r') w m₁ m₁ one) w m₁ one := by
          have hzm : ΔP ⊢[PRAAx] le (zero + m₁) m₁ := le_congr (zero_add m₁).eqSymm (.eqRefl m₁) (le_refl m₁)
          have hr1 : ΔP ⊢[PRAAx] le (r + one) (r + one) := le_refl (r + one)
          have hSubW : ΔP ⊢[PRAAx] matEq (subMat V' zero r m₁ one) w m₁ one := subMat_hcat_right V w m₁ r one
          have s1 := matMul_congr_matEq (matEq_of_eq (M := m₁) (N := m₁) hPV'sum_eq) (matEq_symm hSubW)
          have s2 := matMul_subMat_cols (metricProjector G₁ V' m₁ (r + one)) V' m₁ m₁ r one (r + one) hr1
          have s3 := matEq_subMat hzm hr1 hPV'sum_V'
          exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 hSubW))
        have hPV'PV : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ V' m₁ r') (metricProjector G₁ V m₁ r) m₁ m₁ m₁)
            (metricProjector G₁ V m₁ r) m₁ m₁ :=
          matEq_trans (matMul_congr_left _ m₁ m₁ m₁ (matEq_of_eq hPV'sum_eq))
            (metricProjector_prefix_absorb G₁ V w m₁ r one hV'sumNZ)
        have hPV'Wt : ΔP ⊢[PRAAx] matEq
            (matMul (metricProjector G₁ V' m₁ r') (subMat W₁ zero zero m₁ t) m₁ m₁ t)
            (subMat W₁ zero zero m₁ t) m₁ t := by
          have s1 := matMul_congr_right (metricProjector G₁ V' m₁ r') m₁ m₁ t (matEq_symm ihW)
          have s2 := matEq_symm (matMul_assoc (Γ := ΔP) (metricProjector G₁ V' m₁ r')
            (metricProjector G₁ V m₁ r) (subMat W₁ zero zero m₁ t) m₁ m₁ m₁ t)
          have s3 := matMul_congr_left (subMat W₁ zero zero m₁ t) m₁ m₁ t hPV'PV
          exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 ihW))
        have hc5 : ΔP ⊢[PRAAx] matEq
            (matMul (metricProjector G₁ V' m₁ r') (subMat W₁ zero zero m₁ (succ t)) m₁ m₁ (succ t))
            (subMat W₁ zero zero m₁ (succ t)) m₁ (succ t) := by
          have hWsucc := subMat_cols_succ (Γ := ΔP) W₁ m₁ t
          have hLhs := matMul_congr_right (metricProjector G₁ V' m₁ r') m₁ m₁ (succ t) hWsucc
          have hHcat : ΔP ⊢[PRAAx] matEq
              (matMul (metricProjector G₁ V' m₁ r') (hcatMat (subMat W₁ zero zero m₁ t) w m₁ t one) m₁ m₁ (t + one))
              (hcatMat (subMat W₁ zero zero m₁ t) w m₁ t one) m₁ (t + one) :=
            matEq_trans
              (matMul_hcat_right (metricProjector G₁ V' m₁ r') (subMat W₁ zero zero m₁ t) w m₁ m₁ t one)
              (matEq_hcatMat hPV'Wt hPV'w)
          have hMulDim : ΔP ⊢[PRAAx]
              matMul (metricProjector G₁ V' m₁ r') (appendCol (subMat W₁ zero zero m₁ t) w m₁ t) m₁ m₁ (t + one) ≐
              matMul (metricProjector G₁ V' m₁ r') (appendCol (subMat W₁ zero zero m₁ t) w m₁ t) m₁ m₁ (succ t) := by
            ipra_congr (matMul (var 0) (var 1) (var 2) (var 2) (var 3) : PTm 4)
              with [.eqRefl _, .eqRefl _, .eqRefl m₁, add_one_eq_succ t] using [subst_matMul]
          have hApp := matEq_congr hMulDim (.eqRefl _) (.eqRefl m₁) (add_one_eq_succ t) hHcat
          exact matEq_trans hLhs (matEq_trans hApp (matEq_symm hWsucc))
        have hc7 : ΔP ⊢[PRAAx] matEq
            (matMul (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K' m₁ gain') m₁ m₁ m₁)
            (zeroMat m₁ m₁) m₁ m₁ := by
          let Tu := matMul (ratInv (metricGram G₁ u m₁ one) one)
            (matMul (transpose u m₁ one) G₁ one m₁ m₁) one one m₁
          have hPV0Pu0 : ΔP ⊢[PRAAx] matEq
              (matMul (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ u m₁ one) m₁ m₁ m₁)
              (zeroMat m₁ m₁) m₁ m₁ :=
            matEq_trans (matMul_congr_right _ m₁ m₁ m₁ (metricProjector_eq_explicit (Γ := ΔP) G₁ u m₁ one))
              (matEq_trans (matEq_symm (matMul_assoc (Γ := ΔP) (metricProjector G₁ V₀₁ m₁ r₀₁) u Tu m₁ m₁ one m₁))
                (matEq_trans (matMul_congr_left Tu m₁ one m₁ hPV0u0) (matMul_zero_left m₁ one m₁ Tu)))
          exact matEq_trans (matMul_congr_right _ m₁ m₁ m₁ hc6PK')
            (matEq_trans (matMul_add_right (Γ := ΔP) (metricProjector G₁ V₀₁ m₁ r₀₁)
              (metricProjector G₁ K m₁ gain) (metricProjector G₁ u m₁ one) m₁ m₁ m₁)
              (matEq_trans (matAdd_congr_matEq ihOrth hPV0Pu0) (matAdd_zero_right _ m₁ m₁)))
        have hc8 : ΔP ⊢[PRAAx] absorbIdxMatch V' W₁ m₁ r₀₁ idx' gain' (succ t) := by
          unfold absorbIdxMatch
          refine .allI (.impI ?_)
          let s : PTm (n + 2) := var 0
          let ΔI := lt s (Syn.shift gain') :: ΔP.map Fm.shift
          have hltS : ΔI ⊢[PRAAx] lt s (succ (Syn.shift gain)) := by
            have hEq : succ (Syn.shift gain) = Syn.shift gain' := by
              simp only [gain', Syn.shift, PTm.subst_succ]
            rw [hEq]
            exact Prf.hyp0
          refine .orE (Order.lt_succ_cases hltS) ?_ ?_
          · let ΔA := lt s (Syn.shift gain) :: ΔI
            have hAt : ΔA ⊢[PRAAx]
                lt (cell (Syn.shift idx) zero s) (Syn.shift t) ⋏
                matEq (colVec (Syn.shift V) (Syn.shift m₁) (Syn.shift r₀₁ + s))
                  (colVec (Syn.shift W₁) (Syn.shift m₁) (cell (Syn.shift idx) zero s))
                  (Syn.shift m₁) one := by
              exact ((ihIdx.allOpen.wk (ψ := lt s (Syn.shift gain'))).wk
                (ψ := lt s (Syn.shift gain))).impE (Prf.hyp0 : ΔA ⊢[PRAAx] lt s (Syn.shift gain))
            have hIdxEq : ΔA ⊢[PRAAx] Syn.shift idx' ≐
                hcatMat (Syn.shift idx) (Syn.shift (const1x1 t)) one (Syn.shift gain) one := by
              simp only [idx', Syn.shift, subst_hcatMat, one, PTm.subst_succ, PTm.subst_zero]
              exact .eqRefl _
            have hCellEq : ΔA ⊢[PRAAx] cell (Syn.shift idx') zero s ≐ cell (Syn.shift idx) zero s :=
              (cell_congr hIdxEq (.eqRefl zero) (.eqRefl s)).eqTrans
                (hcatMat_left (Syn.shift idx) (Syn.shift (const1x1 t)) one (Syn.shift gain) one zero s
                  zero_lt_one (Prf.hyp0 : ΔA ⊢[PRAAx] lt s (Syn.shift gain)))
            have hLtSucc : ΔA ⊢[PRAAx] lt (cell (Syn.shift idx') zero s) (Syn.shift (succ t)) := by
              have h1 : ΔA ⊢[PRAAx] lt (cell (Syn.shift idx) zero s) (succ (Syn.shift t)) :=
                Order.lt_succ_of_le (le_of_lt hAt.andE₁)
              have h2 : Syn.shift (succ t) = succ (Syn.shift t) := by
                simp only [Syn.shift, PTm.subst_succ]
              rw [h2]
              exact lt_congr hCellEq.eqSymm (.eqRefl _) h1
            have hRshift : ΔA ⊢[PRAAx] Syn.shift r ≐ Syn.shift r₀₁ + Syn.shift gain := by
              simpa only [Syn.shift, PTm.subst_add] using (Order.shift_eq ihR).wk.wk
            have hColLt : ΔA ⊢[PRAAx] lt (Syn.shift r₀₁ + s) (Syn.shift r) :=
              lt_congr (.eqRefl _) hRshift.eqSymm (add_lt_add_left (Syn.shift r₀₁) Prf.hyp0)
            have hV'Eq : ΔA ⊢[PRAAx] Syn.shift V' ≐
                appendCol (Syn.shift V) (Syn.shift w) (Syn.shift m₁) (Syn.shift r) := by
              simp only [V', appendCol, Syn.shift, subst_hcatMat, one, PTm.subst_succ, PTm.subst_zero]
              exact .eqRefl _
            have hColCongr : ΔA ⊢[PRAAx] colVec (Syn.shift V') (Syn.shift m₁) (Syn.shift r₀₁ + s) ≐
                colVec (appendCol (Syn.shift V) (Syn.shift w) (Syn.shift m₁) (Syn.shift r))
                  (Syn.shift m₁) (Syn.shift r₀₁ + s) := by
              ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3)
                with [hV'Eq, .eqRefl _, .eqRefl _] using [subst_colVec]
            have hColV' : ΔA ⊢[PRAAx] matEq
                (colVec (Syn.shift V') (Syn.shift m₁) (Syn.shift r₀₁ + s))
                (colVec (Syn.shift V) (Syn.shift m₁) (Syn.shift r₀₁ + s))
                (Syn.shift m₁) one :=
              matEq_congr hColCongr.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl one)
                (colVec_appendCol_left (Syn.shift V) (Syn.shift w) (Syn.shift m₁) (Syn.shift r)
                  (Syn.shift r₀₁ + s) hColLt)
            have hColW : ΔA ⊢[PRAAx] colVec (Syn.shift W₁) (Syn.shift m₁) (cell (Syn.shift idx) zero s) ≐
                colVec (Syn.shift W₁) (Syn.shift m₁) (cell (Syn.shift idx') zero s) := by
              ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3)
                with [.eqRefl _, .eqRefl _, hCellEq.eqSymm] using [subst_colVec]
            exact .andI hLtSucc
              (matEq_congr (.eqRefl _) hColW (.eqRefl _) (.eqRefl one) (matEq_trans hColV' hAt.andE₂))
          · let ΔB := (s ≐ Syn.shift gain) :: ΔI
            have hsGain : ΔB ⊢[PRAAx] s ≐ Syn.shift gain := Prf.hyp0
            have hIdxEq : ΔB ⊢[PRAAx] Syn.shift idx' ≐
                hcatMat (Syn.shift idx) (Syn.shift (const1x1 t)) one (Syn.shift gain) one := by
              simp only [idx', Syn.shift, subst_hcatMat, one, PTm.subst_succ, PTm.subst_zero]
              exact .eqRefl _
            have hGainLt : ΔB ⊢[PRAAx] lt (Syn.shift gain) (Syn.shift gain + one) :=
              lt_congr (.eqRefl _) (add_one_eq_succ _).eqSymm (le_refl (succ (Syn.shift gain)))
            have hCellGain : ΔB ⊢[PRAAx] cell (Syn.shift idx') zero (Syn.shift gain) ≐ Syn.shift t := by
              have h1 := (cell_congr hIdxEq (.eqRefl zero) (.eqRefl (Syn.shift gain))).eqTrans
                (hcatMat_right (Syn.shift idx) (Syn.shift (const1x1 t)) one (Syn.shift gain) one
                  zero (Syn.shift gain) zero_lt_one (le_refl _) hGainLt)
              have hc1 : Syn.shift (const1x1 t) = const1x1 (Syn.shift t) := by
                simp only [Syn.shift, subst_const1x1]
              have h2 : ΔB ⊢[PRAAx] cell (Syn.shift (const1x1 t)) zero (monus (Syn.shift gain) (Syn.shift gain)) ≐
                  cell (const1x1 (Syn.shift t)) zero zero := by
                rw [hc1]
                exact cell_congr (.eqRefl _) (.eqRefl zero) (monus_self _)
              exact h1.eqTrans (h2.eqTrans (const1x1_at _))
            have hCellEq : ΔB ⊢[PRAAx] cell (Syn.shift idx') zero s ≐ Syn.shift t :=
              (cell_congr (.eqRefl _) (.eqRefl zero) hsGain).eqTrans hCellGain
            have hLtSucc : ΔB ⊢[PRAAx] lt (cell (Syn.shift idx') zero s) (Syn.shift (succ t)) := by
              have h2 : Syn.shift (succ t) = succ (Syn.shift t) := by
                simp only [Syn.shift, PTm.subst_succ]
              rw [h2]
              exact lt_congr hCellEq.eqSymm (.eqRefl _) (le_refl (succ (Syn.shift t)))
            have hRshift : ΔB ⊢[PRAAx] Syn.shift r₀₁ + s ≐ Syn.shift r := by
              have hRr : ΔB ⊢[PRAAx] Syn.shift r ≐ Syn.shift r₀₁ + Syn.shift gain := by
                simpa only [Syn.shift, PTm.subst_add] using (Order.shift_eq ihR).wk.wk
              exact (congrAdd (.eqRefl _) hsGain).eqTrans hRr.eqSymm
            have hV'Eq : ΔB ⊢[PRAAx] Syn.shift V' ≐
                appendCol (Syn.shift V) (Syn.shift w) (Syn.shift m₁) (Syn.shift r) := by
              simp only [V', appendCol, Syn.shift, subst_hcatMat, one, PTm.subst_succ, PTm.subst_zero]
              exact .eqRefl _
            have hColV'r : ΔB ⊢[PRAAx] colVec (Syn.shift V') (Syn.shift m₁) (Syn.shift r₀₁ + s) ≐
                colVec (appendCol (Syn.shift V) (Syn.shift w) (Syn.shift m₁) (Syn.shift r))
                  (Syn.shift m₁) (Syn.shift r) := by
              ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3)
                with [hV'Eq, .eqRefl _, hRshift] using [subst_colVec]
            have hColApp := matEq_congr hColV'r.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl one)
              (colVec_appendCol_right (Syn.shift V) (Syn.shift w) (Syn.shift m₁) (Syn.shift r))
            have hwEq : ΔB ⊢[PRAAx] Syn.shift w ≐
                colVec (Syn.shift W₁) (Syn.shift m₁) (cell (Syn.shift idx') zero s) := by
              have hwShift : Syn.shift w = colVec (Syn.shift W₁) (Syn.shift m₁) (Syn.shift t) := by
                simp only [w, Syn.shift, subst_colVec]
              rw [hwShift]
              ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3)
                with [.eqRefl _, .eqRefl _, hCellEq.eqSymm] using [subst_colVec]
            exact .andI hLtSucc (matEq_congr (.eqRefl _) hwEq (.eqRefl _) (.eqRefl one) hColApp)
        exact absorbInv_congr_state hV.eqSymm hr.eqSymm hK.eqSymm hgain.eqSymm hidx.eqSymm
          (.andI hc1 (.andI hc2 (.andI hc3 (.andI hc4 (.andI hc5 (.andI hc6 (.andI hc7 hc8)))))))
      · let ΔZ := rationalEq (quadForm G₁ u m₁) scalarZero :: Δ
        have hFlag : ΔZ ⊢[PRAAx] flag ≐ zero := isPos_of_rationalEq_zero Prf.hyp0
        have hV : ΔZ ⊢[PRAAx] absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ V :=
          (absorbBasis_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_zero (.eqRefl zero)))
        have hr : ΔZ ⊢[PRAAx] absorbRank G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ r :=
          (absorbRank_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_zero (.eqRefl zero)))
        have hK : ΔZ ⊢[PRAAx] kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ K :=
          (kernelCompBasis_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_zero (.eqRefl zero)))
        have hgain : ΔZ ⊢[PRAAx] absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ gain :=
          (absorbGain_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_zero (.eqRefl zero)))
        have hidx : ΔZ ⊢[PRAAx] absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ idx :=
          (absorbIdx_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans
            ((condVal_congr hFlag (.eqRefl _) (.eqRefl _)).eqTrans (condVal_zero (.eqRefl zero)))
        have ih2 := ih.wk (ψ := rationalEq (quadForm G₁ u m₁) scalarZero)
        have ihVpos := ih2.andE₁
        have ihKpos := ih2.andE₂.andE₁
        have ihR := ih2.andE₂.andE₂.andE₁
        have ihSub := ih2.andE₂.andE₂.andE₂.andE₁
        have ihWt := ih2.andE₂.andE₂.andE₂.andE₂.andE₁
        have ihAdd := ih2.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        have ihOrth := ih2.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        have ihIdx := ih2.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
        have hVnz : ΔZ ⊢[PRAAx] nonzero (determinant (metricGram G₁ V m₁ r) r) :=
          symmetric_positive_nonzero (metricGram G₁ V m₁ r) r
            (metricGram_symmetric G₁ V m₁ r hGsym₁.wk) ihVpos
        have hSpan : ΔZ ⊢[PRAAx] matEq (matMul V (spanCoeff G₁ V w m₁ r) m₁ r one) w m₁ one :=
          orthResidualNormSq_zero_implies_in_span G₁ V w m₁ r hGsym₁.wk hGpos₁.wk hVnz Prf.hyp0
        have hPVw : ΔZ ⊢[PRAAx] matEq (matMul (metricProjector G₁ V m₁ r) w m₁ m₁ one) w m₁ one :=
          matEq_trans (matMul_congr_right _ m₁ m₁ one (matEq_symm hSpan))
            (matEq_trans (matEq_symm (matMul_assoc (Γ := ΔZ) (metricProjector G₁ V m₁ r) V
              (spanCoeff G₁ V w m₁ r) m₁ m₁ r one))
              (matEq_trans (matMul_congr_left (spanCoeff G₁ V w m₁ r) m₁ r one
                (metricProjector_mul_V G₁ V m₁ r hVnz)) hSpan))
        have hc5 : ΔZ ⊢[PRAAx] matEq
            (matMul (metricProjector G₁ V m₁ r) (subMat W₁ zero zero m₁ (succ t)) m₁ m₁ (succ t))
            (subMat W₁ zero zero m₁ (succ t)) m₁ (succ t) := by
          have hWsucc := subMat_cols_succ (Γ := ΔZ) W₁ m₁ t
          have hLhs := matMul_congr_right (metricProjector G₁ V m₁ r) m₁ m₁ (succ t) hWsucc
          have hHcat : ΔZ ⊢[PRAAx] matEq
              (matMul (metricProjector G₁ V m₁ r) (hcatMat (subMat W₁ zero zero m₁ t) w m₁ t one) m₁ m₁ (t + one))
              (hcatMat (subMat W₁ zero zero m₁ t) w m₁ t one) m₁ (t + one) :=
            matEq_trans
              (matMul_hcat_right (metricProjector G₁ V m₁ r) (subMat W₁ zero zero m₁ t) w m₁ m₁ t one)
              (matEq_hcatMat ihWt hPVw)
          have hMulDim : ΔZ ⊢[PRAAx]
              matMul (metricProjector G₁ V m₁ r) (appendCol (subMat W₁ zero zero m₁ t) w m₁ t) m₁ m₁ (t + one) ≐
              matMul (metricProjector G₁ V m₁ r) (appendCol (subMat W₁ zero zero m₁ t) w m₁ t) m₁ m₁ (succ t) := by
            ipra_congr (matMul (var 0) (var 1) (var 2) (var 2) (var 3) : PTm 4)
              with [.eqRefl _, .eqRefl _, .eqRefl m₁, add_one_eq_succ t] using [subst_matMul]
          have hApp := matEq_congr hMulDim (.eqRefl _) (.eqRefl m₁) (add_one_eq_succ t) hHcat
          exact matEq_trans hLhs (matEq_trans hApp (matEq_symm hWsucc))
        have hc8 : ΔZ ⊢[PRAAx] absorbIdxMatch V W₁ m₁ r₀₁ idx gain (succ t) := by
          unfold absorbIdxMatch
          refine .allI (.impI ?_)
          let s : PTm (n + 2) := var 0
          let ΔI := lt s (Syn.shift gain) :: ΔZ.map Fm.shift
          have hAt : ΔI ⊢[PRAAx]
              lt (cell (Syn.shift idx) zero s) (Syn.shift t) ⋏
              matEq (colVec (Syn.shift V) (Syn.shift m₁) (Syn.shift r₀₁ + s))
                (colVec (Syn.shift W₁) (Syn.shift m₁) (cell (Syn.shift idx) zero s))
                (Syn.shift m₁) one := by
            exact (ihIdx.allOpen.wk (ψ := lt s (Syn.shift gain))).impE
              (Prf.hyp0 : ΔI ⊢[PRAAx] lt s (Syn.shift gain))
          have hLtSucc : ΔI ⊢[PRAAx] lt (cell (Syn.shift idx) zero s) (Syn.shift (succ t)) := by
            have h1 : ΔI ⊢[PRAAx] lt (cell (Syn.shift idx) zero s) (succ (Syn.shift t)) :=
              Order.lt_succ_of_le (le_of_lt hAt.andE₁)
            have h2 : Syn.shift (succ t) = succ (Syn.shift t) := by
              simp only [Syn.shift, PTm.subst_succ]
            rw [h2]
            exact h1
          exact .andI hLtSucc hAt.andE₂
        exact absorbInv_congr_state hV.eqSymm hr.eqSymm hK.eqSymm hgain.eqSymm hidx.eqSymm
          (.andI ihVpos (.andI ihKpos (.andI ihR (.andI ihSub (.andI hc5 (.andI ihAdd (.andI ihOrth hc8)))))))
  have hk := hall.allE k
  dsimp only [invFm, G₁, V₀₁, W₁, m₁, r₀₁, k₁] at hk
  simp only [Fm.subst_imp, subst_le, subst_absorbInv, subst_absorbBasis, subst_absorbRank,
    subst_kernelCompBasis, subst_absorbGain, subst_absorbIdx, subst_inst_shift,
    Syn.subst_var, Syn.inst_zero] at hk
  exact hk.impE (le_refl k)

/-- Main invariant and kernel-complement package for primitive-recursive column-block absorption. -/
theorem absorbCols_kernel_complement (G V₀ W m r₀ k : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    let V := absorbBasis G V₀ W m r₀ k
    let r := absorbRank G V₀ W m r₀ k
    let K := kernelCompBasis G V₀ W m r₀ k
    let gain := absorbGain G V₀ W m r₀ k
    let idx := absorbIdx G V₀ W m r₀ k
    let C := kernelCompProj G V₀ W m r₀ k
    Γ ⊢[PRAAx]
      positivePivots (metricGram G V m r) r ⋏
      positivePivots (metricGram G K m gain) gain ⋏
      (r ≐ r₀ + gain) ⋏
      matEq (subMat V zero zero m r₀) V₀ m r₀ ⋏
      matEq (matMul (metricProjector G V m r) (subMat W zero zero m k) m m k)
        (subMat W zero zero m k) m k ⋏
      orthProjector G C m ⋏
      matEq (metricProjector G V m r) (matAdd (metricProjector G V₀ m r₀) C m m) m m ⋏
      matEq C (matSub (metricProjector G V m r) (metricProjector G V₀ m r₀) m m) m m ⋏
      matEq (matMul (metricProjector G V₀ m r₀) C m m m) (zeroMat m m) m m ⋏
      matEq (matMul C (metricProjector G V₀ m r₀) m m m) (zeroMat m m) m m ⋏
      (matTrace C m ≐ natCode gain) ⋏
      absorbIdxMatch V W m r₀ idx gain k := by
  intro V r K gain idx C
  have hInv := absorbCols_invariant G V₀ W m r₀ k hGsym hGpos hPos0
  have h1 := hInv.andE₁
  have h2 := hInv.andE₂.andE₁
  have h3 := hInv.andE₂.andE₂.andE₁
  have h4 := hInv.andE₂.andE₂.andE₂.andE₁
  have h5 := hInv.andE₂.andE₂.andE₂.andE₂.andE₁
  have h6 : Γ ⊢[PRAAx] matEq (metricProjector G V m r) (matAdd (metricProjector G V₀ m r₀) C m m) m m :=
    hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have h7 : Γ ⊢[PRAAx] matEq (matMul (metricProjector G V₀ m r₀) C m m m) (zeroMat m m) m m :=
    hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have h8 := hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hKnz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G K m gain) gain) :=
    symmetric_positive_nonzero (metricGram G K m gain) gain (metricGram_symmetric G K m gain hGsym) h2
  have hV0nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V₀ m r₀) r₀) :=
    symmetric_positive_nonzero (metricGram G V₀ m r₀) r₀ (metricGram_symmetric G V₀ m r₀ hGsym) hPos0
  have hCorth : Γ ⊢[PRAAx] orthProjector G C m := orthProjector_metricProjector G K m gain hGsym hKnz
  have hPV0orth : Γ ⊢[PRAAx] orthProjector G (metricProjector G V₀ m r₀) m :=
    orthProjector_metricProjector G V₀ m r₀ hGsym hV0nz
  have hSub : Γ ⊢[PRAAx] matEq C (matSub (metricProjector G V m r) (metricProjector G V₀ m r₀) m m) m m := by
    let PV₀ := metricProjector G V₀ m r₀
    have s1 := matSub_add_cancel (Γ := Γ) C PV₀ m m
    have s2 : Γ ⊢[PRAAx] matEq (matSub (matAdd PV₀ C m m) PV₀ m m)
        (matSub (matAdd C PV₀ m m) PV₀ m m) m m :=
      matSub_congr_matEq (matAdd_comm (Γ := Γ) PV₀ C m m) (matEq_refl (Γ := Γ) PV₀ m m)
    have s3 : Γ ⊢[PRAAx] matEq (matSub (metricProjector G V m r) PV₀ m m)
        (matSub (matAdd PV₀ C m m) PV₀ m m) m m :=
      matSub_congr_matEq h6 (matEq_refl (Γ := Γ) PV₀ m m)
    exact matEq_trans (matEq_symm s1) (matEq_trans (matEq_symm s2) (matEq_symm s3))
  have hComm : Γ ⊢[PRAAx] matEq (matMul C (metricProjector G V₀ m r₀) m m m) (zeroMat m m) m m :=
    orthProjector_zero_comm G (metricProjector G V₀ m r₀) C m hGsym hGpos hPV0orth hCorth h7
  have hTr : Γ ⊢[PRAAx] matTrace C m ≐ natCode gain := metricProjector_trace G K m gain hKnz
  exact .andI h1 (.andI h2 (.andI h3 (.andI h4 (.andI h5 (.andI hCorth
    (.andI h6 (.andI hSub (.andI h7 (.andI hComm (.andI hTr h8))))))))))

/-- `(0, 0)` entry of a `1 × 1` matrix product equals the product of `(0, 0)` entries. -/
theorem matMul_1x1_at (A B : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B one one one) zero zero)
      (multiply (cell A zero zero) (cell B zero zero)) := by
  have hEmb := matMul_cell_embedding (Γ := Γ) A B one one one zero zero zero_lt_one zero_lt_one
  have hSucc := GaussianRationalMatrixFiniteSums.scalar_dot_succ (Γ := Γ)
    (RationalRowSpanGaussianEmbedding.matrix A one one)
    (RationalRowSpanGaussianEmbedding.matrix B one one) zero zero zero
  have hZero := GaussianRationalMatrixFiniteSums.scalar_dot_zero (Γ := Γ)
    (RationalRowSpanGaussianEmbedding.matrix A one one)
    (RationalRowSpanGaussianEmbedding.matrix B one one) zero zero
  have hLA := RationalRowSpanGaussianEmbedding.matrix_lookup (Γ := Γ) A one one zero zero zero_lt_one zero_lt_one
  have hLB := RationalRowSpanGaussianEmbedding.matrix_lookup (Γ := Γ) B one one zero zero zero_lt_one zero_lt_one
  have hMul : Γ ⊢[PRAAx]
      GaussianRationalHorner.qmul
        (cell (RationalRowSpanGaussianEmbedding.matrix A one one) zero zero)
        (cell (RationalRowSpanGaussianEmbedding.matrix B one one) zero zero) ≐
      GaussianRationalHorner.qmul (RationalGaussianEmbedding.embed (cell A zero zero))
        (RationalGaussianEmbedding.embed (cell B zero zero)) :=
    GaussianRationalSyntheticDivision.qmul_congr hLA hLB
  have hAddZero : Γ ⊢[PRAAx]
      GaussianRationalHorner.qadd GaussianRationalHorner.qzero
        (GaussianRationalHorner.qmul (RationalGaussianEmbedding.embed (cell A zero zero))
          (RationalGaussianEmbedding.embed (cell B zero zero))) ≐
      GaussianRationalHorner.qmul (RationalGaussianEmbedding.embed (cell A zero zero))
        (RationalGaussianEmbedding.embed (cell B zero zero)) :=
    GaussianRationalSyntheticDivision.qzero_add _ (GaussianRationalHorner.qmul_canonical _ _)
  have hRhs : Γ ⊢[PRAAx]
      RationalGaussianEmbedding.embed (cell (matMul A B one one one) zero zero) ≐
      RationalGaussianEmbedding.embed (multiply (cell A zero zero) (cell B zero zero)) :=
    hEmb.eqTrans (hSucc.eqTrans ((GaussianRationalSyntheticDivision.qadd_congr hZero hMul).eqTrans
      (hAddZero.eqTrans (RationalGaussianEmbedding.embed_multiply _ _).eqSymm)))
  exact (RationalGaussianEmbedding.embed_eq_iff _ _).iffMp hRhs

/-- Trace of a `1 × 1` matrix equals its `(0, 0)` entry. -/
theorem matTrace_one (A : PTm n) :
    Γ ⊢[PRAAx] rationalEq (matTrace A one) (cell A zero zero) := by
  have hSucc : Γ ⊢[PRAAx] matTrace A one ≐
      add (sum RationalMatrixTraceAndProjectors.diagSumBody zero A)
        (term RationalMatrixTraceAndProjectors.diagSumBody zero A) :=
    RationalFiniteSum.sum_succ RationalMatrixTraceAndProjectors.diagSumBody zero A
  have hZero : Γ ⊢[PRAAx] sum RationalMatrixTraceAndProjectors.diagSumBody zero A ≐ scalarZero :=
    sum_zero_eq_scalarZero RationalMatrixTraceAndProjectors.diagSumBody A
  have hTerm : term RationalMatrixTraceAndProjectors.diagSumBody zero A = cell A zero zero := by
    rw [RationalFiniteSum.term, RationalMatrixTraceAndProjectors.inst2_diagSumBody]
  have hEq : Γ ⊢[PRAAx] matTrace A one ≐ recode (cell A zero zero) :=
    (hSucc.eqTrans (add_congr hZero (by rw [hTerm]; exact .eqRefl _))).eqTrans
      (add_zero_left (cell A zero zero))
  exact rationalEq_trans (rationalEq_of_eq hEq) (rationalEq_recode (cell A zero zero))

/-- `(0, 0)` entry of `ratInv A one` equals the reciprocal of `cell A zero zero`. -/
theorem ratInv_1x1 (A : PTm n) (hDet : Γ ⊢[PRAAx] nonzero (determinant A one))
    (hNZ : Γ ⊢[PRAAx] nonzero (cell A zero zero)) :
    Γ ⊢[PRAAx] rationalEq (cell (ratInv A one) zero zero) (reciprocal (cell A zero zero)) := by
  have hInvL := ratInv_mul_left A one hDet
  have hAt := matEq_at hInvL zero_lt_one zero_lt_one
  have hId : Γ ⊢[PRAAx] cell (identityMat one) zero zero ≐ scalarOne :=
    (identityMat_at one zero zero zero_lt_one zero_lt_one).eqTrans
      ((condVal_congr (RationalMatrixAlgebra.isEq_self zero) (.eqRefl _) (.eqRefl _)).eqTrans
        (condVal_one (.eqRefl one)))
  have hMul : Γ ⊢[PRAAx] rationalEq (multiply (cell (ratInv A one) zero zero) (cell A zero zero)) scalarOne :=
    rationalEq_trans (rationalEq_symm (matMul_1x1_at (Γ := Γ) (ratInv A one) A))
      (rationalEq_trans hAt (RationalDivision.rationalEq_of_eq hId))
  have hR := RationalDivision.rationalEq_multiply_congr hMul (rationalEq_refl (reciprocal (cell A zero zero)))
  have hL : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply (cell (ratInv A one) zero zero) (cell A zero zero)) (reciprocal (cell A zero zero)))
      (cell (ratInv A one) zero zero) :=
    rationalEq_trans (RationalDivision.rationalEq_of_eq
      ((multiply_associative _ _ _).eqTrans
        ((multiply_congr (.eqRefl _) (RationalDivision.multiply_reciprocal_right _ hNZ)).eqTrans
          (RationalDivision.multiply_one_right _))))
      (rationalEq_recode _)
  have hRhs : Γ ⊢[PRAAx] rationalEq (multiply scalarOne (reciprocal (cell A zero zero)))
      (reciprocal (cell A zero zero)) :=
    rationalEq_trans (RationalDivision.rationalEq_of_eq (RationalDivision.multiply_one_left _))
      (rationalEq_recode _)
  exact rationalEq_trans (rationalEq_symm hL) (rationalEq_trans hR hRhs)

/-- Cyclic trace formula for a rank-1 `G`-orthogonal projector times a matrix `A`:
`tr(P_u A) ≈ ⟨u, A u⟩_G / ⟨u, u⟩_G`. -/
theorem rankOne_projector_trace_eq (G u A m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (huPos : Γ ⊢[PRAAx] positive (quadForm G u m)) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul (metricProjector G u m one) A m m m) m)
      (divide (bilinearForm G u (matMul A u m m one) m) (quadForm G u m)) := by
  let M1 := metricGram G u m one
  let Au := matMul A u m m one
  let GTu := matMul (transpose u m one) G one m m
  let B1 := matMul (ratInv M1 one) GTu one one m
  have huNZ : Γ ⊢[PRAAx] nonzero (quadForm G u m) := RationalDivision.positive_nonzero huPos
  have hGramNZ : Γ ⊢[PRAAx] nonzero (determinant M1 one) := (positive_metricGram_1x1 hGsym huPos).andE₂
  have hP := metricProjector_eq_explicit (Γ := Γ) G u m one
  have hPA : Γ ⊢[PRAAx] matEq (matMul (metricProjector G u m one) A m m m)
      (matMul u (matMul B1 A one m m) m one m) m m :=
    matEq_trans (matMul_congr_left A m m m hP) (matMul_assoc (Γ := Γ) u B1 A m one m m)
  have hCyc : Γ ⊢[PRAAx] rationalEq (matTrace (matMul (metricProjector G u m one) A m m m) m)
      (matTrace (matMul (matMul B1 A one m m) u one m one) one) :=
    rationalEq_trans (RationalDivision.rationalEq_of_eq (matTrace_congr_matEq hPA))
      (RationalDivision.rationalEq_of_eq (matTrace_mul_cyclic u (matMul B1 A one m m) m one))
  have hTr1 := matTrace_one (Γ := Γ) (matMul (matMul B1 A one m m) u one m one)
  have hReassoc : Γ ⊢[PRAAx] matEq (matMul (matMul B1 A one m m) u one m one)
      (matMul (ratInv M1 one) (matMul GTu Au one m one) one one one) one one :=
    matEq_trans (matMul_assoc (Γ := Γ) B1 A u one m m one)
      (matMul_assoc (Γ := Γ) (ratInv M1 one) GTu Au one one m one)
  have hCell1 := matEq_at hReassoc zero_lt_one zero_lt_one
  have hProd := matMul_1x1_at (Γ := Γ) (ratInv M1 one) (matMul GTu Au one m one)
  have hInv : Γ ⊢[PRAAx] rationalEq (cell (ratInv M1 one) zero zero) (reciprocal (quadForm G u m)) := by
    have hM1nz : Γ ⊢[PRAAx] nonzero (cell M1 zero zero) := huNZ
    exact ratInv_1x1 M1 hGramNZ hM1nz
  have hBilEq : cell (matMul GTu Au one m one) zero zero = bilinearForm G u Au m := rfl
  have hMulEq : Γ ⊢[PRAAx] rationalEq
      (multiply (cell (ratInv M1 one) zero zero) (cell (matMul GTu Au one m one) zero zero))
      (divide (bilinearForm G u Au m) (quadForm G u m)) := by
    have h1 := RationalDivision.rationalEq_multiply_congr hInv
      (rationalEq_refl (cell (matMul GTu Au one m one) zero zero))
    have h2 : Γ ⊢[PRAAx] multiply (reciprocal (quadForm G u m)) (bilinearForm G u Au m) ≐
        divide (bilinearForm G u Au m) (quadForm G u m) := by
      unfold divide
      exact multiply_commutative _ _
    rw [hBilEq] at h1 ⊢
    exact rationalEq_trans h1 (RationalDivision.rationalEq_of_eq h2)
  exact rationalEq_trans hCyc (rationalEq_trans hTr1
    (rationalEq_trans hCell1 (rationalEq_trans hProd hMulEq)))

private theorem rationalLE_sub_of_add_eq (q0 q c d : PTm n)
    (hAdd : Γ ⊢[PRAAx] rationalEq q0 (add q c))
    (hLe : Γ ⊢[PRAAx] rationalLE d c) :
    Γ ⊢[PRAAx] rationalLE q (subtract q0 d) := by
  have hToLe : Γ ⊢[PRAAx] zle (numeratorOf d * ZT.ofNat (denominatorOf c))
      (numeratorOf c * ZT.ofNat (denominatorOf d)) := RationalArgmin.to_zle d c hLe
  let uQC := numeratorOf q * ZT.ofNat (denominatorOf c) + numeratorOf c * ZT.ofNat (denominatorOf q)
  let dQC := denominatorOf q * denominatorOf c
  have hRepQC : Γ ⊢[PRAAx] represents (add q c) uQC dQC :=
    represents_add q c (numeratorOf q) (numeratorOf c) (denominatorOf q) (denominatorOf c)
      (represents_self q) (represents_self c)
  have hdQC : Γ ⊢[PRAAx] le one dQC :=
    positive_product (RationalNormalForm.denominator_positive q) (RationalNormalForm.denominator_positive c)
  let uSub := uQC * ZT.ofNat (denominatorOf d) + (-(numeratorOf d)) * ZT.ofNat dQC
  let dSub := dQC * denominatorOf d
  have hRepSub : Γ ⊢[PRAAx] represents (subtract (add q c) d) uSub dSub :=
    represents_add (add q c) (negative d) uQC (-(numeratorOf d)) dQC (denominatorOf d)
      hRepQC (RationalArithmetic.negative_value d)
  have hdSub : Γ ⊢[PRAAx] le one dSub :=
    positive_product hdQC (RationalNormalForm.denominator_positive d)
  have hSubLe : Γ ⊢[PRAAx] rationalLE q (subtract (add q c) d) := by
    refine order_of_representations q (subtract (add q c) d) (numeratorOf q) uSub (denominatorOf q) dSub
      (represents_self q) hRepSub (RationalNormalForm.denominator_positive q) hdSub ?_
    let lhs := numeratorOf d * ZT.ofNat (denominatorOf c)
    let rhs := numeratorOf c * ZT.ofNat (denominatorOf d)
    let gap := monus (rhs.pos + lhs.neg) (lhs.pos + rhs.neg)
    have hZ := zle_toZ hToLe
    refine zle_of_toZ ((denominatorOf q * denominatorOf q) * gap) ?_
    change ZT.toZ Γ lhs + Groth.ι (Q.mk Γ gap) = ZT.toZ Γ rhs at hZ
    simp only [uSub, uQC, dSub, dQC, lhs, rhs,
      ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul] at hZ ⊢
    linear_combination Groth.ι (Q.mk Γ (denominatorOf q)) * Groth.ι (Q.mk Γ (denominatorOf q)) * hZ
  exact rationalLE_of_rationalEq_right
    (RationalDivision.rationalEq_subtract_congr (rationalEq_symm hAdd) (rationalEq_refl d)) hSubLe

private theorem rationalEq_sub_of_add_eq (q0 q c : PTm n)
    (hAdd : Γ ⊢[PRAAx] rationalEq q0 (add q c)) :
    Γ ⊢[PRAAx] rationalEq q (subtract q0 c) := by
  have hSubSelf : Γ ⊢[PRAAx] add c (negative c) ≐ scalarZero := RationalDivision.subtract_self c
  have hAssoc : Γ ⊢[PRAAx] add (add q c) (negative c) ≐ add q (add c (negative c)) :=
    add_associative q c (negative c)
  have hZero : Γ ⊢[PRAAx] add q (add c (negative c)) ≐ recode q :=
    (add_congr (.eqRefl q) hSubSelf).eqTrans (RationalDivision.add_zero_right q)
  have hCancel : Γ ⊢[PRAAx] rationalEq (subtract (add q c) c) q :=
    rationalEq_trans (RationalDivision.rationalEq_of_eq (hAssoc.eqTrans hZero)) (rationalEq_recode q)
  exact rationalEq_trans (rationalEq_symm hCancel)
    (RationalDivision.rationalEq_subtract_congr (rationalEq_symm hAdd) (rationalEq_refl c))

/-- Additive trace-energy splitting across one column-block absorption step:
`tr(Q₀ A) ≈ tr(Q A) + tr(C A)` and `tr(Q A) ≈ tr(Q₀ A) - tr(C A)`. -/
theorem absorbCols_energy_split (G₁ G₂ P₀ V₀ W M m r₀ k : PTm n)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G₂ V₀ m r₀) r₀) :
    let V := absorbBasis G₂ V₀ W m r₀ k
    let r := absorbRank G₂ V₀ W m r₀ k
    let C := kernelCompProj G₂ V₀ W m r₀ k
    let Q₀ := metricComplementProjector G₂ V₀ m r₀
    let Q := metricComplementProjector G₂ V m r
    let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
    Γ ⊢[PRAAx]
      rationalEq (matTrace (matMul Q₀ A m m m) m)
        (add (matTrace (matMul Q A m m m) m) (matTrace (matMul C A m m m) m)) ⋏
      rationalEq (matTrace (matMul Q A m m m) m)
        (subtract (matTrace (matMul Q₀ A m m m) m) (matTrace (matMul C A m m m) m)) := by
  intro V r C Q₀ Q A
  have hKC := absorbCols_kernel_complement G₂ V₀ W m r₀ k hG₂sym hG₂pos hPos0
  have hAdd := hKC.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hQ0Split : Γ ⊢[PRAAx] matEq Q₀ (matAdd Q C m m) m m := by
    let PV := metricProjector G₂ V m r
    let PV₀ := metricProjector G₂ V₀ m r₀
    have hQPV : Γ ⊢[PRAAx] matEq (matAdd Q PV m m) (identityMat m) m m := by
      unfold Q metricComplementProjector matSub
      exact matEq_trans (matAdd_assoc (Γ := Γ) (identityMat m) (matNeg PV m m) PV m m)
        (matEq_trans (matAdd_congr_matEq (matEq_refl (identityMat m) m m)
            (matEq_trans (matAdd_comm (Γ := Γ) (matNeg PV m m) PV m m) (matAdd_neg_cancel (Γ := Γ) PV m m)))
          (matAdd_zero_right (identityMat m) m m))
    have hQ0PV0 : Γ ⊢[PRAAx] matEq (matAdd Q₀ PV₀ m m) (identityMat m) m m := by
      unfold Q₀ metricComplementProjector matSub
      exact matEq_trans (matAdd_assoc (Γ := Γ) (identityMat m) (matNeg PV₀ m m) PV₀ m m)
        (matEq_trans (matAdd_congr_matEq (matEq_refl (identityMat m) m m)
            (matEq_trans (matAdd_comm (Γ := Γ) (matNeg PV₀ m m) PV₀ m m) (matAdd_neg_cancel (Γ := Γ) PV₀ m m)))
          (matAdd_zero_right (identityMat m) m m))
    have hQC : Γ ⊢[PRAAx] matEq (matAdd (matAdd Q C m m) PV₀ m m) (matAdd Q₀ PV₀ m m) m m := by
      have s1 := matAdd_assoc (Γ := Γ) Q C PV₀ m m
      have s2 := matAdd_congr_matEq (matEq_refl Q m m) (matAdd_comm (Γ := Γ) C PV₀ m m)
      have s3 := matAdd_congr_matEq (matEq_refl Q m m) (matEq_symm hAdd)
      exact matEq_trans (matEq_trans s1 (matEq_trans s2 s3)) (matEq_trans hQPV (matEq_symm hQ0PV0))
    exact matEq_trans (matEq_symm (matSub_add_cancel (Γ := Γ) Q₀ PV₀ m m))
      (matEq_trans (matSub_congr_matEq (matEq_symm hQC) (matEq_refl PV₀ m m))
        (matSub_add_cancel (Γ := Γ) (matAdd Q C m m) PV₀ m m))
  have hMulSplit : Γ ⊢[PRAAx] matEq (matMul Q₀ A m m m) (matAdd (matMul Q A m m m) (matMul C A m m m) m m) m m :=
    matEq_trans (matMul_congr_left A m m m hQ0Split) (matMul_add_left (Γ := Γ) Q C A m m m)
  have hTrEq : Γ ⊢[PRAAx] matTrace (matMul Q₀ A m m m) m ≐
      add (matTrace (matMul Q A m m m) m) (matTrace (matMul C A m m m) m) :=
    (matTrace_congr_matEq hMulSplit).eqTrans (matTrace_add (matMul Q A m m m) (matMul C A m m m) m)
  have hREq := RationalDivision.rationalEq_of_eq hTrEq
  have hSubEq := rationalEq_sub_of_add_eq _ _ _ hREq
  exact .andI hREq hSubEq

/-- Residual Hilbert-Schmidt energy contraction across one column-block absorption step:
for any `G₂`-orthogonal projector `D` absorbed by `C`, `tr(Q A) ≤ tr(Q₀ A) - tr(D A)`. -/
theorem absorbCols_residual_energy_le (G₁ G₂ P₀ V₀ W D M m r₀ k : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G₂ V₀ m r₀) r₀)
    (hD : Γ ⊢[PRAAx] orthProjector G₂ D m)
    (hAbs : Γ ⊢[PRAAx] matEq (matMul (kernelCompProj G₂ V₀ W m r₀ k) D m m m) D m m) :
    let V := absorbBasis G₂ V₀ W m r₀ k
    let r := absorbRank G₂ V₀ W m r₀ k
    let Q₀ := metricComplementProjector G₂ V₀ m r₀
    let Q := metricComplementProjector G₂ V m r
    let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul Q A m m m) m)
      (subtract (matTrace (matMul Q₀ A m m m) m) (matTrace (matMul D A m m m) m)) := by
  intro V r Q₀ Q A
  have hKC := absorbCols_kernel_complement G₂ V₀ W m r₀ k hG₂sym hG₂pos hPos0
  have hCorth := hKC.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hSplit := (absorbCols_energy_split G₁ G₂ P₀ V₀ W M m r₀ k hG₂sym hG₂pos hPos0).andE₁
  have hCon := matrix_greedy_energy_contraction G₁ G₂ P₀ (kernelCompProj G₂ V₀ W m r₀ k) D M m
    hG₁sym hG₁pos hG₂sym hG₂pos hCorth hD hAbs
  exact rationalLE_sub_of_add_eq _ _ _ _ hSplit hCon

/-- Rank-1 vector specialization of residual energy contraction:
if `⟨u, u⟩_{G₂} > 0` and `C u = u`, then `tr(Q A) ≤ tr(Q₀ A) - ⟨u, A u⟩_{G₂} / ⟨u, u⟩_{G₂}`. -/
theorem absorbCols_residual_energy_le_vec (G₁ G₂ P₀ V₀ W u M m r₀ k : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G₂ V₀ m r₀) r₀)
    (huPos : Γ ⊢[PRAAx] positive (quadForm G₂ u m))
    (hAbsU : Γ ⊢[PRAAx] matEq (matMul (kernelCompProj G₂ V₀ W m r₀ k) u m m one) u m one) :
    let V := absorbBasis G₂ V₀ W m r₀ k
    let r := absorbRank G₂ V₀ W m r₀ k
    let Q₀ := metricComplementProjector G₂ V₀ m r₀
    let Q := metricComplementProjector G₂ V m r
    let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul Q A m m m) m)
      (subtract (matTrace (matMul Q₀ A m m m) m)
        (divide (bilinearForm G₂ u (matMul A u m m one) m) (quadForm G₂ u m))) := by
  intro V r Q₀ Q A
  let D := metricProjector G₂ u m one
  let C := kernelCompProj G₂ V₀ W m r₀ k
  have huNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G₂ u m one) one) :=
    (positive_metricGram_1x1 hG₂sym huPos).andE₂
  have hD : Γ ⊢[PRAAx] orthProjector G₂ D m := orthProjector_metricProjector G₂ u m one hG₂sym huNZ
  have hAbsD : Γ ⊢[PRAAx] matEq (matMul C D m m m) D m m := by
    let Tu := matMul (ratInv (metricGram G₂ u m one) one)
      (matMul (transpose u m one) G₂ one m m) one one m
    have hDexp := metricProjector_eq_explicit (Γ := Γ) G₂ u m one
    exact matEq_trans (matMul_congr_right C m m m hDexp)
      (matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) C u Tu m m one m))
        (matEq_trans (matMul_congr_left Tu m one m hAbsU) (matEq_symm hDexp)))
  have hLeD := absorbCols_residual_energy_le G₁ G₂ P₀ V₀ W D M m r₀ k
    hG₁sym hG₁pos hG₂sym hG₂pos hPos0 hD hAbsD
  have hTrD := rankOne_projector_trace_eq G₂ u A m hG₂sym huPos
  exact rationalLE_of_rationalEq_right
    (RationalDivision.rationalEq_subtract_congr (rationalEq_refl _) hTrD) hLeD

/-! ## Section 4: Full-Rank Auxiliary Basis Completion and Two-Cohort Gram Determinant Bound -/

/-- Full-rank auxiliary basis completion obtained by absorbing `identityMat m` into `V₀` (`m × r₀`). -/
def completeBasis (G V₀ m r₀ : PTm n) : PTm n :=
  absorbBasis G V₀ (identityMat m) m r₀ m

/-- Output column rank of `completeBasis G V₀ m r₀` (proved equal to `m`). -/
def completeBasisRank (G V₀ m r₀ : PTm n) : PTm n :=
  absorbRank G V₀ (identityMat m) m r₀ m

/-- Number of standard basis columns absorbed during completion (`m - r₀`). -/
def completeBasisGain (G V₀ m r₀ : PTm n) : PTm n :=
  absorbGain G V₀ (identityMat m) m r₀ m

/-- Index table recording which columns of `identityMat m` form the second cohort. -/
def completeBasisIdx (G V₀ m r₀ : PTm n) : PTm n :=
  absorbIdx G V₀ (identityMat m) m r₀ m

ipra_subst completeBasis [subst_absorbBasis, subst_identityMat]
ipra_subst completeBasisRank [subst_absorbRank, subst_identityMat]
ipra_subst completeBasisGain [subst_absorbGain, subst_identityMat]
ipra_subst completeBasisIdx [subst_absorbIdx, subst_identityMat]

/-- Column `j < m` of `identityMat m` agrees with the `j`-th standard basis vector `stdBasisVec m j`. -/
theorem colVec_identityMat_eq_stdBasisVec (m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (colVec (identityMat m) m j) (stdBasisVec m j) m one := by
  refine matEq_intro _ _ m one ?_
  let m₂ := Syn.shift (Syn.shift m)
  let j₂ := Syn.shift (Syn.shift j)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c one :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r m₂ := Prf.hyp1
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := lt_one_eq_zero Prf.hyp0
  have hj₂ : Δ ⊢[PRAAx] lt j₂ m₂ := by
    simpa only [Δ, List.map_map] using (Order.shift_lt (Order.shift_lt hj)).wk.wk
  have hL : Δ ⊢[PRAAx] cell (colVec (identityMat m₂) m₂ j₂) r c ≐
      condVal (isEq r j₂) scalarOne scalarZero :=
    (cell_congr (.eqRefl _) (.eqRefl r) hc0).eqTrans
      ((colVec_at (identityMat m₂) m₂ j₂ r hr).eqTrans (identityMat_at m₂ r j₂ hr hj₂))
  have hR : Δ ⊢[PRAAx] cell (stdBasisVec m₂ j₂) r c ≐
      condVal (isEq r j₂) scalarOne scalarZero :=
    (cell_congr (.eqRefl _) (.eqRefl r) hc0).eqTrans (stdBasisVec_at m₂ j₂ r hr)
  simpa only [Δ, m₂, j₂, r, c, Syn.shift, one, PTm.subst_succ, PTm.subst_zero,
    subst_colVec, subst_identityMat, subst_stdBasisVec] using rationalEq_of_eq (hL.eqTrans hR.eqSymm)

private theorem colVec_eq_subMat_colVec {B V₀ m r₀ i : PTm n}
    (hSub : Γ ⊢[PRAAx] matEq (subMat B zero zero m r₀) V₀ m r₀)
    (hi : Γ ⊢[PRAAx] lt i r₀) :
    Γ ⊢[PRAAx] matEq (colVec B m i) (colVec V₀ m i) m one := by
  refine matEq_intro _ _ m one ?_
  let B₂ := Syn.shift (Syn.shift B)
  let V₀₂ := Syn.shift (Syn.shift V₀)
  let m₂ := Syn.shift (Syn.shift m)
  let r₀₂ := Syn.shift (Syn.shift r₀)
  let i₂ := Syn.shift (Syn.shift i)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c one :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r m₂ := Prf.hyp1
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := lt_one_eq_zero Prf.hyp0
  have hi₂ : Δ ⊢[PRAAx] lt i₂ r₀₂ := by
    simpa only [Δ, List.map_map] using (Order.shift_lt (Order.shift_lt hi)).wk.wk
  have hSub₂ : Δ ⊢[PRAAx] matEq (subMat B₂ zero zero m₂ r₀₂) V₀₂ m₂ r₀₂ := by
    simpa only [Δ, B₂, V₀₂, m₂, r₀₂, List.map_map, Fm.shift, Syn.shift, one, PTm.subst_succ,
      PTm.subst_zero, subst_matEq, subst_subMat] using hSub.shift.shift.wk.wk
  have hAt : Δ ⊢[PRAAx] rationalEq (cell (subMat B₂ zero zero m₂ r₀₂) r i₂) (cell V₀₂ r i₂) :=
    matEq_at hSub₂ hr hi₂
  have hSubAt : Δ ⊢[PRAAx] cell (subMat B₂ zero zero m₂ r₀₂) r i₂ ≐ cell B₂ r i₂ :=
    subMat_zero_at B₂ m₂ r₀₂ r i₂ hr hi₂
  have hCell : Δ ⊢[PRAAx] rationalEq (cell B₂ r i₂) (cell V₀₂ r i₂) :=
    rationalEq_trans (rationalEq_of_eq hSubAt.eqSymm) hAt
  have hColB : Δ ⊢[PRAAx] cell (colVec B₂ m₂ i₂) r c ≐ cell B₂ r i₂ :=
    (cell_congr (.eqRefl _) (.eqRefl r) hc0).eqTrans (colVec_at B₂ m₂ i₂ r hr)
  have hColV : Δ ⊢[PRAAx] cell (colVec V₀₂ m₂ i₂) r c ≐ cell V₀₂ r i₂ :=
    (cell_congr (.eqRefl _) (.eqRefl r) hc0).eqTrans (colVec_at V₀₂ m₂ i₂ r hr)
  simpa only [Δ, B₂, V₀₂, m₂, i₂, r, c, Syn.shift, one, PTm.subst_succ, PTm.subst_zero,
    subst_colVec] using
    rationalEq_trans (rationalEq_of_eq hColB) (rationalEq_trans hCell (rationalEq_of_eq hColV.eqSymm))

/-- The `(i, i)` diagonal entry of `metricGram G V m r` equals `quadForm G (colVec V m i) m`. -/
theorem metricGram_diag_eq_quadForm (G V m r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] rationalEq (cell (metricGram G V m r) i i) (quadForm G (colVec V m i) m) := by
  let u := colVec V m i
  let T := matMul (transpose V m r) G r m m
  have hi1 : Γ ⊢[PRAAx] le (i + one) r :=
    le_congr (add_one_eq_succ i).eqSymm (.eqRefl r) hi
  have hTr : Γ ⊢[PRAAx] matEq (transpose u m one) (subMat (transpose V m r) i zero one m) one m := by
    refine matEq_intro _ _ one m ?_
    let V₂ := Syn.shift (Syn.shift V)
    let m₂ := Syn.shift (Syn.shift m)
    let r₂ := Syn.shift (Syn.shift r)
    let i₂ := Syn.shift (Syn.shift i)
    let a : PTm (n + 2) := var 1
    let k : PTm (n + 2) := var 0
    let Δ := lt k m₂ :: lt a one :: Γ.map (Fm.shift ∘ Fm.shift)
    have ha0 : Δ ⊢[PRAAx] a ≐ zero := lt_one_eq_zero Prf.hyp1
    have hk : Δ ⊢[PRAAx] lt k m₂ := Prf.hyp0
    have hi₂ : Δ ⊢[PRAAx] lt i₂ r₂ := by
      simpa only [Δ, List.map_map] using (Order.shift_lt (Order.shift_lt hi)).wk.wk
    have hL : Δ ⊢[PRAAx] cell (transpose (colVec V₂ m₂ i₂) m₂ one) a k ≐ cell V₂ k i₂ := by
      have t1 : Δ ⊢[PRAAx] cell (transpose (colVec V₂ m₂ i₂) m₂ one) a k ≐
          cell (colVec V₂ m₂ i₂) k zero :=
        (cell_congr (.eqRefl _) ha0 (.eqRefl k)).eqTrans
          (transpose_lookup (colVec V₂ m₂ i₂) m₂ one zero k zero_lt_one hk)
      exact t1.eqTrans (colVec_at V₂ m₂ i₂ k hk)
    have hR : Δ ⊢[PRAAx] cell (subMat (transpose V₂ m₂ r₂) i₂ zero one m₂) a k ≐ cell V₂ k i₂ := by
      have r1 : Δ ⊢[PRAAx] cell (subMat (transpose V₂ m₂ r₂) i₂ zero one m₂) a k ≐
          cell (transpose V₂ m₂ r₂) i₂ k :=
        (cell_congr (.eqRefl _) ha0 (.eqRefl k)).eqTrans
          ((subMat_at (transpose V₂ m₂ r₂) i₂ zero one m₂ zero k zero_lt_one hk).eqTrans
            (cell_congr (.eqRefl _) (add_zero i₂) (zero_add k)))
      exact r1.eqTrans (transpose_lookup V₂ m₂ r₂ i₂ k hi₂ hk)
    simpa only [Δ, u, V₂, m₂, r₂, i₂, a, k, Syn.shift, one, PTm.subst_succ, PTm.subst_zero,
      subst_transpose, subst_colVec, subst_subMat] using rationalEq_of_eq (hL.eqTrans hR.eqSymm)
  have s1 := matMul_congr_left G one m m hTr
  have s2 := matMul_subMat_rows (Γ := Γ) (transpose V m r) G i one r m m hi1
  have s12 : Γ ⊢[PRAAx] matEq (matMul (transpose u m one) G one m m) (subMat T i zero one m) one m :=
    matEq_trans s1 s2
  have q1 := matMul_congr_left u one m one s12
  have q2 := matMul_subMat_rows (Γ := Γ) T (subMat V zero i m one) i one r m one hi1
  have q3 := matEq_subMat (le_congr (.eqRefl (i + one)) (.eqRefl r) hi1)
    (le_congr (zero_add one).eqSymm (.eqRefl one) (le_refl one))
    (matMul_subMat_cols (Γ := Γ) T V r m i one r hi1)
  have hQeq := matEq_at (matEq_trans q1 (matEq_trans q2 q3)) zero_lt_one zero_lt_one
  have hOut : Γ ⊢[PRAAx]
      cell (subMat (subMat (metricGram G V m r) zero i r one) i zero one one) zero zero ≐
      cell (subMat (metricGram G V m r) zero i r one) i zero :=
    (subMat_at (subMat (metricGram G V m r) zero i r one) i zero one one zero zero
      zero_lt_one zero_lt_one).eqTrans (cell_congr (.eqRefl _) (add_zero i) (zero_add zero))
  have hIn : Γ ⊢[PRAAx] cell (subMat (metricGram G V m r) zero i r one) i zero ≐
      cell (metricGram G V m r) i i :=
    (subMat_at (metricGram G V m r) zero i r one i zero hi zero_lt_one).eqTrans
      (cell_congr (.eqRefl _) (zero_add i) (add_zero i))
  have hRHS := rationalEq_trans hQeq (rationalEq_of_eq (hOut.eqTrans hIn))
  exact rationalEq_symm hRHS

/-- Absorbing `identityMat m` into `V₀` (`m × r₀`) reaches exact rank `m` and preserves
positive-pivots Gram conditioning. -/
theorem completeBasis_rank_eq_m (G V₀ m r₀ : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    let B := completeBasis G V₀ m r₀
    let r := completeBasisRank G V₀ m r₀
    let gain := completeBasisGain G V₀ m r₀
    let idx := completeBasisIdx G V₀ m r₀
    Γ ⊢[PRAAx] (r ≐ m) ⋏ (m ≐ r₀ + gain) ⋏
      positivePivots (metricGram G B m m) m ⋏
      matEq (subMat B zero zero m r₀) V₀ m r₀ ⋏
      absorbIdxMatch B (identityMat m) m r₀ idx gain m := by
  intro B r gain idx
  have hKC := absorbCols_kernel_complement G V₀ (identityMat m) m r₀ m hGsym hGpos hPos0
  have hPosV := hKC.andE₁
  have hR := hKC.andE₂.andE₂.andE₁
  have hSub := hKC.andE₂.andE₂.andE₂.andE₁
  have hPW := hKC.andE₂.andE₂.andE₂.andE₂.andE₁
  have hIdx := hKC.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hFull := subMat_full (Γ := Γ) (identityMat m) m m
  have hIdR := matMul_id_right (Γ := Γ) (metricProjector G B m r) m m
  have hL := matMul_congr_right (metricProjector G B m r) m m m hFull
  have hPVeqId : Γ ⊢[PRAAx] matEq (metricProjector G B m r) (identityMat m) m m :=
    matEq_trans (matEq_symm hIdR) (matEq_trans (matEq_symm hL) (matEq_trans hPW hFull))
  have hVnz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G B m r) r) :=
    symmetric_positive_nonzero (metricGram G B m r) r (metricGram_symmetric G B m r hGsym) hPosV
  have hTrPV := metricProjector_trace G B m r hVnz
  have hTrId := matTrace_id (Γ := Γ) m
  have hTrEq := matTrace_congr_matEq hPVeqId
  have hRm : Γ ⊢[PRAAx] r ≐ m :=
    natCode_inj (rationalEq_trans (rationalEq_of_eq hTrPV.eqSymm)
      (rationalEq_trans (rationalEq_of_eq hTrEq) (rationalEq_of_eq hTrId)))
  have hM : Γ ⊢[PRAAx] m ≐ r₀ + gain := hRm.eqSymm.eqTrans hR
  have hGramEq : Γ ⊢[PRAAx] metricGram G B m r ≐ metricGram G B m m := by
    ipra_congr (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl G, .eqRefl B, .eqRefl m, hRm] using [subst_metricGram]
  have hPosBm : Γ ⊢[PRAAx] positivePivots (metricGram G B m m) m :=
    positivePivots_congr hGramEq hRm hPosV
  exact .andI hRm (.andI hM (.andI hPosBm (.andI hSub hIdx)))

/-- The Gram matrix of `completeBasis G V₀ m r₀` has positive Schur pivots. -/
theorem completeBasis_gram_positivePivots (G V₀ m r₀ : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    Γ ⊢[PRAAx] positivePivots (gramMatrix G (completeBasis G V₀ m r₀) m) m :=
  positivePivots_congr_matEq
    (matEq_symm (matEq_gramMatrix_metricGram G (completeBasis G V₀ m r₀) m))
    (completeBasis_rank_eq_m G V₀ m r₀ hGsym hGpos hPos0).andE₂.andE₂.andE₁

/-- The completed auxiliary basis `completeBasis G V₀ m r₀` has nonzero determinant. -/
theorem completeBasis_nonzero_det (G V₀ m r₀ : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    Γ ⊢[PRAAx] nonzero (determinant (completeBasis G V₀ m r₀) m) := by
  let B := completeBasis G V₀ m r₀
  have hPosBm := (completeBasis_rank_eq_m G V₀ m r₀ hGsym hGpos hPos0).andE₂.andE₂.andE₁
  have hMetNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G B m m) m) :=
    symmetric_positive_nonzero (metricGram G B m m) m (metricGram_symmetric G B m m hGsym) hPosBm
  have hDetGram : Γ ⊢[PRAAx] rationalEq
      (RationalDeterminantGramFloor.gramProduct G B m)
      (determinant (metricGram G B m m) m) :=
    rationalEq_trans
      (rationalEq_symm (RationalDeterminantGramMatrix.determinant_gram G B m))
      (determinant_congr_matEq _ _ m (matEq_gramMatrix_metricGram G B m))
  have hProdNZ : Γ ⊢[PRAAx] nonzero (RationalDeterminantGramFloor.gramProduct G B m) :=
    RationalPrimeValuationOrder.nonzero_of_rationalEq hMetNZ hDetGram
  unfold RationalDeterminantGramFloor.gramProduct at hProdNZ
  have hSqNZ := ((nonzero_multiply_iff (determinant G m)
    (multiply (determinant B m) (determinant B m))).iffMp hProdNZ).andE₂
  exact ((nonzero_multiply_iff (determinant B m) (determinant B m)).iffMp hSqNZ).andE₁

/-- Packed two-cohort parameters `(r₀, ((a₁, d₁), (a₂, d₂)))` for `GramLogBound` column bounds. -/
def twoCohortParam (r₀ a₁ d₁ a₂ d₂ : PTm n) : PTm n :=
  pairT r₀ (pairT (pairT a₁ d₁) (pairT a₂ d₂))

ipra_subst twoCohortParam [subst_pairT]

/-- Numerator body `i < r₀ ↦ a₁`, `r₀ ≤ i ↦ a₂` relative to `y = twoCohortParam r₀ a₁ d₁ a₂ d₂`. -/
def twoCohortNumBody : PTm 2 :=
  condVal (isLt (var 0) (fstT (var 1))) (fstT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1))))

/-- Denominator body `i < r₀ ↦ d₁`, `r₀ ≤ i ↦ d₂` relative to `y = twoCohortParam r₀ a₁ d₁ a₂ d₂`. -/
def twoCohortDenBody : PTm 2 :=
  condVal (isLt (var 0) (fstT (var 1))) (sndT (fstT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))

private theorem subst_ratio {k n : ℕ} (σ : Fin n → PTm k) (A B : PTm n) :
    Syn.subst σ (RationalGramBound.ratio A B) =
      RationalGramBound.ratio (Syn.subst σ A) (Syn.subst σ B) := by
  unfold RationalGramBound.ratio
  rw [RationalIntegerNormalization.subst_normalize]
  simp only [ZT.subst, ZT.ofNat, PTm.subst_zero]

private theorem subst_pw {k n : ℕ} (σ : Fin n → PTm k) (a e : PTm n) :
    Syn.subst σ (pw a e) = pw (Syn.subst σ a) (Syn.subst σ e) := by
  simp only [pw, subst_ap2]

private theorem inst2_ratioBody (a d : PTm 2) (i y : PTm n) :
    inst2 (RationalGramColumnBound.ratioBody a d) i y =
      RationalGramBound.ratio (inst2 a i y) (inst2 d i y) := by
  unfold RationalGramColumnBound.ratioBody RationalGramBound.ratio
  rw [inst2, RationalIntegerNormalization.subst_normalize]
  simp only [ZT.ofNat, ZT.subst, subst_inst2, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem ratio_congr {A A' B B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] RationalGramBound.ratio A B ≐ RationalGramBound.ratio A' B' := by
  ipra_congr (RationalGramBound.ratio (var 0) (var 1) : PTm 2)
    with [hA, hB] using [subst_ratio]

private theorem twoCohortNumBody_at (i r₀ a₁ d₁ a₂ d₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 twoCohortNumBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐
      condVal (isLt i r₀) a₁ a₂ := by
  let y := twoCohortParam r₀ a₁ d₁ a₂ d₂
  have hSimp : inst2 twoCohortNumBody i y =
      condVal (isLt i (fstT y)) (fstT (fstT (sndT y))) (fstT (sndT (sndT y))) := by
    simp only [twoCohortNumBody, inst2, subst_condVal, subst_isLt, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hSimp]
  have hR0 : Γ ⊢[PRAAx] fstT y ≐ r₀ := fst_pair r₀ _
  have hA1 : Γ ⊢[PRAAx] fstT (fstT (sndT y)) ≐ a₁ :=
    (congrFst (congrFst (snd_pair r₀ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair a₁ d₁))
  have hA2 : Γ ⊢[PRAAx] fstT (sndT (sndT y)) ≐ a₂ :=
    (congrFst (congrSnd (snd_pair r₀ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair a₂ d₂))
  exact condVal_congr (isLt_congr (.eqRefl i) hR0) hA1 hA2

private theorem twoCohortDenBody_at (i r₀ a₁ d₁ a₂ d₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 twoCohortDenBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐
      condVal (isLt i r₀) d₁ d₂ := by
  let y := twoCohortParam r₀ a₁ d₁ a₂ d₂
  have hSimp : inst2 twoCohortDenBody i y =
      condVal (isLt i (fstT y)) (sndT (fstT (sndT y))) (sndT (sndT (sndT y))) := by
    simp only [twoCohortDenBody, inst2, subst_condVal, subst_isLt, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hSimp]
  have hR0 : Γ ⊢[PRAAx] fstT y ≐ r₀ := fst_pair r₀ _
  have hD1 : Γ ⊢[PRAAx] sndT (fstT (sndT y)) ≐ d₁ :=
    (congrSnd (congrFst (snd_pair r₀ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair a₁ d₁))
  have hD2 : Γ ⊢[PRAAx] sndT (sndT (sndT y)) ≐ d₂ :=
    (congrSnd (congrSnd (snd_pair r₀ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair a₂ d₂))
  exact condVal_congr (isLt_congr (.eqRefl i) hR0) hD1 hD2

private theorem twoCohortNumBody_lt {i r₀ a₁ d₁ a₂ d₂ : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r₀) :
    Γ ⊢[PRAAx] inst2 twoCohortNumBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐ a₁ :=
  (twoCohortNumBody_at i r₀ a₁ d₁ a₂ d₂).eqTrans (condVal_one (isLt_of_lt hi))

private theorem twoCohortNumBody_ge {i r₀ a₁ d₁ a₂ d₂ : PTm n}
    (hi : Γ ⊢[PRAAx] le r₀ i) :
    Γ ⊢[PRAAx] inst2 twoCohortNumBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐ a₂ :=
  (twoCohortNumBody_at i r₀ a₁ d₁ a₂ d₂).eqTrans (condVal_zero (isLt_of_le hi))

private theorem twoCohortDenBody_lt {i r₀ a₁ d₁ a₂ d₂ : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r₀) :
    Γ ⊢[PRAAx] inst2 twoCohortDenBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐ d₁ :=
  (twoCohortDenBody_at i r₀ a₁ d₁ a₂ d₂).eqTrans (condVal_one (isLt_of_lt hi))

private theorem twoCohortDenBody_ge {i r₀ a₁ d₁ a₂ d₂ : PTm n}
    (hi : Γ ⊢[PRAAx] le r₀ i) :
    Γ ⊢[PRAAx] inst2 twoCohortDenBody i (twoCohortParam r₀ a₁ d₁ a₂ d₂) ≐ d₂ :=
  (twoCohortDenBody_at i r₀ a₁ d₁ a₂ d₂).eqTrans (condVal_zero (isLt_of_le hi))

/-- Splitting a finite product `∏_{i < r₀ + g} f(i, y)` into two constant-value cohorts `v₁^{r₀} * v₂^g`. -/
theorem natProd_split_const (f : PTm 2) (r₀ g v₁ v₂ y : PTm n)
    (h1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₀) ⟶
      inst2 f (var 0) (Syn.shift y) ≐ Syn.shift v₁))
    (h2 : Γ ⊢[PRAAx] .all (le (Syn.shift r₀) (var 0) ⟶
      inst2 f (var 0) (Syn.shift y) ≐ Syn.shift v₂)) :
    Γ ⊢[PRAAx] RationalGramColumnBound.natProd f (r₀ + g) y ≐ pw v₁ r₀ * pw v₂ g := by
  let r₀₁ := Syn.shift r₀
  let v₁₁ := Syn.shift v₁
  let v₂₁ := Syn.shift v₂
  let y₁ := Syn.shift y
  let prefB : BFm (n + 1) :=
    .imp (.le (var 0) r₀₁) (.eq (RationalGramColumnBound.natProd f (var 0) y₁) (pw v₁₁ (var 0)))
  let prefFm : Fm PTm (n + 1) :=
    le (var 0) r₀₁ ⟶ RationalGramColumnBound.natProd f (var 0) y₁ ≐ pw v₁₁ (var 0)
  have hPrefForm : formula prefB = prefFm := rfl
  have hPrefAll : Γ ⊢[PRAAx] .all prefFm := by
    refine induction_of_formula (P := prefFm) prefB hPrefForm ?_ ?_
    · dsimp only [prefFm, r₀₁, v₁₁, y₁]
      ipra_ind_simp [RationalGramColumnBound.subst_natProd, subst_pw, subst_le, subst_inst_shift]
      refine .impI ?_
      exact (prod_zero f y).eqTrans (pw_zero v₁).eqSymm
    · dsimp only [prefFm, r₀₁, v₁₁, y₁]
      ipra_ind_simp [RationalGramColumnBound.subst_natProd, subst_pw, subst_le, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := le (succ t) r₀₁ :: prefFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t r₀₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] RationalGramColumnBound.natProd f t y₁ ≐ pw v₁₁ t :=
        Prf.hyp1.impE (le_of_lt ht)
      have hf : Δ ⊢[PRAAx] inst2 f t y₁ ≐ v₁₁ :=
        ((h1.allOpen.wk (ψ := prefFm)).wk (ψ := le (succ t) r₀₁)).impE ht
      have hStep := prod_succ (Γ := Δ) f t y₁
      change Δ ⊢[PRAAx] RationalGramColumnBound.natProd f (succ t) y₁ ≐
          RationalGramColumnBound.natProd f t y₁ * inst2 f t y₁ at hStep
      exact hStep.eqTrans ((congrMul ih hf).eqTrans (pw_succ v₁₁ t).eqSymm)
  have hPref : Γ ⊢[PRAAx] RationalGramColumnBound.natProd f r₀ y ≐ pw v₁ r₀ := by
    have h := hPrefAll.allE r₀
    dsimp only [prefFm, r₀₁, v₁₁, y₁] at h
    simp only [Fm.subst_imp, subst_le, Fm.subst_eq, RationalGramColumnBound.subst_natProd,
      subst_pw, Syn.subst_var, Syn.inst_zero, subst_inst_shift] at h
    exact h.impE (le_refl r₀)
  let suffB : BFm (n + 1) :=
    .eq (RationalGramColumnBound.natProd f (r₀₁ + var 0) y₁) (pw v₁₁ r₀₁ * pw v₂₁ (var 0))
  let suffFm : Fm PTm (n + 1) :=
    RationalGramColumnBound.natProd f (r₀₁ + var 0) y₁ ≐ pw v₁₁ r₀₁ * pw v₂₁ (var 0)
  have hSuffForm : formula suffB = suffFm := rfl
  have hSuffAll : Γ ⊢[PRAAx] .all suffFm := by
    refine induction_of_formula (P := suffFm) suffB hSuffForm ?_ ?_
    · dsimp only [suffFm, r₀₁, v₁₁, v₂₁, y₁]
      ipra_ind_simp [RationalGramColumnBound.subst_natProd, subst_pw, PTm.subst_add,
        PTm.subst_mul, subst_inst_shift]
      have hL : Γ ⊢[PRAAx] RationalGramColumnBound.natProd f (r₀ + zero) y ≐ pw v₁ r₀ := by
        have hc : Γ ⊢[PRAAx] RationalGramColumnBound.natProd f (r₀ + zero) y ≐
            RationalGramColumnBound.natProd f r₀ y := by
          ipra_congr (RationalGramColumnBound.natProd f (var 0) (var 1) : PTm 2)
            with [add_zero r₀, .eqRefl y] using [RationalGramColumnBound.subst_natProd]
        exact hc.eqTrans hPref
      have hR : Γ ⊢[PRAAx] pw v₁ r₀ * pw v₂ zero ≐ pw v₁ r₀ :=
        (congrMul (.eqRefl _) (pw_zero v₂)).eqTrans (Common.mul_one_right (pw v₁ r₀))
      exact hL.eqTrans hR.eqSymm
    · dsimp only [suffFm, r₀₁, v₁₁, v₂₁, y₁]
      ipra_ind_simp [RationalGramColumnBound.subst_natProd, subst_pw, PTm.subst_add,
        PTm.subst_mul, subst_repl_shift]
      let t : PTm (n + 1) := var 0
      let Δ := suffFm :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] RationalGramColumnBound.natProd f (r₀₁ + t) y₁ ≐ pw v₁₁ r₀₁ * pw v₂₁ t :=
        Prf.hyp0
      have hSucc : Δ ⊢[PRAAx] RationalGramColumnBound.natProd f (r₀₁ + succ t) y₁ ≐
          RationalGramColumnBound.natProd f (succ (r₀₁ + t)) y₁ := by
        ipra_congr (RationalGramColumnBound.natProd f (var 0) (var 1) : PTm 2)
          with [add_succ r₀₁ t, .eqRefl y₁] using [RationalGramColumnBound.subst_natProd]
      have hProd := prod_succ (Γ := Δ) f (r₀₁ + t) y₁
      change Δ ⊢[PRAAx] RationalGramColumnBound.natProd f (succ (r₀₁ + t)) y₁ ≐
          RationalGramColumnBound.natProd f (r₀₁ + t) y₁ * inst2 f (r₀₁ + t) y₁ at hProd
      have hf : Δ ⊢[PRAAx] inst2 f (r₀₁ + t) y₁ ≐ v₂₁ := by
        have h2s : Δ ⊢[PRAAx] .all (le (Syn.shift r₀₁) (var 0) ⟶
            inst2 f (var 0) (Syn.shift y₁) ≐ Syn.shift v₂₁) := by
          simpa only [r₀₁, v₂₁, y₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_le, Fm.subst_eq,
            subst_inst2, Syn.subst_shift, Syn.up_zero, Syn.up_succ, Syn.shift, Syn.subst_subst,
            Syn.subst_var] using h2.shift.wk (ψ := suffFm)
        have hInst := h2s.allE (r₀₁ + t)
        simp only [Fm.subst_imp, subst_le, Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero,
          subst_inst_shift] at hInst
        exact hInst.impE (le_add_right r₀₁ t)
      have hPow : Δ ⊢[PRAAx] pw v₁₁ r₀₁ * pw v₂₁ (succ t) ≐ (pw v₁₁ r₀₁ * pw v₂₁ t) * v₂₁ :=
        (congrMul (.eqRefl _) (pw_succ v₂₁ t)).eqTrans (mul_assoc (pw v₁₁ r₀₁) (pw v₂₁ t) v₂₁).eqSymm
      exact hSucc.eqTrans (hProd.eqTrans ((congrMul ih hf).eqTrans hPow.eqSymm))
  have hOut := hSuffAll.allE g
  dsimp only [suffFm, r₀₁, v₁₁, v₂₁, y₁] at hOut
  simp only [Fm.subst_eq, RationalGramColumnBound.subst_natProd, subst_pw, PTm.subst_add,
    PTm.subst_mul, Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hOut
  exact hOut

/-- Two-cohort diagonal entry bounds for `gramMatrix G (completeBasis G V₀ m r₀) m`. -/
theorem completeBasis_diag_caps_two_cohort (G V₀ m r₀ a₁ d₁ a₂ d₂ : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀)
    (hV₀Cap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₀) ⟶
      rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift V₀) (Syn.shift m) (var 0)) (Syn.shift m))
        (Syn.shift (RationalGramBound.ratio a₁ d₁))))
    (hGCap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (cell (Syn.shift G) (var 0) (var 0))
        (Syn.shift (RationalGramBound.ratio a₂ d₂)))) :
    Γ ⊢[PRAAx] RationalPositiveDefiniteHadamard.gramDiagonalCaps
      (RationalGramColumnBound.ratioBody twoCohortNumBody twoCohortDenBody)
      (gramMatrix G (completeBasis G V₀ m r₀) m) m
      (twoCohortParam r₀ a₁ d₁ a₂ d₂) := by
  unfold RationalPositiveDefiniteHadamard.gramDiagonalCaps
  refine .allI (.impI ?_)
  let G₁ := Syn.shift G
  let V₀₁ := Syn.shift V₀
  let m₁ := Syn.shift m
  let r₀₁ := Syn.shift r₀
  let a₁₁ := Syn.shift a₁
  let d₁₁ := Syn.shift d₁
  let a₂₁ := Syn.shift a₂
  let d₂₁ := Syn.shift d₂
  let B₁ := completeBasis G₁ V₀₁ m₁ r₀₁
  let gain₁ := completeBasisGain G₁ V₀₁ m₁ r₀₁
  let idx₁ := completeBasisIdx G₁ V₀₁ m₁ r₀₁
  let y₁ := twoCohortParam r₀₁ a₁₁ d₁₁ a₂₁ d₂₁
  let i : PTm (n + 1) := var 0
  let Δ := lt i m₁ :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m₁ := Prf.hyp0
  have hShiftSym : Syn.shift (gramMatrix G (completeBasis G V₀ m r₀) m) = gramMatrix G₁ B₁ m₁ := by
    dsimp only [G₁, V₀₁, m₁, r₀₁, B₁]
    simp only [Syn.shift, subst_gramMatrix, subst_completeBasis]
  have hShiftParam : Syn.shift (twoCohortParam r₀ a₁ d₁ a₂ d₂) = y₁ := by
    dsimp only [r₀₁, a₁₁, d₁₁, a₂₁, d₂₁, y₁]
    simp only [Syn.shift, subst_twoCohortParam]
  rw [hShiftSym, hShiftParam, inst2_ratioBody]
  have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
    simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hGsym.shift.wk
  have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
    simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hGpos.shift.wk
  have hPos0₁ : Δ ⊢[PRAAx] positivePivots (metricGram G₁ V₀₁ m₁ r₀₁) r₀₁ := by
    simpa only [Δ, G₁, V₀₁, m₁, r₀₁, Fm.shift, Syn.shift, subst_positivePivots,
      subst_metricGram] using hPos0.shift.wk
  have hRK := completeBasis_rank_eq_m G₁ V₀₁ m₁ r₀₁ hGsym₁ hGpos₁ hPos0₁
  have hM : Δ ⊢[PRAAx] m₁ ≐ r₀₁ + gain₁ := hRK.andE₂.andE₁
  have hSub : Δ ⊢[PRAAx] matEq (subMat B₁ zero zero m₁ r₀₁) V₀₁ m₁ r₀₁ := hRK.andE₂.andE₂.andE₂.andE₁
  have hIdx : Δ ⊢[PRAAx] absorbIdxMatch B₁ (identityMat m₁) m₁ r₀₁ idx₁ gain₁ m₁ :=
    hRK.andE₂.andE₂.andE₂.andE₂
  have hDiagEq : Δ ⊢[PRAAx] rationalEq (cell (gramMatrix G₁ B₁ m₁) i i) (quadForm G₁ (colVec B₁ m₁ i) m₁) :=
    rationalEq_trans (matEq_at (matEq_gramMatrix_metricGram G₁ B₁ m₁) hi hi)
      (metricGram_diag_eq_quadForm G₁ B₁ m₁ m₁ i hi)
  refine .orE (lt_or_le i r₀₁) ?_ ?_
  · let Δ₁ := lt i r₀₁ :: Δ
    have hiR₀ : Δ₁ ⊢[PRAAx] lt i r₀₁ := Prf.hyp0
    have hColEq : Δ₁ ⊢[PRAAx] matEq (colVec B₁ m₁ i) (colVec V₀₁ m₁ i) m₁ one :=
      colVec_eq_subMat_colVec hSub.wk hiR₀
    have hQF : Δ₁ ⊢[PRAAx] rationalEq (cell (gramMatrix G₁ B₁ m₁) i i)
        (quadForm G₁ (colVec V₀₁ m₁ i) m₁) :=
      rationalEq_trans hDiagEq.wk (quadForm_congr_vec hColEq)
    have hBound : Δ₁ ⊢[PRAAx] rationalLE (quadForm G₁ (colVec V₀₁ m₁ i) m₁)
        (RationalGramBound.ratio a₁₁ d₁₁) := by
      have hAll := ((hV₀Cap.allOpen.wk (ψ := lt i m₁)).wk (ψ := lt i r₀₁)).impE hiR₀
      simpa only [Δ₁, Δ, G₁, V₀₁, m₁, r₀₁, a₁₁, d₁₁, i, Syn.shift, subst_ratio] using hAll
    have hRatio : Δ₁ ⊢[PRAAx] RationalGramBound.ratio (inst2 twoCohortNumBody i y₁)
        (inst2 twoCohortDenBody i y₁) ≐ RationalGramBound.ratio a₁₁ d₁₁ :=
      ratio_congr (twoCohortNumBody_lt hiR₀) (twoCohortDenBody_lt hiR₀)
    exact rationalLE_of_rationalEq (rationalEq_symm hQF) (rationalEq_of_eq hRatio.eqSymm) hBound
  · let Δ₂ := le r₀₁ i :: Δ
    have hge : Δ₂ ⊢[PRAAx] le r₀₁ i := Prf.hyp0
    let s : PTm (n + 1) := PTm.monus i r₀₁
    have hiSum : Δ₂ ⊢[PRAAx] lt i (r₀₁ + gain₁) := lt_congr (.eqRefl i) hM.wk hi.wk
    have hsLt : Δ₂ ⊢[PRAAx] lt s gain₁ := ipra_add_monus_lt hge hiSum
    have hiEq : Δ₂ ⊢[PRAAx] i ≐ r₀₁ + s := eq_add_of_le hge
    have hAt : Δ₂ ⊢[PRAAx] lt (cell idx₁ zero s) m₁ ⋏
        matEq (colVec B₁ m₁ (r₀₁ + s)) (colVec (identityMat m₁) m₁ (cell idx₁ zero s)) m₁ one := by
      have ha := (hIdx.wk (ψ := le r₀₁ i)).allE s
      simp only [absorbIdxMatch, Fm.subst_imp, subst_lt, Fm.subst_and, subst_cell,
        subst_matEq, subst_colVec, Syn.subst_var, Syn.inst_zero, PTm.subst_zero,
        PTm.subst_add, PTm.subst_succ, subst_inst_shift] at ha
      exact ha.impE hsLt
    let j : PTm (n + 1) := cell idx₁ zero s
    have hjLt : Δ₂ ⊢[PRAAx] lt j m₁ := hAt.andE₁
    have hColAdd : Δ₂ ⊢[PRAAx] matEq (colVec B₁ m₁ i) (colVec B₁ m₁ (r₀₁ + s)) m₁ one := by
      apply matEq_of_eq
      ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl B₁, .eqRefl m₁, hiEq] using [subst_colVec]
    have hColStd : Δ₂ ⊢[PRAAx] matEq (colVec B₁ m₁ i) (stdBasisVec m₁ j) m₁ one :=
      matEq_trans hColAdd (matEq_trans hAt.andE₂ (colVec_identityMat_eq_stdBasisVec m₁ j hjLt))
    have hQeq : Δ₂ ⊢[PRAAx] rationalEq (cell (gramMatrix G₁ B₁ m₁) i i) (cell G₁ j j) :=
      rationalEq_trans hDiagEq.wk
        (rationalEq_trans (quadForm_congr_vec hColStd) (bilinearForm_stdBasisVec G₁ m₁ j j hjLt hjLt))
    have hBound : Δ₂ ⊢[PRAAx] rationalLE (cell G₁ j j) (RationalGramBound.ratio a₂₁ d₂₁) := by
      have hGCapS : Δ₂ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
          rationalLE (cell (Syn.shift G₁) (var 0) (var 0))
            (Syn.shift (RationalGramBound.ratio a₂₁ d₂₁))) := by
        simpa only [Δ₂, Δ, i, r₀₁, G₁, m₁, a₂₁, d₂₁, Fm.shift, Fm.subst_all, Fm.subst_imp,
          subst_lt, subst_rationalLE, subst_cell, subst_ratio, Syn.subst_shift, Syn.up_zero,
          Syn.up_succ, Syn.shift, Syn.subst_subst, Syn.subst_var] using
          (hGCap.shift.wk (ψ := lt i m₁)).wk (ψ := le r₀₁ i)
      have hAll := hGCapS.allE j
      simp only [Fm.subst_imp, subst_lt, subst_rationalLE, subst_cell, Syn.subst_var,
        Syn.inst_zero, subst_inst_shift] at hAll
      exact hAll.impE hjLt
    have hRatio : Δ₂ ⊢[PRAAx] RationalGramBound.ratio (inst2 twoCohortNumBody i y₁)
        (inst2 twoCohortDenBody i y₁) ≐ RationalGramBound.ratio a₂₁ d₂₁ :=
      ratio_congr (twoCohortNumBody_ge hge) (twoCohortDenBody_ge hge)
    exact rationalLE_of_rationalEq (rationalEq_symm hQeq) (rationalEq_of_eq hRatio.eqSymm) hBound

/-- Certified logarithmic Gram determinant bound (`D · log|det(Bᵀ G B)| ≤ γ` and `det B ≠ 0`) for
the completed full-rank auxiliary basis `B = completeBasis G V₀ m r₀`, separating the initial `r₀`
columns bounded by `a₁ / d₁` from the `m - r₀` fallback columns bounded by `a₂ / d₂`. -/
theorem completeBasis_gram_log_under (G V₀ m r₀ a₁ d₁ a₂ d₂ D : PTm n) (α₁ α₂ γ : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀)
    (hV₀Cap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₀) ⟶
      rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift V₀) (Syn.shift m) (var 0)) (Syn.shift m))
        (Syn.shift (RationalGramBound.ratio a₁ d₁))))
    (hGCap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (cell (Syn.shift G) (var 0) (var 0))
        (Syn.shift (RationalGramBound.ratio a₂ d₂))))
    (hRate1 : Γ ⊢[PRAAx] RationalLogarithmRate.under a₁ d₁ D α₁)
    (hRate2 : Γ ⊢[PRAAx] RationalLogarithmRate.under a₂ d₂ D α₂)
    (hγ : Γ ⊢[PRAAx] zle (ZT.ofNat r₀ * α₁ + ZT.ofNat (PTm.monus m r₀) * α₂) γ) :
    let B := completeBasis G V₀ m r₀
    let Q := determinant (gramMatrix G B m) m
    Γ ⊢[PRAAx] nonzero (determinant B m) ⋏ nonzero Q ⋏
      RationalLogarithmRate.under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro B Q
  let y := twoCohortParam r₀ a₁ d₁ a₂ d₂
  let gain := completeBasisGain G V₀ m r₀
  have hBnz := completeBasis_nonzero_det G V₀ m r₀ hGsym hGpos hPos0
  have hCaps := completeBasis_diag_caps_two_cohort G V₀ m r₀ a₁ d₁ a₂ d₂ hGsym hGpos hPos0 hV₀Cap hGCap
  have hd : Γ ⊢[PRAAx] RationalGramColumnBound.positiveDens twoCohortDenBody m y := by
    refine .allI (.impI ?_)
    have hd₁ : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx] le one (Syn.shift d₁) := by
      simpa only [Fm.shift, Syn.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] using
        hRate1.andE₁.andE₂.shift.wk
    have hd₂ : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx] le one (Syn.shift d₂) := by
      simpa only [Fm.shift, Syn.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] using
        hRate2.andE₁.andE₂.shift.wk
    have hy : Syn.shift y = twoCohortParam (Syn.shift r₀) (Syn.shift a₁) (Syn.shift d₁)
        (Syn.shift a₂) (Syn.shift d₂) := by
      simp only [y, Syn.shift, subst_twoCohortParam]
    rw [hy]
    refine .orE (lt_or_le (var 0) (Syn.shift r₀)) ?_ ?_
    · exact le_congr (.eqRefl one) (twoCohortDenBody_lt Prf.hyp0).eqSymm hd₁.wk
    · exact le_congr (.eqRefl one) (twoCohortDenBody_ge Prf.hyp0).eqSymm hd₂.wk
  have hRK := completeBasis_rank_eq_m G V₀ m r₀ hGsym hGpos hPos0
  have hM : Γ ⊢[PRAAx] m ≐ r₀ + gain := hRK.andE₂.andE₁
  have hGainEq : Γ ⊢[PRAAx] PTm.monus m r₀ ≐ gain := by
    have h1 : Γ ⊢[PRAAx] PTm.monus m r₀ ≐ PTm.monus (r₀ + gain) r₀ := by
      ipra_congr (PTm.monus (var 0) (var 1) : PTm 2)
        with [hM, .eqRefl r₀] using [PTm.subst_monus]
    exact h1.eqTrans (add_monus' gain r₀)
  have hN1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₀) ⟶
      inst2 twoCohortNumBody (var 0) (Syn.shift y) ≐ Syn.shift a₁) := by
    refine .allI (.impI ?_)
    simpa only [y, Syn.shift, subst_twoCohortParam] using twoCohortNumBody_lt Prf.hyp0
  have hN2 : Γ ⊢[PRAAx] .all (le (Syn.shift r₀) (var 0) ⟶
      inst2 twoCohortNumBody (var 0) (Syn.shift y) ≐ Syn.shift a₂) := by
    refine .allI (.impI ?_)
    simpa only [y, Syn.shift, subst_twoCohortParam] using twoCohortNumBody_ge Prf.hyp0
  have hD1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₀) ⟶
      inst2 twoCohortDenBody (var 0) (Syn.shift y) ≐ Syn.shift d₁) := by
    refine .allI (.impI ?_)
    simpa only [y, Syn.shift, subst_twoCohortParam] using twoCohortDenBody_lt Prf.hyp0
  have hD2 : Γ ⊢[PRAAx] .all (le (Syn.shift r₀) (var 0) ⟶
      inst2 twoCohortDenBody (var 0) (Syn.shift y) ≐ Syn.shift d₂) := by
    refine .allI (.impI ?_)
    simpa only [y, Syn.shift, subst_twoCohortParam] using twoCohortDenBody_ge Prf.hyp0
  have hNumSplit := natProd_split_const twoCohortNumBody r₀ gain a₁ a₂ y hN1 hN2
  have hDenSplit := natProd_split_const twoCohortDenBody r₀ gain d₁ d₂ y hD1 hD2
  have hNumCongr : Γ ⊢[PRAAx] RationalGramColumnBound.natProd twoCohortNumBody m y ≐
      RationalGramColumnBound.natProd twoCohortNumBody (r₀ + gain) y := by
    ipra_congr (RationalGramColumnBound.natProd twoCohortNumBody (var 0) (var 1) : PTm 2)
      with [hM, .eqRefl y] using [RationalGramColumnBound.subst_natProd]
  have hDenCongr : Γ ⊢[PRAAx] RationalGramColumnBound.natProd twoCohortDenBody m y ≐
      RationalGramColumnBound.natProd twoCohortDenBody (r₀ + gain) y := by
    ipra_congr (RationalGramColumnBound.natProd twoCohortDenBody (var 0) (var 1) : PTm 2)
      with [hM, .eqRefl y] using [RationalGramColumnBound.subst_natProd]
  have hNumEq := hNumCongr.eqTrans hNumSplit
  have hDenEq := hDenCongr.eqTrans hDenSplit
  have hP1 := RationalLogarithmRate.power r₀ hD hRate1
  have hP2 := RationalLogarithmRate.power gain hD hRate2
  have hProd := RationalLogarithmRate.product hD hP1 hP2
  have hAlphaEq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat r₀ * α₁ + ZT.ofNat gain * α₂)
      (ZT.ofNat r₀ * α₁ + ZT.ofNat (PTm.monus m r₀) * α₂) := by
    have eg := natEq hGainEq
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    rw [eg]
  have hRate := RationalLogarithmRate.under_congr hD hNumEq.eqSymm hDenEq.eqSymm (.eqRefl D) hAlphaEq hProd
  have hGram := RationalGramLogBound.symmetric_positive_gram_under
    twoCohortNumBody twoCohortDenBody G B m y D
    (ZT.ofNat r₀ * α₁ + ZT.ofNat (PTm.monus m r₀) * α₂) γ
    hD hGsym hGpos hBnz hd hCaps hRate hγ
  exact .andI hBnz hGram

end LeanProofs.IPRA.Analysis.RationalOrthogonalBasis
