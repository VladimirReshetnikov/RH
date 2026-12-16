import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyBudget
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Foundations.ApproximateWitness

/-!
# Root-Free Matrix-Level Greedy Subspace Selection

General rational linear algebra module (outside `GRH/`) implementing primitive-recursive greedy
block selection and matrix-level orbit / `199/200` rank-gain theorems with Hadamard / `under`
two-cohort basis completion:

1. **Section 1 (Finite matrix sums, averages, and universal averaging bounds)**:
   defines `matSum` and `matAvg`, proving `matSum_at`, `matSum_zero`, `matSum_succ`,
   `selfAdjoint_matSum`, `selfAdjoint_matAvg`, `matMul_matSum_absorb_left`,
   `matMul_matAvg_absorb_left`, `matTrace_mul_matSum_le`, `matTrace_mul_matAvg_le`,
   `matTrace_matSum_ge`, and `matTrace_matAvg_ge`.
2. **Section 2 (Primitive-recursive greedy block-absorption selector `greedyBlocks`)**:
   defines `greedyPick`, `greedyBlocks`, `greedyBasis`, `greedyRank`, `greedyHist`, `greedyRankBody`,
   and `blockProj`, proving `greedyPick_in_range`, `greedyPick_maximal_gain`,
   `absorb_in_subspace`, `projector_complement_rank`, `greedyBlocks_invariant`,
   `greedyBlocks_rankSequence`, `greedyBlocks_short_cols`, and `kernelCompProj_sub_complement`.
3. **Section 3 (Matrix-level two-scalar orbit greedy selection `lm:th:rank`)**:
   proves `orbit_greedy_selection_of_dom`, `orbit_greedy_selection_quad_envelope`, and
   `orbit_greedy_completeBasis_gram_log_under`.
4. **Section 4 (Complete matrix-level root-free `199/200` greedy selection `fr:thm:greedy`)**:
   proves the source-target kernel complement bridge, `greedy_199_200_step_gain`,
   `greedy_199_200_subspace_selection`, and `greedy_199_200_completeBasis_gram_log_under`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_ofNat)
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin subst_argmin argmin_spec argmin_minimal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_represents
  natCode_nonnegative natCode_order natCode_add add_monotone)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative add_associative
  multiply_commutative multiply_associative multiply_add multiply_negative negative_involution
  multiply_monotone_right multiply_monotone₂ positive_product)
open RationalArgmin (rationalLE rationalEq subst_rationalLE subst_rationalEq
  denominator_positive reflexive total antisymm transitive eq_le to_zle of_zle
  rationalLE_congr rationalEq_congr)
open RationalArithmetic (add multiply negative recode recode_guard recode_value represents
  order_of_representations subst_add subst_multiply subst_negative multiply_monotone add_guard multiply_guard)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalFiniteSum (canonical_equal)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg
  matAdd subst_matAdd matAdd_at matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
  matAdd_comm matAdd_assoc transpose_zeroMat transpose_identityMat)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat subst_hcatMat
  hcatMat_left hcatMat_right)
open RationalLocalLattice (subMat_zero_at)
open RationalLocalDefect (matEq_subMat matMul_subMat_rows matMul_subMat_cols)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_one scaleMat_mul_left scaleMat_mul_right)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix)
open RationalDivision (divide subtract reciprocal positive subst_divide subst_subtract
  subst_reciprocal subst_positive rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans rationalEq_recode recode_eq_of_rationalEq rationalEq_add_congr
  rationalEq_multiply_congr negative_rationalEq_congr rationalEq_negative_congr subtract_rationalEq_congr
  add_zero_left add_zero_right multiply_zero_left multiply_zero_right multiply_one_left
  multiply_one_right multiply_reciprocal_right multiply_reciprocal_left divide_self
  divide_zero_left multiply_divide_cancel divide_congr add_rationalEq_congr
  multiply_rationalEq_congr positive_nonzero reciprocal_nonzero)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne
  scalar_recode_zero)
open RationalMatrixAlgebra (isEq isLt condVal subst_isEq subst_isLt subst_condVal
  isLt_of_lt isLt_of_le isLt_congr condVal_one condVal_zero condVal_congr cell_congr
  identityMat subst_identityMat identityMat_at matEq subst_matEq matEq_intro matEq_at
  matEq_refl matEq_symm matEq_trans matEq_congr matMul subst_matMul matMul_congr
  matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left matMul_id_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric subst_symmetric positivePivots
  subst_positivePivots symmetric_positive_nonzero)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right
  ratInv_congr_matEq ratInv_symmetric symmetric_of_matEq_transpose symmetric_to_matEq_transpose
  bilinearForm subst_bilinearForm quadForm subst_quadForm stdBasisVec subst_stdBasisVec)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq
  matSub_zero_right matSub_self matAdd_sub_cancel matMul_sub_left matMul_sub_right
  matTrace subst_matTrace matTrace_congr matTrace_congr_matEq matTrace_zero matTrace_id
  matTrace_sub matTrace_add matTrace_scale matTrace_mul_cyclic metricGram subst_metricGram
  metricProjector subst_metricProjector metricGram_symmetric metricProjector_mul_V
  metricProjector_idempotent metricProjector_self_adjoint metricProjector_trace)
open RationalMetricTraceInequalities (rectMetricAdjoint subst_rectMetricAdjoint hsInner
  subst_hsInner hsNormSq subst_hsNormSq isMetricIsometry subst_isMetricIsometry selfAdjoint
  subst_selfAdjoint orthProjector subst_orthProjector rectMetricAdjoint_congr_matEq
  rectMetricAdjoint_mul hsNormSq_congr_matEq hsNormSq_nonneg hsNormSq_unitary_left
  hsNormSq_left_projector_le hsNormSq_right_projector_le selfAdjoint_congr_matEq
  selfAdjoint_zero selfAdjoint_id selfAdjoint_add selfAdjoint_sub selfAdjoint_scale
  selfAdjoint_sq selfAdjoint_mul_adjoint_left orthProjector_metricProjector
  matTrace_linear_sub_sq matTrace_selfAdjoint_sq_eq_hsNormSq trace_quad_le_projector
  matrix_orbit_step_gain matrix_greedy_energy_upper matrix_greedy_complement_lower
  matrix_greedy_energy_contraction)
open RationalOrthogonalBasis (rationalLE_of_rationalEq rationalLE_of_rationalEq_left
  rationalLE_of_rationalEq_right positive_congr positive_nonneg positive_of_nonneg_nonzero
  positive_of_rationalEq positive_of_le_pos positive_square_of_nonzero positive_left_of_mul_pos
  matEq_zero_cols positivePivots_zero positivePivotsB symmetric_congr_matEq rationalEqB matEqB
  formula_matEqB le_of_natCode_le natCode_inj colVec subst_colVec colVec_at colVec_congr_matEq
  subMat_full positivePivots_congr positivePivots_congr_matEq orthProjector_congr_matEq
  orthProjector_absorb_right_of_left orthProjector_absorb_left_of_right orthProjector_sub_of_absorb
  const1x1 subst_const1x1 const1x1_at metricProjector_zero_cols absorbBasis subst_absorbBasis
  absorbRank subst_absorbRank kernelCompBasis subst_kernelCompBasis absorbGain subst_absorbGain
  absorbGain_le_cols absorbIdx subst_absorbIdx kernelCompProj subst_kernelCompProj
  absorbIdxMatch subst_absorbIdxMatch absorbCols_kernel_complement
  metricGram_diag_eq_quadForm completeBasis subst_completeBasis completeBasis_rank_eq_m
  completeBasis_diag_caps_two_cohort completeBasis_gram_log_under)
open RationalGramBound (ratio)
open RationalLogarithmRate (under subst_under)
open GeometricSequenceDecay (rankSequence spreadGain)
open RootFreeGreedyRank (orbit_rank_fraction trace_Z_sq_bound greedy_gain_199_200
  greedyStepCount199 logEnough199 greedy_rank_fraction_199)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Basic Helpers and Rational/ZT Bridges -/

private theorem scalarZero_eq_integerCode_zero :
    Γ ⊢[PRAAx] (scalarZero : PTm n) ≐ RationalIntegerNormalization.integerCode (ZT.natLit 0) :=
  RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.natLit 0) one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_ofNat, ZT.toZ_mul, ZT.toZ_natLit, Q.mk_zero, Q.mk_one,
      map_zero, map_one]; ring))

private theorem natCode_zero_eq_scalarZero :
    Γ ⊢[PRAAx] (natCode zero : PTm n) ≐ scalarZero := by
  have h1 : Γ ⊢[PRAAx] (natCode zero : PTm n) ≐
      RationalIntegerNormalization.integerCode (ZT.natLit 0) :=
    RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.natLit 0) one (le_refl one)
      (ZT.derive (by simp only [ZT.toZ_ofNat, ZT.toZ_mul, ZT.toZ_natLit, Q.mk_zero, Q.mk_one,
        map_zero, map_one]; ring))
  exact h1.eqTrans scalarZero_eq_integerCode_zero.eqSymm

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (RationalPrimeValuation.value_of_representation two scalarOne one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one) (RationalIntegerNormalization.normalize_preserves_value (ZT.ofNat one) one (le_refl one))).andE₁

private theorem scalar_one_positive : Γ ⊢[PRAAx] positive (scalarOne : PTm n) :=
  positive_of_rationalEq
    (positive_square_of_nonzero scalar_one_nonzero)
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne))

private theorem natCode_nonzero_of_one_le {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] nonzero (natCode N) :=
  (RationalPrimeValuation.value_of_representation two (natCode N) one (ZT.ofNat N) prime_two
    (le_congr (.eqRefl one) (zabs_ofNat N).eqSymm hN) (le_refl one) (natCode_represents N)).andE₁

private theorem natCode_pos_of_one_le {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] positive (natCode N) :=
  positive_of_nonneg_nonzero
    (rationalLE_of_rationalEq_left (rationalEq_of_eq natCode_zero_eq_scalarZero.eqSymm)
      (natCode_order zero N (zero_le N)))
    (natCode_nonzero_of_one_le hN)

private theorem natCode_reciprocal_pos {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] positive (reciprocal (natCode N)) := by
  have hNZ := natCode_nonzero_of_one_le hN
  have hPosN := natCode_pos_of_one_le hN
  have hMul := rationalEq_symm (rationalEq_of_eq (multiply_reciprocal_left (natCode N) hNZ))
  exact positive_left_of_mul_pos (positive_of_rationalEq scalar_one_positive hMul) hPosN

private theorem lt_one_eq_zero {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero := by
  have h0 := zero_le (Γ := Γ) a
  have ha0 : Γ ⊢[PRAAx] le a zero := Order.le_of_lt_succ h
  exact le_antisymm ha0 h0

private theorem zero_lt_one : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one

private theorem add_one_eq_succ (a : PTm n) : Γ ⊢[PRAAx] a + one ≐ succ a := by
  ipra_ring

private theorem lt_zero_absurd {a : PTm n} {φ : Fm PTm n} (h : Γ ⊢[PRAAx] lt a zero) :
    Γ ⊢[PRAAx] φ :=
  succ_ne_zero' φ (le_antisymm h (zero_le (succ a)))

private theorem matMul_zero_left (A M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (zeroMat M K) A M K N) (zeroMat M N) M N :=
  RationalBlockTriangular.matMul_zero_left M K N A

private theorem matMul_zero_right (A M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (zeroMat K N) M K N) (zeroMat M N) M N :=
  RationalBlockTriangular.matMul_zero_right M K N A

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N :=
  matEq_congr (.eqRefl A) h (.eqRefl M) (.eqRefl N) (matEq_refl A M N)

private theorem rationalEq_of_repr {x y : PTm n} {ux uy : ZT n} {Dx Dy : PTm n}
    (hx : Γ ⊢[PRAAx] represents x ux Dx) (hy : Γ ⊢[PRAAx] represents y uy Dy)
    (hDx : Γ ⊢[PRAAx] le one Dx) (hDy : Γ ⊢[PRAAx] le one Dy)
    (he : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat Dy * ux) (ZT.ofNat Dx * uy)) :
    Γ ⊢[PRAAx] rationalEq x y := by
  have e := ZT.toZ_eq he
  refine antisymm (order_of_representations x y ux uy Dx Dy hx hy hDx hDy ?_)
    (order_of_representations y x uy ux Dy Dx hy hx hDy hDx ?_)
  · refine zle_of_comb (0 : Groth (Q Γ)) ?_ nn_zero
    zsimp; simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e ⊢; linear_combination -e
  · refine zle_of_comb (0 : Groth (Q Γ)) ?_ nn_zero
    zsimp; simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e ⊢; linear_combination e

private theorem zt_mul_cancel_left_le {c : PTm n} {u v : ZT n}
    (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat c * u) (ZT.ofNat c * v)) :
    Γ ⊢[PRAAx] zle u v := by
  have hscaled : Γ ⊢[PRAAx] le (c * (u.pos + v.neg)) (c * (v.pos + u.neg)) := by
    refine le_of_comb (zsl h) ?_ (nn_zsl h)
    rw [zsl_def]
    zsimp
    simp only [toZ_def]
    ipra_simps
    ring
  exact Common.mul_cancel_le hc hscaled

private theorem zt_mul_cancel_left_eq {c : PTm n} {u v : ZT n}
    (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat c * u) (ZT.ofNat c * v)) :
    Γ ⊢[PRAAx] ZT.eq u v := by
  have e := ZT.toZ_eq h
  have le1 : Γ ⊢[PRAAx] zle (ZT.ofNat c * u) (ZT.ofNat c * v) :=
    zle_of_comb (0 : Groth (Q Γ)) (by simp only [e]; zsimp; ring) nn_zero
  have le2 : Γ ⊢[PRAAx] zle (ZT.ofNat c * v) (ZT.ofNat c * u) :=
    zle_of_comb (0 : Groth (Q Γ)) (by simp only [e]; zsimp; ring) nn_zero
  have c1 := zt_mul_cancel_left_le hc le1
  have c2 := zt_mul_cancel_left_le hc le2
  have eNat := natEq (le_antisymm c1 c2)
  apply ZT.derive
  simp only [Q.mk_add, map_add] at eNat
  simp only [ZT.toZ]
  linear_combination eNat

private theorem represents_scale_denom {x : PTm n} {u : ZT n} {D c : PTm n}
    (h : Γ ⊢[PRAAx] represents x u D) :
    Γ ⊢[PRAAx] represents x (u * ZT.ofNat c) (D * c) := by
  have he := ZT.toZ_eq h
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at he ⊢
  linear_combination Groth.ι (Q.mk Γ c) * he

private theorem represents_of_rationalEq {q r : PTm n} {u : ZT n} {D : PTm n}
    (hqr : Γ ⊢[PRAAx] rationalEq q r)
    (hr : Γ ⊢[PRAAx] represents r u D) :
    Γ ⊢[PRAAx] represents q u D := by
  have h0 : Γ ⊢[PRAAx] ZT.eq (numeratorOf q * ZT.ofNat (denominatorOf r))
      (numeratorOf r * ZT.ofNat (denominatorOf q)) :=
    RationalGaussianEmbedding.rational_cross q r hqr
  have e1 := ZT.toZ_eq h0
  have e2 := ZT.toZ_eq hr
  have hscaled : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (denominatorOf r) * (u * ZT.ofNat (denominatorOf q)))
      (ZT.ofNat (denominatorOf r) * (numeratorOf q * ZT.ofNat D)) := by
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e1 e2 ⊢
    linear_combination Groth.ι (Q.mk Γ (denominatorOf q)) * e2 - Groth.ι (Q.mk Γ D) * e1
  exact zt_mul_cancel_left_eq (denominator_positive r) hscaled

private theorem zle_of_rationalLE_repr {x y : PTm n} {ux uy : ZT n} {Dx Dy : PTm n}
    (hx : Γ ⊢[PRAAx] represents x ux Dx) (hy : Γ ⊢[PRAAx] represents y uy Dy)
    (_hDx : Γ ⊢[PRAAx] le one Dx) (_hDy : Γ ⊢[PRAAx] le one Dy)
    (hxy : Γ ⊢[PRAAx] rationalLE x y) :
    Γ ⊢[PRAAx] zle (ZT.ofNat Dy * ux) (ZT.ofNat Dx * uy) := by
  have h1 := to_zle x y hxy
  have ex := ZT.toZ_eq hx
  have ey := ZT.toZ_eq hy
  have hscaled : Γ ⊢[PRAAx] zle
      (ZT.ofNat (denominatorOf x * denominatorOf y) * (ZT.ofNat Dy * ux))
      (ZT.ofNat (denominatorOf x * denominatorOf y) * (ZT.ofNat Dx * uy)) := by
    refine zle_of_comb ((Groth.ι (Q.mk Γ Dx) * Groth.ι (Q.mk Γ Dy)) * zsl h1) ?_
      (nn_mul (nn_mul (nn_term Dx) (nn_term Dy)) (nn_zsl h1))
    rw [zsl_def]; zsimp
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at ex ey ⊢
    linear_combination
      -(Groth.ι (Q.mk Γ Dy) * Groth.ι (Q.mk Γ (denominatorOf y))) * ex +
      (Groth.ι (Q.mk Γ Dx) * Groth.ι (Q.mk Γ (denominatorOf x))) * ey
  exact zt_mul_cancel_left_le (positive_product (denominator_positive x) (denominator_positive y))
    hscaled

private theorem zt_eq_of_rationalEq_repr {x y : PTm n} {ux uy : ZT n} {Dx Dy : PTm n}
    (hx : Γ ⊢[PRAAx] represents x ux Dx) (hy : Γ ⊢[PRAAx] represents y uy Dy)
    (hxy : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat Dy * ux) (ZT.ofNat Dx * uy) := by
  have h0 : Γ ⊢[PRAAx] ZT.eq (numeratorOf x * ZT.ofNat (denominatorOf y))
      (numeratorOf y * ZT.ofNat (denominatorOf x)) :=
    RationalGaussianEmbedding.rational_cross x y hxy
  have e0 := ZT.toZ_eq h0
  have ex := ZT.toZ_eq hx
  have ey := ZT.toZ_eq hy
  have hscaled : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (denominatorOf x * denominatorOf y) * (ZT.ofNat Dy * ux))
      (ZT.ofNat (denominatorOf x * denominatorOf y) * (ZT.ofNat Dx * uy)) := by
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e0 ex ey ⊢
    linear_combination
      (Groth.ι (Q.mk Γ Dx) * Groth.ι (Q.mk Γ Dy)) * e0 +
      (Groth.ι (Q.mk Γ Dy) * Groth.ι (Q.mk Γ (denominatorOf y))) * ex -
      (Groth.ι (Q.mk Γ Dx) * Groth.ι (Q.mk Γ (denominatorOf x))) * ey
  exact zt_mul_cancel_left_eq (positive_product (denominator_positive x) (denominator_positive y))
    hscaled

private theorem nat_ratio_represents (p q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] represents (divide (natCode p) (natCode q)) (ZT.ofNat p) q := by
  have hqNZ := natCode_nonzero_of_one_le hq
  have e1 : Γ ⊢[PRAAx] multiply (natCode q) (divide (natCode p) (natCode q)) ≐ recode (natCode p) :=
    (multiply_commutative _ _).eqTrans (multiply_divide_cancel (natCode p) (natCode q) hqNZ)
  have hEq : Γ ⊢[PRAAx] rationalEq (multiply (natCode q) (divide (natCode p) (natCode q))) (natCode p) :=
    rationalEq_trans (rationalEq_of_eq e1) (rationalEq_recode (natCode p))
  have rL : Γ ⊢[PRAAx] _ := represents_multiply (natCode q) (divide (natCode p) (natCode q)) _ _ _ _
    (natCode_represents q) (represents_self _)
  have eR := ZT.toZ_eq (represents_of_rationalEq hEq (natCode_represents p))
  have eL := ZT.toZ_eq rL
  have hsc : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (denominatorOf (multiply (natCode q) (divide (natCode p) (natCode q)))) *
        (ZT.ofNat p * ZT.ofNat (denominatorOf (divide (natCode p) (natCode q)))))
      (ZT.ofNat (denominatorOf (multiply (natCode q) (divide (natCode p) (natCode q)))) *
        (numeratorOf (divide (natCode p) (natCode q)) * ZT.ofNat q)) := by
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one, Q.mk_mul, map_mul] at eL eR ⊢
    linear_combination Groth.ι (Q.mk Γ (denominatorOf (divide (natCode p) (natCode q)))) * eR - eL
  exact zt_mul_cancel_left_eq (denominator_positive _) hsc

private theorem rationalEq_of_divide_natCode_one (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (divide (natCode a) (natCode one)) (natCode a) := by
  have h1 : Γ ⊢[PRAAx] multiply (divide (natCode a) (natCode one)) scalarOne ≐ recode (natCode a) :=
    multiply_divide_cancel (natCode a) scalarOne scalar_one_nonzero
  have h2 : Γ ⊢[PRAAx] rationalEq (multiply (divide (natCode a) scalarOne) scalarOne)
      (divide (natCode a) scalarOne) :=
    rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)
  exact rationalEq_trans (rationalEq_symm h2)
    (rationalEq_trans (rationalEq_of_eq h1) (rationalEq_recode (natCode a)))

private theorem rectMetricAdjoint_eq_self_of_selfAdjoint {G A m : PTm n}
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G A m m) A m m := by
  unfold rectMetricAdjoint
  have p1 := matMul_assoc (Γ := Γ) (ratInv G m) (transpose A m m) G m m m m
  have p2 := matMul_congr_right (ratInv G m) m m m (matEq_symm hA)
  have p3 := matEq_symm (matMul_assoc (Γ := Γ) (ratInv G m) G A m m m m)
  have p4 := matMul_congr_left A m m m (ratInv_mul_left G m hGnz)
  have p5 := matMul_id_left (Γ := Γ) A m m
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))

private theorem quadForm_congr_vec {G u u' m : PTm n}
    (h : Γ ⊢[PRAAx] matEq u u' m one) :
    Γ ⊢[PRAAx] rationalEq (quadForm G u m) (quadForm G u' m) :=
  matEq_at (matMul_congr_matEq (matMul_congr_left G one m m (transpose_congr_matEq h)) h)
    zero_lt_one zero_lt_one

private theorem subst_up_shift {j k : ℕ} (σ : Fin j → PTm k) (t : PTm j) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  simp only [Syn.shift, Syn.subst_subst, Syn.subst_var, Syn.up_succ]

private theorem subst_shift_fn {k₁ : ℕ} (t : PTm k₁) :
    Syn.subst (fun i : Fin k₁ => (var i.succ : PTm (k₁ + 1))) t = Syn.shift t := rfl

private theorem subst_ratio {k n₁ : ℕ} (σ : Fin n₁ → PTm k) (A B : PTm n₁) :
    Syn.subst σ (ratio A B) = ratio (Syn.subst σ A) (Syn.subst σ B) := by
  unfold ratio
  rw [RationalIntegerNormalization.subst_normalize]
  simp only [ZT.subst, ZT.ofNat, PTm.subst_zero]

private theorem up_up_one {j k : ℕ} (σ : Fin j → PTm k) :
    Syn.up (Syn.up σ) (1 : Fin (j + 2)) = (var 1 : PTm (k + 2)) := by
  simp [Syn.up, Syn.shift, Syn.subst_var]

private theorem up_one {j k : ℕ} (σ : Fin (j + 1) → PTm k) :
    Syn.up σ (1 : Fin (j + 2)) = Syn.shift (σ 0) := by
  simp [Syn.up]

private theorem ipra_le_of_add_le_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a + b) (a + c)) :
    Γ ⊢[PRAAx] le b c :=
  le_of_add_le_add_right (le_congr (add_comm _ _) (add_comm _ _) h)

private theorem pairT_congr {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pairT a b ≐ pairT a' b' := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

private theorem shift_eq {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {a b : PTm k₁}
    (h : Γ' ⊢[PRAAx] a ≐ b) : (Γ'.map Fm.shift) ⊢[PRAAx] Syn.shift a ≐ Syn.shift b := by
  simpa only [Fm.shift, subst_shift_fn, Fm.subst_eq] using h.shift

private theorem shift_symmetric {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {G m : PTm k₁}
    (h : Γ' ⊢[PRAAx] symmetric G m) :
    (Γ'.map Fm.shift) ⊢[PRAAx] symmetric (Syn.shift G) (Syn.shift m) := by
  simpa only [Fm.shift, subst_shift_fn, subst_symmetric] using h.shift

private theorem shift_positivePivots {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {G m : PTm k₁}
    (h : Γ' ⊢[PRAAx] positivePivots G m) :
    (Γ'.map Fm.shift) ⊢[PRAAx] positivePivots (Syn.shift G) (Syn.shift m) := by
  simpa only [Fm.shift, subst_shift_fn, subst_positivePivots] using h.shift

private theorem shift_orthProjector {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {G P m : PTm k₁}
    (h : Γ' ⊢[PRAAx] orthProjector G P m) :
    (Γ'.map Fm.shift) ⊢[PRAAx] orthProjector (Syn.shift G) (Syn.shift P) (Syn.shift m) := by
  simpa only [Fm.shift, subst_shift_fn, subst_orthProjector] using h.shift

private theorem shift_matEq {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {A B M N : PTm k₁}
    (h : Γ' ⊢[PRAAx] matEq A B M N) :
    (Γ'.map Fm.shift) ⊢[PRAAx] matEq (Syn.shift A) (Syn.shift B) (Syn.shift M) (Syn.shift N) := by
  simpa only [Fm.shift, subst_shift_fn, subst_matEq] using h.shift

private theorem shift_rationalEq {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {x y : PTm k₁}
    (h : Γ' ⊢[PRAAx] rationalEq x y) :
    (Γ'.map Fm.shift) ⊢[PRAAx] rationalEq (Syn.shift x) (Syn.shift y) := by
  simpa only [Fm.shift, subst_shift_fn, subst_rationalEq] using h.shift

private theorem rectMetricAdjoint_involution {G₁ G₂ A M N : PTm n}
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁nz : Γ ⊢[PRAAx] nonzero (determinant G₁ M))
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₂ G₁ (rectMetricAdjoint G₁ G₂ A M N) N M) A M N := by
  unfold rectMetricAdjoint
  have hG₁T := symmetric_to_matEq_transpose hG₁sym
  have hInv₂T := symmetric_to_matEq_transpose (ratInv_symmetric G₂ N hG₂sym hG₂nz)
  have hTr1 : Γ ⊢[PRAAx] matEq
      (transpose (matMul (matMul (ratInv G₂ N) (transpose A M N) N N M) G₁ N M M) N M)
      (matMul G₁ (matMul A (ratInv G₂ N) M N N) M M N) M N := by
    have t1 := transpose_matMul (Γ := Γ) (matMul (ratInv G₂ N) (transpose A M N) N N M) G₁ N M M
    have t2 := transpose_matMul (Γ := Γ) (ratInv G₂ N) (transpose A M N) N N M
    have t3 := matMul_congr_matEq (transpose_transpose A M N) hInv₂T
    exact matEq_trans t1 (matMul_congr_matEq hG₁T (matEq_trans t2 t3))
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left G₂ M N N (matMul_congr_right (ratInv G₁ M) M M N hTr1)
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left G₂ M N N
    (matEq_symm (matMul_assoc (ratInv G₁ M) G₁ (matMul A (ratInv G₂ N) M N N) M M M N))
  have p3 : Γ ⊢[PRAAx] _ := matMul_congr_left G₂ M N N
    (matEq_trans (matMul_congr_left (matMul A (ratInv G₂ N) M N N) M M N (ratInv_mul_left G₁ M hG₁nz))
      (matMul_id_left (matMul A (ratInv G₂ N) M N N) M N))
  have p4 : Γ ⊢[PRAAx] _ := matMul_assoc A (ratInv G₂ N) G₂ M N N N
  have p5 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right A M N N (ratInv_mul_left G₂ N hG₂nz))
    (matMul_id_right A M N)
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))

private theorem selfAdjoint_mul_adjoint_right {G₁ G₂ W M N : PTm n}
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁nz : Γ ⊢[PRAAx] nonzero (determinant G₁ M))
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G₁
      (matMul W (rectMetricAdjoint G₁ G₂ W M N) M N M) M := by
  have hW := rectMetricAdjoint_involution (A := W) hG₁sym hG₁nz hG₂sym hG₂nz
  have hEq : Γ ⊢[PRAAx] matEq
      (matMul (rectMetricAdjoint G₂ G₁ (rectMetricAdjoint G₁ G₂ W M N) N M)
        (rectMetricAdjoint G₁ G₂ W M N) M N M)
      (matMul W (rectMetricAdjoint G₁ G₂ W M N) M N M) M M :=
    matMul_congr_left (rectMetricAdjoint G₁ G₂ W M N) M N M hW
  exact selfAdjoint_congr_matEq hEq
    (selfAdjoint_mul_adjoint_left G₂ G₁ (rectMetricAdjoint G₁ G₂ W M N) N M hG₂sym hG₁sym hG₁nz)

private theorem selfAdjoint_absorb_right_of_left {G P A m : PTm n}
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hP : Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G P m)
    (hA : Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G A m)
    (hPA : Γ ⊢[PRAAx] matEq (matMul P A m m m) A m m) :
    Γ ⊢[PRAAx] matEq (matMul A P m m m) A m m := by
  have hAdj := rectMetricAdjoint_congr_matEq (G₁ := G) (G₂ := G) hPA
  have hL := matEq_trans (rectMetricAdjoint_mul G G G P A m m m hGnz)
    (matMul_congr_matEq (rectMetricAdjoint_eq_self_of_selfAdjoint hGnz hA)
      (rectMetricAdjoint_eq_self_of_selfAdjoint hGnz hP))
  exact matEq_trans (matEq_symm hL) (matEq_trans hAdj (rectMetricAdjoint_eq_self_of_selfAdjoint hGnz hA))

private theorem colVec_eq_subMat (W m j : PTm n) :
    Γ ⊢[PRAAx] matEq (colVec W m j) (subMat W zero j m one) m one := by
  refine matEq_intro _ _ m one ?_
  let W₂ := Syn.shift (Syn.shift W)
  let m₂ := Syn.shift (Syn.shift m)
  let j₂ := Syn.shift (Syn.shift j)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c one :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r m₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c one := Prf.hyp0
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := lt_one_eq_zero hc
  have hL : Δ ⊢[PRAAx] cell (colVec W₂ m₂ j₂) r c ≐ cell W₂ r j₂ :=
    (cell_congr (.eqRefl (colVec W₂ m₂ j₂)) (.eqRefl r) hc0).eqTrans (colVec_at W₂ m₂ j₂ r hr)
  have hR : Δ ⊢[PRAAx] cell (subMat W₂ zero j₂ m₂ one) r c ≐ cell W₂ r j₂ := by
    have e1 := subMat_at W₂ zero j₂ m₂ one r c hr hc
    have eRow : Δ ⊢[PRAAx] zero + r ≐ r := by ipra_ring
    have eCol : Δ ⊢[PRAAx] j₂ + c ≐ j₂ :=
      (congrAdd (.eqRefl j₂) hc0).eqTrans (by ipra_ring)
    exact e1.eqTrans (cell_congr (.eqRefl W₂) eRow eCol)
  simpa only [Δ, W₂, m₂, j₂, r, c, Syn.shift, subst_colVec, subst_subMat, one,
    PTm.subst_succ, PTm.subst_zero] using rationalEq_of_eq (hL.eqTrans hR.eqSymm)

private theorem matMul_colVec (A B M K N : PTm n) {j : PTm n} (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (colVec (matMul A B M K N) M j) (matMul A (colVec B K j) M K one) M one := by
  have hj1 : Γ ⊢[PRAAx] le (j + one) N :=
    le_congr (add_one_eq_succ j).eqSymm (.eqRefl N) hj
  have hSub := matMul_subMat_cols A B M K j one N hj1
  have hL := colVec_eq_subMat (Γ := Γ) (matMul A B M K N) M j
  have hR := matMul_congr_right A M K one (colVec_eq_subMat (Γ := Γ) B K j)
  exact matEq_trans hL (matEq_trans (matEq_symm hSub) (matEq_symm hR))

private theorem colVecs_eq_imp_matEq {A B M N : PTm n}
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (colVec (Syn.shift A) (Syn.shift M) (var 0))
        (colVec (Syn.shift B) (Syn.shift M) (var 0)) (Syn.shift M) one)) :
    Γ ⊢[PRAAx] matEq A B M N := by
  refine matEq_intro A B M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c N₂ :: lt r M₂ :: (Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r M₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c N₂ := Prf.hyp0
  have hInst : Δ ⊢[PRAAx] matEq (colVec A₂ M₂ c) (colVec B₂ M₂ c) M₂ one := by
    have hAll1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) N₂ ⟶
        matEq (colVec A₂ M₂ (var 0)) (colVec B₂ M₂ (var 0)) M₂ one) := by
      simpa only [A₂, B₂, M₂, N₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_matEq, subst_colVec, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero,
        one, PTm.subst_succ, PTm.subst_zero] using h.shift
    have hAll2 : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
        matEq (colVec (Syn.shift A₂) (Syn.shift M₂) (var 0))
          (colVec (Syn.shift B₂) (Syn.shift M₂) (var 0)) (Syn.shift M₂) one) := by
      simpa only [A₂, B₂, M₂, N₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_matEq, subst_colVec, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero,
        one, PTm.subst_succ, PTm.subst_zero] using hAll1.shift.wk.wk
    have hE := hAll2.allE c
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_colVec, Syn.subst_var, Syn.inst_zero,
      subst_inst_shift, one, PTm.subst_succ, PTm.subst_zero] at hE
    exact hE.impE hc
  have hEntry := matEq_at hInst hr zero_lt_one
  have hL := rationalEq_of_eq (colVec_at A₂ M₂ c r hr)
  have hR := rationalEq_of_eq (colVec_at B₂ M₂ c r hr)
  simpa only [Δ, A₂, B₂, M₂, N₂, r, c, List.map_map] using
    rationalEq_trans (rationalEq_symm hL) (rationalEq_trans hEntry hR)

/-! ## Section 1: Finite Matrix Sums, Averages, and Universal Averaging Bounds -/

/-- Entry-sum body for `(g, (y, (i, j))) ↦ cell (inst2 F g y) i j`. -/
def matSumCellBody (F : PTm 2) : PTm 2 :=
  cell (inst2 F (var 0) (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- Entrywise finite sum `∑_{g < N} inst2 F g y` as an `m × m` rational matrix. -/
def matSum (F : PTm 2) (N y m : PTm n) : PTm n :=
  table (RationalFiniteSum.sum (matSumCellBody F) (fstT (var 2))
    (pairT (sndT (var 2)) (pairT (var 0) (var 1)))) m m (pairT N y)

/-- Uniform matrix average `(1 / N) ∑_{g < N} inst2 F g y` as an `m × m` rational matrix. -/
def matAvg (F : PTm 2) (N y m : PTm n) : PTm n :=
  scaleMat (reciprocal (natCode N)) (matSum F N y m) m m

ipra_subst matSum [subst_table, subst_pairT]
ipra_subst matAvg [subst_scaleMat, subst_reciprocal, subst_natCode, subst_matSum]

theorem matSum_congr {F : PTm 2} {N N' y y' m m' : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ N') (hy : Γ ⊢[PRAAx] y ≐ y') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] matSum F N y m ≐ matSum F N' y' m' := by
  ipra_congr (matSum F (var 0) (var 1) (var 2) : PTm 3)
    with [hN, hy, hm] using [subst_matSum]

theorem matAvg_congr {F : PTm 2} {N N' y y' m m' : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ N') (hy : Γ ⊢[PRAAx] y ≐ y') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] matAvg F N y m ≐ matAvg F N' y' m' := by
  ipra_congr (matAvg F (var 0) (var 1) (var 2) : PTm 3)
    with [hN, hy, hm] using [subst_matAvg]

private theorem matSumCellBody_at (F : PTm 2) (k y i j : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term (matSumCellBody F) k (pairT y (pairT i j)) ≐
      cell (inst2 F k y) i j := by
  rw [RationalFiniteSum.term]
  let p := pairT y (pairT i j)
  have hSimp : inst2 (matSumCellBody F) k p =
      cell (inst2 F k (fstT p)) (fstT (sndT p)) (sndT (sndT p)) := by
    rw [show inst2 (matSumCellBody F) k p = Syn.subst ![k, p] (matSumCellBody F) from rfl,
      matSumCellBody, subst_cell, subst_inst2, subst_fstT, subst_sndT, subst_fstT, subst_sndT]
    simp only [Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hSimp]
  have hY : Γ ⊢[PRAAx] fstT p ≐ y := fst_pair y (pairT i j)
  have hI : Γ ⊢[PRAAx] fstT (sndT p) ≐ i :=
    (congrFst (snd_pair y (pairT i j))).eqTrans (fst_pair i j)
  have hJ : Γ ⊢[PRAAx] sndT (sndT p) ≐ j :=
    (congrSnd (snd_pair y (pairT i j))).eqTrans (snd_pair i j)
  exact cell_congr (congrInst2 F (.eqRefl k) hY) hI hJ

/-- Entry `(i, j)` of `matSum F N y m` equals the finite scalar sum `∑_{g < N} cell (inst2 F g y) i j`. -/
theorem matSum_at (F : PTm 2) (N y m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matSum F N y m) i j ≐
      RationalFiniteSum.sum (matSumCellBody F) N (pairT y (pairT i j)) := by
  have h1 := table_lookup (Γ := Γ)
    (RationalFiniteSum.sum (matSumCellBody F) (fstT (var 2))
      (pairT (sndT (var 2)) (pairT (var 0) (var 1))))
    m m (pairT N y) i j hi hj
  simp only [RationalFiniteSum.subst_sum, subst_fstT, subst_sndT, subst_pairT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  have hF : Γ ⊢[PRAAx] fstT (pairT N y) ≐ N := fst_pair N y
  have hS : Γ ⊢[PRAAx] sndT (pairT N y) ≐ y := snd_pair N y
  have hP : Γ ⊢[PRAAx] pairT (sndT (pairT N y)) (pairT i j) ≐ pairT y (pairT i j) := by
    ipra_congr (pairT (var 0) (pairT (var 1) (var 2)) : PTm 3)
      with [hS, .eqRefl i, .eqRefl j] using [subst_pairT]
  have hCong : Γ ⊢[PRAAx]
      RationalFiniteSum.sum (matSumCellBody F) (fstT (pairT N y)) (pairT (sndT (pairT N y)) (pairT i j)) ≐
      RationalFiniteSum.sum (matSumCellBody F) N (pairT y (pairT i j)) := by
    ipra_congr (RationalFiniteSum.sum (matSumCellBody F) (var 0) (var 1) : PTm 2)
      with [hF, hP] using [RationalFiniteSum.subst_sum]
  exact h1.eqTrans hCong

/-- Empty finite matrix sum `matSum F zero y m` equals `zeroMat m m`. -/
theorem matSum_zero (F : PTm 2) (y m : PTm n) :
    Γ ⊢[PRAAx] matEq (matSum F zero y m) (zeroMat m m) m m := by
  refine matEq_intro _ _ m m ?_
  let y₂ := Syn.shift (Syn.shift y)
  let m₂ := Syn.shift (Syn.shift m)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c m₂ :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r m₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c m₂ := Prf.hyp0
  have hL := (matSum_at F zero y₂ m₂ r c hr hc).eqTrans
    ((RationalFiniteSum.sum_zero (matSumCellBody F) _).eqTrans scalarZero_eq_integerCode_zero.eqSymm)
  have hR := zeroMat_at m₂ m₂ r c hr hc
  simpa only [Δ, y₂, m₂, r, c, Syn.shift, subst_matSum, PTm.subst_zero, subst_zeroMat] using
    rationalEq_of_eq (hL.eqTrans hR.eqSymm)

/-- Inductive step for finite matrix sum: `matSum F (succ N) y m ≈ matSum F N y m + F(N, y)`. -/
theorem matSum_succ (F : PTm 2) (N y m : PTm n) :
    Γ ⊢[PRAAx] matEq (matSum F (succ N) y m) (matAdd (matSum F N y m) (inst2 F N y) m m) m m := by
  refine matEq_intro _ _ m m ?_
  let N₂ := Syn.shift (Syn.shift N)
  let y₂ := Syn.shift (Syn.shift y)
  let m₂ := Syn.shift (Syn.shift m)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c m₂ :: lt r m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r m₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c m₂ := Prf.hyp0
  have hAtS := matSum_at F (succ N₂) y₂ m₂ r c hr hc
  have hSumS := RationalFiniteSum.sum_succ (Γ := Δ) (matSumCellBody F) N₂ (pairT y₂ (pairT r c))
  have hAtN := matSum_at F N₂ y₂ m₂ r c hr hc
  have hTerm := matSumCellBody_at (Γ := Δ) F N₂ y₂ r c
  have hAdd := matAdd_at (matSum F N₂ y₂ m₂) (inst2 F N₂ y₂) m₂ m₂ r c hr hc
  have hEq := hAtS.eqTrans (hSumS.eqTrans ((add_congr hAtN.eqSymm hTerm).eqTrans hAdd.eqSymm))
  simpa only [Δ, N₂, y₂, m₂, r, c, Syn.shift, subst_matSum, PTm.subst_succ, subst_matAdd,
    subst_inst2] using rationalEq_of_eq hEq

/-- If every `inst2 F g y` (`g < N`) is `G`-self-adjoint, so is `matSum F N y m`. -/
theorem selfAdjoint_matSum (F : PTm 2) (G N y m : PTm n)
    (hSA : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      RationalMetricTraceInequalities.selfAdjoint (Syn.shift G) (inst2 F (var 0) (Syn.shift y)) (Syn.shift m))) :
    Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G (matSum F N y m) m := by
  let G₁ := Syn.shift G
  let N₁ := Syn.shift N
  let y₁ := Syn.shift y
  let m₁ := Syn.shift m
  let invB : BFm (n + 1) :=
    .imp (.le (var 0) N₁)
      (matEqB (matMul G₁ (matSum F (var 0) y₁ m₁) m₁ m₁ m₁)
        (matMul (transpose (matSum F (var 0) y₁ m₁) m₁ m₁) G₁ m₁ m₁ m₁) m₁ m₁)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) N₁ ⟶ RationalMetricTraceInequalities.selfAdjoint G₁ (matSum F (var 0) y₁ m₁) m₁
  have hForm : formula invB = invFm := by
    simp only [invB, invFm, formula, formula_matEqB, RationalMetricTraceInequalities.selfAdjoint]
    rfl
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hForm ?_ ?_
    · dsimp only [invFm, G₁, N₁, y₁, m₁]
      ipra_ind_simp [subst_le, subst_selfAdjoint, subst_matSum, subst_inst_shift]
      refine .impI ?_
      exact selfAdjoint_congr_matEq (matEq_symm (matSum_zero F y m)) (selfAdjoint_zero G m)
    · dsimp only [invFm, G₁, N₁, y₁, m₁]
      ipra_ind_simp [subst_le, subst_selfAdjoint, subst_matSum, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := le (succ t) N₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t N₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G₁ (matSum F t y₁ m₁) m₁ :=
        Prf.hyp1.impE (le_of_lt ht)
      have hStepSA : Δ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G₁ (inst2 F t y₁) m₁ :=
        ((hSA.allOpen.wk (ψ := invFm)).wk (ψ := le (succ t) N₁)).impE ht
      exact selfAdjoint_congr_matEq (matEq_symm (matSum_succ F t y₁ m₁)) (selfAdjoint_add ih hStepSA)
  have hOut := hAll.allE N
  dsimp only [invFm, G₁, N₁, y₁, m₁] at hOut
  simp only [Fm.subst_imp, subst_le, subst_selfAdjoint, subst_matSum, Syn.subst_var, Syn.inst_zero,
    subst_inst_shift] at hOut
  exact hOut.impE (le_refl N)

/-- If every `inst2 F g y` (`g < N`) is `G`-self-adjoint, so is `matAvg F N y m`. -/
theorem selfAdjoint_matAvg (F : PTm 2) (G N y m : PTm n)
    (hSA : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      RationalMetricTraceInequalities.selfAdjoint (Syn.shift G) (inst2 F (var 0) (Syn.shift y)) (Syn.shift m))) :
    Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G (matAvg F N y m) m :=
  selfAdjoint_scale (selfAdjoint_matSum F G N y m hSA)

/-- If `P (inst2 F g y) ≈ inst2 F g y` for all `g < N`, then `P (matSum F N y m) ≈ matSum F N y m`. -/
theorem matMul_matSum_absorb_left (F : PTm 2) (P N y m : PTm n)
    (hAbs : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift P) (inst2 F (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m) (Syn.shift m))
        (inst2 F (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m))) :
    Γ ⊢[PRAAx] matEq (matMul P (matSum F N y m) m m m) (matSum F N y m) m m := by
  let P₁ := Syn.shift P
  let N₁ := Syn.shift N
  let y₁ := Syn.shift y
  let m₁ := Syn.shift m
  let invB : BFm (n + 1) :=
    .imp (.le (var 0) N₁)
      (matEqB (matMul P₁ (matSum F (var 0) y₁ m₁) m₁ m₁ m₁) (matSum F (var 0) y₁ m₁) m₁ m₁)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) N₁ ⟶ matEq (matMul P₁ (matSum F (var 0) y₁ m₁) m₁ m₁ m₁) (matSum F (var 0) y₁ m₁) m₁ m₁
  have hForm : formula invB = invFm := by
    simp only [invB, invFm, formula, formula_matEqB]
    rfl
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hForm ?_ ?_
    · dsimp only [invFm, P₁, N₁, y₁, m₁]
      ipra_ind_simp [subst_le, subst_matEq, subst_matMul, subst_matSum, subst_inst_shift]
      refine .impI ?_
      have hz := matSum_zero (Γ := le zero N :: Γ) F y m
      exact matEq_trans (matMul_congr_right P m m m hz)
        (matEq_trans (matMul_zero_right P m m m) (matEq_symm hz))
    · dsimp only [invFm, P₁, N₁, y₁, m₁]
      ipra_ind_simp [subst_le, subst_matEq, subst_matMul, subst_matSum, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := le (succ t) N₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t N₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] matEq (matMul P₁ (matSum F t y₁ m₁) m₁ m₁ m₁) (matSum F t y₁ m₁) m₁ m₁ :=
        Prf.hyp1.impE (le_of_lt ht)
      have hTerm : Δ ⊢[PRAAx] matEq (matMul P₁ (inst2 F t y₁) m₁ m₁ m₁) (inst2 F t y₁) m₁ m₁ :=
        ((hAbs.allOpen.wk (ψ := invFm)).wk (ψ := le (succ t) N₁)).impE ht
      have hS := matSum_succ (Γ := Δ) F t y₁ m₁
      have p1 := matMul_congr_right P₁ m₁ m₁ m₁ hS
      have p2 := matMul_add_right (Γ := Δ) P₁ (matSum F t y₁ m₁) (inst2 F t y₁) m₁ m₁ m₁
      have p3 := matAdd_congr_matEq ih hTerm
      exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_symm hS)))
  have hOut := hAll.allE N
  dsimp only [invFm, P₁, N₁, y₁, m₁] at hOut
  simp only [Fm.subst_imp, subst_le, subst_matEq, subst_matMul, subst_matSum,
    Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hOut
  exact hOut.impE (le_refl N)

/-- If `P (inst2 F g y) ≈ inst2 F g y` for all `g < N`, then `P (matAvg F N y m) ≈ matAvg F N y m`. -/
theorem matMul_matAvg_absorb_left (F : PTm 2) (P N y m : PTm n)
    (hAbs : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift P) (inst2 F (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m) (Syn.shift m))
        (inst2 F (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m))) :
    Γ ⊢[PRAAx] matEq (matMul P (matAvg F N y m) m m m) (matAvg F N y m) m m := by
  have hSum := matMul_matSum_absorb_left F P N y m hAbs
  have hSc := scaleMat_mul_left (Γ := Γ) (reciprocal (natCode N)) P (matSum F N y m) m m m
  exact matEq_trans hSc (scaleMat_congr_matEq (rationalEq_refl _) hSum)

/-- Summing a uniform trace upper bound `tr(D F(g, y)) ≤ U` over `g < N`. -/
theorem matTrace_mul_matSum_le (F : PTm 2) (D U N y m : PTm n)
    (hBound : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (matTrace (matMul (Syn.shift D) (inst2 F (var 0) (Syn.shift y))
        (Syn.shift m) (Syn.shift m) (Syn.shift m)) (Syn.shift m)) (Syn.shift U))) :
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul D (matSum F N y m) m m m) m)
      (multiply (natCode N) U) := by
  let D₁ := Syn.shift D
  let U₁ := Syn.shift U
  let N₁ := Syn.shift N
  let y₁ := Syn.shift y
  let m₁ := Syn.shift m
  let P : Fm PTm (n + 1) :=
    le (var 0) N₁ ⟶ rationalLE (matTrace (matMul D₁ (matSum F (var 0) y₁ m₁) m₁ m₁ m₁) m₁)
      (multiply (natCode (var 0)) U₁)
  have hP_QF : P.QF := ⟨le_QF _ _, le_QF _ _⟩
  have hAll : Γ ⊢[PRAAx] .all P := by
    refine PRA.qfInd P hP_QF ?_ ?_
    · simp only [P, D₁, U₁, N₁, y₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_matTrace,
        subst_matMul, subst_matSum, subst_multiply, subst_natCode, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift]
      refine .impI ?_
      have hL : (le zero N :: Γ) ⊢[PRAAx] rationalEq
          (matTrace (matMul D (matSum F zero y m) m m m) m) scalarZero :=
        rationalEq_of_eq ((matTrace_congr_matEq (matEq_trans (matMul_congr_right D m m m (matSum_zero F y m))
          (matMul_zero_right D m m m))).eqTrans (matTrace_zero m))
      have hR : (le zero N :: Γ) ⊢[PRAAx] rationalEq (multiply (natCode zero) U) scalarZero :=
        rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq natCode_zero_eq_scalarZero)
          (rationalEq_refl U)) (rationalEq_of_eq (multiply_zero_left U))
      exact rationalLE_of_rationalEq (rationalEq_symm hL) (rationalEq_symm hR) (reflexive scalarZero)
    · simp only [P, D₁, U₁, N₁, y₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_matTrace,
        subst_matMul, subst_matSum, subst_multiply, subst_natCode, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := le (succ t) N₁ :: P :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t N₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] rationalLE (matTrace (matMul D₁ (matSum F t y₁ m₁) m₁ m₁ m₁) m₁)
          (multiply (natCode t) U₁) :=
        Prf.hyp1.impE (le_of_lt ht)
      have hTerm : Δ ⊢[PRAAx] rationalLE (matTrace (matMul D₁ (inst2 F t y₁) m₁ m₁ m₁) m₁) U₁ :=
        ((hBound.allOpen.wk (ψ := P)).wk (ψ := le (succ t) N₁)).impE ht
      have hAddLe := add_monotone _ _ _ _ ih hTerm
      have hM : Δ ⊢[PRAAx] matEq (matMul D₁ (matSum F (succ t) y₁ m₁) m₁ m₁ m₁)
          (matAdd (matMul D₁ (matSum F t y₁ m₁) m₁ m₁ m₁) (matMul D₁ (inst2 F t y₁) m₁ m₁ m₁) m₁ m₁)
          m₁ m₁ :=
        matEq_trans (matMul_congr_right D₁ m₁ m₁ m₁ (matSum_succ F t y₁ m₁))
          (matMul_add_right D₁ (matSum F t y₁ m₁) (inst2 F t y₁) m₁ m₁ m₁)
      have hTrL : Δ ⊢[PRAAx]
          matTrace (matMul D₁ (matSum F (succ t) y₁ m₁) m₁ m₁ m₁) m₁ ≐
          add (matTrace (matMul D₁ (matSum F t y₁ m₁) m₁ m₁ m₁) m₁)
            (matTrace (matMul D₁ (inst2 F t y₁) m₁ m₁ m₁) m₁) :=
        (matTrace_congr_matEq hM).eqTrans (matTrace_add _ _ m₁)
      have hR_eq : Δ ⊢[PRAAx] rationalEq (add (multiply (natCode t) U₁) U₁)
          (multiply (natCode (succ t)) U₁) := by
        have s1 : Δ ⊢[PRAAx] rationalEq U₁ (multiply U₁ scalarOne) :=
          rationalEq_symm (rationalEq_trans (rationalEq_of_eq (multiply_one_right U₁))
            (rationalEq_recode U₁))
        have eLHS := rationalEq_add_congr (rationalEq_of_eq (multiply_commutative (natCode t) U₁)) s1
        have eDist : Δ ⊢[PRAAx]
            add (multiply U₁ (natCode t)) (multiply U₁ scalarOne) ≐
            multiply U₁ (add (natCode t) scalarOne) :=
          (multiply_add U₁ (natCode t) scalarOne).eqSymm
        have eNat : Δ ⊢[PRAAx] add (natCode t) scalarOne ≐ natCode (succ t) :=
          (natCode_add t one).eqTrans (natCode_congr (add_one_eq_succ t))
        have eRHS := (eDist.eqTrans (multiply_congr (.eqRefl U₁) eNat)).eqTrans
          (multiply_commutative U₁ (natCode (succ t)))
        exact rationalEq_trans eLHS (rationalEq_of_eq eRHS)
      exact rationalLE_of_rationalEq (rationalEq_of_eq hTrL.eqSymm) hR_eq hAddLe
  have hOut := hAll.allE N
  simp only [P, D₁, U₁, N₁, y₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_matTrace,
    subst_matMul, subst_matSum, subst_multiply, subst_natCode, Syn.subst_var, Syn.inst_zero,
    subst_inst_shift] at hOut
  exact hOut.impE (le_refl N)

/-- Averaging a uniform trace upper bound `tr(D F(g, y)) ≤ U` over `1 ≤ N` indices yields `tr(D matAvg) ≤ U`. -/
theorem matTrace_mul_matAvg_le (F : PTm 2) (D U N y m : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (hBound : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (matTrace (matMul (Syn.shift D) (inst2 F (var 0) (Syn.shift y))
        (Syn.shift m) (Syn.shift m) (Syn.shift m)) (Syn.shift m)) (Syn.shift U))) :
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul D (matAvg F N y m) m m m) m) U := by
  have hSum := matTrace_mul_matSum_le F D U N y m hBound
  have hNZ := natCode_nonzero_of_one_le hN
  have hRecPos := natCode_reciprocal_pos hN
  have hMul := multiply_monotone (reciprocal (natCode N)) _ _ (le_of_lt hRecPos) hSum
  have hL : Γ ⊢[PRAAx] matTrace (matMul D (matAvg F N y m) m m m) m ≐
      multiply (reciprocal (natCode N)) (matTrace (matMul D (matSum F N y m) m m m) m) :=
    (matTrace_congr_matEq (scaleMat_mul_left (reciprocal (natCode N)) D (matSum F N y m) m m m)).eqTrans
      (matTrace_scale (reciprocal (natCode N)) (matMul D (matSum F N y m) m m m) m)
  have hR : Γ ⊢[PRAAx] rationalEq (multiply (reciprocal (natCode N)) (multiply (natCode N) U)) U := by
    have e1 : Γ ⊢[PRAAx] multiply (reciprocal (natCode N)) (multiply (natCode N) U) ≐
        multiply (multiply (reciprocal (natCode N)) (natCode N)) U :=
      (multiply_associative (reciprocal (natCode N)) (natCode N) U).eqSymm
    have r2 := rationalEq_multiply_congr (rationalEq_of_eq (multiply_reciprocal_left (natCode N) hNZ))
      (rationalEq_refl U)
    have r3 : Γ ⊢[PRAAx] rationalEq (multiply scalarOne U) U :=
      rationalEq_trans (rationalEq_of_eq (multiply_one_left U)) (rationalEq_recode U)
    exact rationalEq_trans (rationalEq_of_eq e1) (rationalEq_trans r2 r3)
  exact rationalLE_of_rationalEq (rationalEq_of_eq hL.eqSymm) hR hMul

/-- Summing a uniform trace lower bound `L ≤ tr(F(g, y))` over `g < N`. -/
theorem matTrace_matSum_ge (F : PTm 2) (L N y m : PTm n)
    (hBound : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (Syn.shift L) (matTrace (inst2 F (var 0) (Syn.shift y)) (Syn.shift m)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode N) L) (matTrace (matSum F N y m) m) := by
  let L₁ := Syn.shift L
  let N₁ := Syn.shift N
  let y₁ := Syn.shift y
  let m₁ := Syn.shift m
  let P : Fm PTm (n + 1) :=
    le (var 0) N₁ ⟶ rationalLE (multiply (natCode (var 0)) L₁)
      (matTrace (matSum F (var 0) y₁ m₁) m₁)
  have hP_QF : P.QF := ⟨le_QF _ _, le_QF _ _⟩
  have hAll : Γ ⊢[PRAAx] .all P := by
    refine PRA.qfInd P hP_QF ?_ ?_
    · simp only [P, L₁, N₁, y₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_matTrace,
        subst_matSum, subst_multiply, subst_natCode, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift]
      refine .impI ?_
      have hL : (le zero N :: Γ) ⊢[PRAAx] rationalEq (multiply (natCode zero) L) scalarZero :=
        rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq natCode_zero_eq_scalarZero)
          (rationalEq_refl L)) (rationalEq_of_eq (multiply_zero_left L))
      have hR : (le zero N :: Γ) ⊢[PRAAx] rationalEq (matTrace (matSum F zero y m) m) scalarZero :=
        rationalEq_of_eq ((matTrace_congr_matEq (matSum_zero F y m)).eqTrans (matTrace_zero m))
      exact rationalLE_of_rationalEq (rationalEq_symm hL) (rationalEq_symm hR) (reflexive scalarZero)
    · simp only [P, L₁, N₁, y₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_matTrace,
        subst_matSum, subst_multiply, subst_natCode, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := le (succ t) N₁ :: P :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t N₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] rationalLE (multiply (natCode t) L₁) (matTrace (matSum F t y₁ m₁) m₁) :=
        Prf.hyp1.impE (le_of_lt ht)
      have hTerm : Δ ⊢[PRAAx] rationalLE L₁ (matTrace (inst2 F t y₁) m₁) :=
        ((hBound.allOpen.wk (ψ := P)).wk (ψ := le (succ t) N₁)).impE ht
      have hAddLe := add_monotone _ _ _ _ ih hTerm
      have hTrR : Δ ⊢[PRAAx] matTrace (matSum F (succ t) y₁ m₁) m₁ ≐
          add (matTrace (matSum F t y₁ m₁) m₁) (matTrace (inst2 F t y₁) m₁) :=
        (matTrace_congr_matEq (matSum_succ F t y₁ m₁)).eqTrans (matTrace_add _ _ m₁)
      have hL_eq : Δ ⊢[PRAAx] rationalEq (add (multiply (natCode t) L₁) L₁)
          (multiply (natCode (succ t)) L₁) := by
        have s1 : Δ ⊢[PRAAx] rationalEq L₁ (multiply L₁ scalarOne) :=
          rationalEq_symm (rationalEq_trans (rationalEq_of_eq (multiply_one_right L₁))
            (rationalEq_recode L₁))
        have eLHS := rationalEq_add_congr (rationalEq_of_eq (multiply_commutative (natCode t) L₁)) s1
        have eDist : Δ ⊢[PRAAx]
            add (multiply L₁ (natCode t)) (multiply L₁ scalarOne) ≐
            multiply L₁ (add (natCode t) scalarOne) :=
          (multiply_add L₁ (natCode t) scalarOne).eqSymm
        have eNat : Δ ⊢[PRAAx] add (natCode t) scalarOne ≐ natCode (succ t) :=
          (natCode_add t one).eqTrans (natCode_congr (add_one_eq_succ t))
        have eRHS := (eDist.eqTrans (multiply_congr (.eqRefl L₁) eNat)).eqTrans
          (multiply_commutative L₁ (natCode (succ t)))
        exact rationalEq_trans eLHS (rationalEq_of_eq eRHS)
      exact rationalLE_of_rationalEq hL_eq (rationalEq_of_eq hTrR.eqSymm) hAddLe
  have hOut := hAll.allE N
  simp only [P, L₁, N₁, y₁, m₁, Fm.subst_imp, subst_le, subst_rationalLE, subst_matTrace,
    subst_matSum, subst_multiply, subst_natCode, Syn.subst_var, Syn.inst_zero,
    subst_inst_shift] at hOut
  exact hOut.impE (le_refl N)

/-- Averaging a uniform trace lower bound `L ≤ tr(F(g, y))` over `1 ≤ N` indices yields `L ≤ tr(matAvg)`. -/
theorem matTrace_matAvg_ge (F : PTm 2) (L N y m : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (hBound : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (Syn.shift L) (matTrace (inst2 F (var 0) (Syn.shift y)) (Syn.shift m)))) :
    Γ ⊢[PRAAx] rationalLE L (matTrace (matAvg F N y m) m) := by
  have hSum := matTrace_matSum_ge F L N y m hBound
  have hNZ := natCode_nonzero_of_one_le hN
  have hRecPos := natCode_reciprocal_pos hN
  have hMul := multiply_monotone (reciprocal (natCode N)) _ _ (le_of_lt hRecPos) hSum
  have hL : Γ ⊢[PRAAx] rationalEq (multiply (reciprocal (natCode N)) (multiply (natCode N) L)) L := by
    have e1 : Γ ⊢[PRAAx] multiply (reciprocal (natCode N)) (multiply (natCode N) L) ≐
        multiply (multiply (reciprocal (natCode N)) (natCode N)) L :=
      (multiply_associative (reciprocal (natCode N)) (natCode N) L).eqSymm
    have r2 := rationalEq_multiply_congr (rationalEq_of_eq (multiply_reciprocal_left (natCode N) hNZ))
      (rationalEq_refl L)
    have r3 : Γ ⊢[PRAAx] rationalEq (multiply scalarOne L) L :=
      rationalEq_trans (rationalEq_of_eq (multiply_one_left L)) (rationalEq_recode L)
    exact rationalEq_trans (rationalEq_of_eq e1) (rationalEq_trans r2 r3)
  have hR : Γ ⊢[PRAAx] matTrace (matAvg F N y m) m ≐
      multiply (reciprocal (natCode N)) (matTrace (matSum F N y m) m) :=
    matTrace_scale (reciprocal (natCode N)) (matSum F N y m) m
  exact rationalLE_of_rationalEq hL (rationalEq_of_eq hR.eqSymm) hMul

/-! ## Section 2: Primitive-Recursive Greedy Block-Absorption Selector (`greedyBlocks`) -/

private def rationalLEB {k : ℕ} (a b : PTm k) : BFm k :=
  BFm.le (RationalArgmin.left a b) (RationalArgmin.left b a)

private theorem formula_rationalLEB {k : ℕ} (a b : PTm k) :
    formula (rationalLEB a b) = rationalLE a b := rfl

private theorem absorbBasis_congr {G G' V₀ V₀' W W' m m' r₀ r₀' t t' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hV₀ : Γ ⊢[PRAAx] V₀ ≐ V₀') (hW : Γ ⊢[PRAAx] W ≐ W')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hr₀ : Γ ⊢[PRAAx] r₀ ≐ r₀') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] absorbBasis G V₀ W m r₀ t ≐ absorbBasis G' V₀' W' m' r₀' t' := by
  ipra_congr (absorbBasis (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hG, hV₀, hW, hm, hr₀, ht] using [subst_absorbBasis, vec6_5]

private theorem absorbRank_congr {G G' V₀ V₀' W W' m m' r₀ r₀' t t' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hV₀ : Γ ⊢[PRAAx] V₀ ≐ V₀') (hW : Γ ⊢[PRAAx] W ≐ W')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hr₀ : Γ ⊢[PRAAx] r₀ ≐ r₀') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] absorbRank G V₀ W m r₀ t ≐ absorbRank G' V₀' W' m' r₀' t' := by
  ipra_congr (absorbRank (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hG, hV₀, hW, hm, hr₀, ht] using [subst_absorbRank, vec6_5]

private theorem absorbGain_congr {G G' V₀ V₀' W W' m m' r₀ r₀' t t' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hV₀ : Γ ⊢[PRAAx] V₀ ≐ V₀') (hW : Γ ⊢[PRAAx] W ≐ W')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hr₀ : Γ ⊢[PRAAx] r₀ ≐ r₀') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] absorbGain G V₀ W m r₀ t ≐ absorbGain G' V₀' W' m' r₀' t' := by
  ipra_congr (absorbGain (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hG, hV₀, hW, hm, hr₀, ht] using [subst_absorbGain, vec6_5]

private theorem absorbIdx_congr {G G' V₀ V₀' W W' m m' r₀ r₀' t t' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hV₀ : Γ ⊢[PRAAx] V₀ ≐ V₀') (hW : Γ ⊢[PRAAx] W ≐ W')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hr₀ : Γ ⊢[PRAAx] r₀ ≐ r₀') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] absorbIdx G V₀ W m r₀ t ≐ absorbIdx G' V₀' W' m' r₀' t' := by
  ipra_congr (absorbIdx (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hG, hV₀, hW, hm, hr₀, ht] using [subst_absorbIdx, vec6_5]

private theorem kernelCompBasis_congr {G G' V₀ V₀' W W' m m' r₀ r₀' t t' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hV₀ : Γ ⊢[PRAAx] V₀ ≐ V₀') (hW : Γ ⊢[PRAAx] W ≐ W')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hr₀ : Γ ⊢[PRAAx] r₀ ≐ r₀') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] kernelCompBasis G V₀ W m r₀ t ≐ kernelCompBasis G' V₀' W' m' r₀' t' := by
  ipra_congr (kernelCompBasis (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hG, hV₀, hW, hm, hr₀, ht] using [subst_kernelCompBasis, vec6_5]

private theorem kernelCompProj_congr {G G' V₀ V₀' W W' m m' r₀ r₀' t t' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hV₀ : Γ ⊢[PRAAx] V₀ ≐ V₀') (hW : Γ ⊢[PRAAx] W ≐ W')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hr₀ : Γ ⊢[PRAAx] r₀ ≐ r₀') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] kernelCompProj G V₀ W m r₀ t ≐ kernelCompProj G' V₀' W' m' r₀' t' := by
  ipra_congr (kernelCompProj (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hG, hV₀, hW, hm, hr₀, ht] using [subst_kernelCompProj, vec6_5]

private theorem colVec_subMat_zero (W m k c : PTm n) (hc : Γ ⊢[PRAAx] lt c k) :
    Γ ⊢[PRAAx] matEq (colVec (subMat W zero zero m k) m c) (colVec W m c) m one := by
  refine matEq_intro _ _ m one ?_
  let W₂ := Syn.shift (Syn.shift W)
  let m₂ := Syn.shift (Syn.shift m)
  let k₂ := Syn.shift (Syn.shift k)
  let c₂ := Syn.shift (Syn.shift c)
  let r : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j one :: lt r m₂ :: (Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j one := Prf.hyp0
  have hj0 : Δ ⊢[PRAAx] j ≐ zero := lt_one_eq_zero hj
  have hcWk : Δ ⊢[PRAAx] lt c₂ k₂ := by
    simpa only [c₂, k₂, Fm.shift, subst_lt, subst_shift_fn] using hc.shift.shift.wk.wk
  have hL : Δ ⊢[PRAAx] cell (colVec (subMat W₂ zero zero m₂ k₂) m₂ c₂) r j ≐
      cell (subMat W₂ zero zero m₂ k₂) r c₂ :=
    (cell_congr (.eqRefl _) (.eqRefl r) hj0).eqTrans (colVec_at (subMat W₂ zero zero m₂ k₂) m₂ c₂ r hr)
  have hS : Δ ⊢[PRAAx] cell (subMat W₂ zero zero m₂ k₂) r c₂ ≐ cell W₂ r c₂ :=
    subMat_zero_at W₂ m₂ k₂ r c₂ hr hcWk
  have hR : Δ ⊢[PRAAx] cell (colVec W₂ m₂ c₂) r j ≐ cell W₂ r c₂ :=
    (cell_congr (.eqRefl _) (.eqRefl r) hj0).eqTrans (colVec_at W₂ m₂ c₂ r hr)
  simpa only [Δ, W₂, m₂, k₂, c₂, r, j, Syn.shift, subst_colVec, subst_subMat, one,
    PTm.subst_succ, PTm.subst_zero, List.map_map] using rationalEq_of_eq ((hL.eqTrans hS).eqTrans hR.eqSymm)

/-- Packed fixed parameters `(G, m, N, k, y)` for `greedyBlocks`. -/
def greedyParam (G N m k y : PTm n) : PTm n :=
  pairT (pairT G m) (pairT (pairT N k) y)

/-- Score body `(g, ((V, r), greedyParam G N m k y)) ↦ k ∸ absorbGain G V (W g y) m r k`. -/
def greedyScoreBody (W : PTm 2) : PTm 2 :=
  let g := var 0
  let state := fstT (var 1)
  let param := sndT (var 1)
  let V := fstT state
  let r := sndT state
  let G := fstT (fstT param)
  let m := sndT (fstT param)
  let k := sndT (fstT (sndT param))
  let y := sndT (sndT param)
  monus k (absorbGain G V (inst2 W g y) m r k)

/-- Least index `g < N` maximizing `absorbGain G V (inst2 W g y) m r k`. -/
def greedyPick (W : PTm 2) (G V r N m k y : PTm n) : PTm n :=
  argmin (greedyScoreBody W) (monus N one) (pairT (pairT V r) (greedyParam G N m k y))

private def greedyBase : PTm 1 :=
  pairT (pairT (zeroMat (sndT (fstT (var 0))) zero) zero) zero

private def greedyStep (W : PTm 2) : PTm 3 :=
  let V := fstT (fstT (var 1))
  let r := sndT (fstT (var 1))
  let hist := sndT (var 1)
  let G := fstT (fstT (var 2))
  let m := sndT (fstT (var 2))
  let N := fstT (fstT (sndT (var 2)))
  let k := sndT (fstT (sndT (var 2)))
  let y := sndT (sndT (var 2))
  let g := greedyPick W G V r N m k y
  let Wg := inst2 W g y
  pairT (pairT (absorbBasis G V Wg m r k) (absorbRank G V Wg m r k)) (pairT hist g)

/-- Primitive-recursive operator for `greedyBlocks`. -/
def greedyF (W : PTm 2) : PR 2 := rec2 greedyBase (greedyStep W)

/-- Packed `(V_t, r_t, hist_t)` after `t` greedy absorption steps from the zero basis. -/
def greedyBlocks (W : PTm 2) (G N m k y t : PTm n) : PTm n :=
  ap2 (greedyF W) t (greedyParam G N m k y)

/-- Orthonormal basis accumulated after `t` greedy steps. -/
def greedyBasis (W : PTm 2) (G N m k y t : PTm n) : PTm n :=
  fstT (fstT (greedyBlocks W G N m k y t))

/-- Subspace rank accumulated after `t` greedy steps. -/
def greedyRank (W : PTm 2) (G N m k y t : PTm n) : PTm n :=
  sndT (fstT (greedyBlocks W G N m k y t))

/-- Packed history of chosen block indices after `t` greedy steps. -/
def greedyHist (W : PTm 2) (G N m k y t : PTm n) : PTm n :=
  sndT (greedyBlocks W G N m k y t)

/-- Body `(t, greedyParam G N m k y) ↦ greedyRank W G N m k y t` for sequence bounds. -/
def greedyRankBody (W : PTm 2) : PTm 2 :=
  sndT (fstT (ap2 (greedyF W) (var 0) (var 1)))

/-- Orthogonal projector onto the span of the first `k` columns of `W` in metric `G`. -/
def blockProj (G W m k : PTm n) : PTm n :=
  kernelCompProj G (zeroMat m zero) W m zero k

ipra_subst greedyParam [subst_pairT]
ipra_subst greedyPick [subst_argmin, PTm.subst_monus, one, PTm.subst_succ, PTm.subst_zero,
  subst_pairT, subst_greedyParam]
ipra_subst greedyBlocks [subst_ap2, subst_greedyParam]
ipra_subst greedyBasis [subst_fstT, subst_greedyBlocks]
ipra_subst greedyRank [subst_sndT, subst_fstT, subst_greedyBlocks]
ipra_subst greedyHist [subst_sndT, subst_greedyBlocks]
ipra_subst blockProj [subst_kernelCompProj, subst_zeroMat]

private theorem congr_metricGram {G G' V V' m m' r r' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hV : Γ ⊢[PRAAx] V ≐ V')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] metricGram G V m r ≐ metricGram G' V' m' r' := by
  ipra_congr (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hG, hV, hm, hr] using [subst_metricGram]

theorem greedyBlocks_congr (W : PTm 2) {G G' N N' m m' k k' y y' t t' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hN : Γ ⊢[PRAAx] N ≐ N') (hm : Γ ⊢[PRAAx] m ≐ m')
    (hk : Γ ⊢[PRAAx] k ≐ k') (hy : Γ ⊢[PRAAx] y ≐ y') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] greedyBlocks W G N m k y t ≐ greedyBlocks W G' N' m' k' y' t' := by
  ipra_congr (greedyBlocks W (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hG, hN, hm, hk, hy, ht] using [subst_greedyBlocks, vec6_5]

private theorem inst2_greedyScoreBody (W : PTm 2) (g G V r N m k y : PTm n) :
    Γ ⊢[PRAAx] inst2 (greedyScoreBody W) g (pairT (pairT V r) (greedyParam G N m k y)) ≐
      monus k (absorbGain G V (inst2 W g y) m r k) := by
  let x : PTm n := pairT (pairT V r) (greedyParam G N m k y)
  have hSimp : inst2 (greedyScoreBody W) g x =
      monus (sndT (fstT (sndT (sndT x))))
        (absorbGain (fstT (fstT (sndT x))) (fstT (fstT x))
          (inst2 W g (sndT (sndT (sndT x)))) (sndT (fstT (sndT x))) (sndT (fstT x))
          (sndT (fstT (sndT (sndT x))))) := by
    rw [show inst2 (greedyScoreBody W) g x = Syn.subst ![g, x] (greedyScoreBody W) from rfl,
      greedyScoreBody]
    simp only [PTm.subst_monus, subst_absorbGain, subst_inst2, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hSimp]
  have hState : Γ ⊢[PRAAx] fstT x ≐ pairT V r := fst_pair _ _
  have hParam : Γ ⊢[PRAAx] sndT x ≐ greedyParam G N m k y := snd_pair _ _
  have hV : Γ ⊢[PRAAx] fstT (fstT x) ≐ V := (congrFst hState).eqTrans (fst_pair V r)
  have hr : Γ ⊢[PRAAx] sndT (fstT x) ≐ r := (congrSnd hState).eqTrans (snd_pair V r)
  have hGm : Γ ⊢[PRAAx] fstT (sndT x) ≐ pairT G m := (congrFst hParam).eqTrans (fst_pair _ _)
  have hNky : Γ ⊢[PRAAx] sndT (sndT x) ≐ pairT (pairT N k) y := (congrSnd hParam).eqTrans (snd_pair _ _)
  have hG : Γ ⊢[PRAAx] fstT (fstT (sndT x)) ≐ G := (congrFst hGm).eqTrans (fst_pair G m)
  have hm : Γ ⊢[PRAAx] sndT (fstT (sndT x)) ≐ m := (congrSnd hGm).eqTrans (snd_pair G m)
  have hNk : Γ ⊢[PRAAx] fstT (sndT (sndT x)) ≐ pairT N k := (congrFst hNky).eqTrans (fst_pair _ _)
  have hy : Γ ⊢[PRAAx] sndT (sndT (sndT x)) ≐ y := (congrSnd hNky).eqTrans (snd_pair _ _)
  have hk : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT x))) ≐ k := (congrSnd hNk).eqTrans (snd_pair N k)
  exact congrMonus hk (absorbGain_congr hG hV (congrInst2 W (.eqRefl g) hy) hm hr hk)

theorem greedyPick_in_range (W : PTm 2) {G V r N m k y : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (greedyPick W G V r N m k y) N := by
  have hSpec := (argmin_spec (Γ := Γ) (greedyScoreBody W) (monus N one)
    (pairT (pairT V r) (greedyParam G N m k y))).andE₁
  have hSucc : Γ ⊢[PRAAx] succ (monus N one) ≐ N := by
    have e1 := eq_add_of_le hN
    exact ((add_one_eq_succ (monus N one)).eqSymm.eqTrans (add_comm (monus N one) one)).eqTrans
      e1.eqSymm
  exact le_congr (.eqRefl _) hSucc (LeanProofs.IPRA.Order.lt_succ_of_le hSpec)

theorem greedyPick_maximal_gain (W : PTm 2) {G V r N m k y g : PTm n}
    (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] le (absorbGain G V (inst2 W g y) m r k)
      (absorbGain G V (inst2 W (greedyPick W G V r N m k y) y) m r k) := by
  let x : PTm n := pairT (pairT V r) (greedyParam G N m k y)
  let pick := greedyPick W G V r N m k y
  have hN : Γ ⊢[PRAAx] le one N := le_trans (LeanProofs.IPRA.Order.lt_succ_of_le (zero_le g)) hg
  have hSucc : Γ ⊢[PRAAx] succ (monus N one) ≐ N := by
    have e1 := eq_add_of_le hN
    exact ((add_one_eq_succ (monus N one)).eqSymm.eqTrans (add_comm (monus N one) one)).eqTrans
      e1.eqSymm
  have hgLe : Γ ⊢[PRAAx] le g (monus N one) :=
    LeanProofs.IPRA.Order.le_of_lt_succ (le_congr (.eqRefl _) hSucc.eqSymm hg)
  have hMin := argmin_minimal (Γ := Γ) (greedyScoreBody W) hgLe (x := x)
  have hPickEq := inst2_greedyScoreBody (Γ := Γ) W pick G V r N m k y
  have hgEq := inst2_greedyScoreBody (Γ := Γ) W g G V r N m k y
  have hMonusLe : Γ ⊢[PRAAx] le (monus k (absorbGain G V (inst2 W pick y) m r k))
      (monus k (absorbGain G V (inst2 W g y) m r k)) :=
    le_congr hPickEq hgEq hMin
  have hBoundPick := absorbGain_le_cols (Γ := Γ) G V (inst2 W pick y) m r k
  have hBoundG := absorbGain_le_cols (Γ := Γ) G V (inst2 W g y) m r k
  have eG := eq_add_of_le hBoundG
  have ePick := eq_add_of_le hBoundPick
  have hStep1 : Γ ⊢[PRAAx] le (absorbGain G V (inst2 W g y) m r k + monus k (absorbGain G V (inst2 W pick y) m r k))
      (absorbGain G V (inst2 W g y) m r k + monus k (absorbGain G V (inst2 W g y) m r k)) :=
    add_le_add_left _ hMonusLe
  have hStep2 : Γ ⊢[PRAAx] le (monus k (absorbGain G V (inst2 W pick y) m r k) + absorbGain G V (inst2 W g y) m r k)
      (monus k (absorbGain G V (inst2 W pick y) m r k) + absorbGain G V (inst2 W pick y) m r k) :=
    le_congr (add_comm _ _) (add_comm _ _)
      (le_congr (.eqRefl _) (eG.eqSymm.eqTrans ePick) hStep1)
  exact ipra_le_of_add_le_add_left hStep2

theorem greedyBasis_zero (W : PTm 2) (G N m k y : PTm n) :
    Γ ⊢[PRAAx] greedyBasis W G N m k y zero ≐ zeroMat m zero := by
  have hRec := rec2_zero (Γ := Γ) greedyBase (greedyStep W) (greedyParam G N m k y)
  simp only [greedyBase, subst_pairT, subst_zeroMat, subst_sndT, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, PTm.subst_zero] at hRec
  have hBase : Γ ⊢[PRAAx] greedyBlocks W G N m k y zero ≐
      pairT (pairT (zeroMat (sndT (fstT (greedyParam G N m k y))) zero) zero) zero := hRec
  have hm : Γ ⊢[PRAAx] sndT (fstT (greedyParam G N m k y)) ≐ m :=
    (congrSnd (fst_pair _ _)).eqTrans (snd_pair G m)
  exact (congrFst ((congrFst hBase).eqTrans (fst_pair _ _))).eqTrans
    ((fst_pair _ _).eqTrans (by
      ipra_congr (zeroMat (var 0) zero : PTm 1) with [hm] using [subst_zeroMat, PTm.subst_zero]))

theorem greedyRank_zero (W : PTm 2) (G N m k y : PTm n) :
    Γ ⊢[PRAAx] greedyRank W G N m k y zero ≐ zero := by
  have hRec := rec2_zero (Γ := Γ) greedyBase (greedyStep W) (greedyParam G N m k y)
  simp only [greedyBase, subst_pairT, subst_zeroMat, subst_sndT, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, PTm.subst_zero] at hRec
  exact (congrSnd ((congrFst hRec).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)

theorem greedyHist_zero (W : PTm 2) (G N m k y : PTm n) :
    Γ ⊢[PRAAx] greedyHist W G N m k y zero ≐ zero := by
  have hRec := rec2_zero (Γ := Γ) greedyBase (greedyStep W) (greedyParam G N m k y)
  simp only [greedyBase, subst_pairT, subst_zeroMat, subst_sndT, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, PTm.subst_zero] at hRec
  exact (congrSnd hRec).eqTrans (snd_pair _ _)

private theorem greedyBlocks_succ_eq (W : PTm 2) (G N m k y t : PTm n) :
    let V := greedyBasis W G N m k y t
    let r := greedyRank W G N m k y t
    let h := greedyHist W G N m k y t
    let g := greedyPick W G V r N m k y
    Γ ⊢[PRAAx] greedyBlocks W G N m k y (succ t) ≐
      pairT (pairT (absorbBasis G V (inst2 W g y) m r k) (absorbRank G V (inst2 W g y) m r k))
        (pairT h g) := by
  intro V r h g
  have hRec := rec2_succ (Γ := Γ) greedyBase (greedyStep W) t (greedyParam G N m k y)
  let p := greedyParam G N m k y
  let prev := greedyBlocks W G N m k y t
  have hG : Γ ⊢[PRAAx] fstT (fstT p) ≐ G := (congrFst (fst_pair _ _)).eqTrans (fst_pair G m)
  have hm : Γ ⊢[PRAAx] sndT (fstT p) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair G m)
  have hNky : Γ ⊢[PRAAx] sndT p ≐ pairT (pairT N k) y := snd_pair _ _
  have hN : Γ ⊢[PRAAx] fstT (fstT (sndT p)) ≐ N :=
    (congrFst ((congrFst hNky).eqTrans (fst_pair _ _))).eqTrans (fst_pair N k)
  have hk : Γ ⊢[PRAAx] sndT (fstT (sndT p)) ≐ k :=
    (congrSnd ((congrFst hNky).eqTrans (fst_pair _ _))).eqTrans (snd_pair N k)
  have hy : Γ ⊢[PRAAx] sndT (sndT p) ≐ y := (congrSnd hNky).eqTrans (snd_pair _ _)
  simp only [greedyStep, greedyPick, greedyParam, subst_pairT, subst_absorbBasis, subst_absorbRank,
    subst_inst2, subst_argmin, PTm.subst_monus, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one, PTm.subst_succ, PTm.subst_zero] at hRec
  have hgEq : Γ ⊢[PRAAx] argmin (greedyScoreBody W) (monus (fstT (fstT (sndT p))) one)
      (pairT (pairT (fstT (fstT prev)) (sndT (fstT prev)))
        (pairT (pairT (fstT (fstT p)) (sndT (fstT p)))
          (pairT (pairT (fstT (fstT (sndT p))) (sndT (fstT (sndT p)))) (sndT (sndT p))))) ≐ g := by
    have hp' : Γ ⊢[PRAAx]
        pairT (pairT (fstT (fstT p)) (sndT (fstT p)))
          (pairT (pairT (fstT (fstT (sndT p))) (sndT (fstT (sndT p)))) (sndT (sndT p))) ≐ p :=
      pairT_congr (pairT_congr hG hm) (pairT_congr (pairT_congr hN hk) hy)
    have hV : Γ ⊢[PRAAx] fstT (fstT prev) ≐ V := .eqRefl V
    have hr : Γ ⊢[PRAAx] sndT (fstT prev) ≐ r := .eqRefl r
    have hArg := pairT_congr (pairT_congr hV hr) hp'
    change Γ ⊢[PRAAx] _ ≐ argmin (greedyScoreBody W) (monus N one) (pairT (pairT V r) p)
    ipra_congr (argmin (greedyScoreBody W) (monus (var 0) one) (var 1) : PTm 2)
      with [hN, hArg] using [subst_argmin, PTm.subst_monus, one, PTm.subst_succ, PTm.subst_zero]
  have hWg : Γ ⊢[PRAAx]
      inst2 W (argmin (greedyScoreBody W) (monus (fstT (fstT (sndT p))) one)
        (pairT (pairT (fstT (fstT prev)) (sndT (fstT prev)))
          (pairT (pairT (fstT (fstT p)) (sndT (fstT p)))
            (pairT (pairT (fstT (fstT (sndT p))) (sndT (fstT (sndT p)))) (sndT (sndT p))))))
        (sndT (sndT p)) ≐ inst2 W g y :=
    congrInst2 W hgEq hy
  have hB := absorbBasis_congr hG (.eqRefl V) hWg hm (.eqRefl r) hk
  have hR := absorbRank_congr hG (.eqRefl V) hWg hm (.eqRefl r) hk
  have hPair := pairT_congr (pairT_congr hB hR) (pairT_congr (.eqRefl h) hgEq)
  exact hRec.eqTrans hPair

theorem greedyBasis_succ (W : PTm 2) (G N m k y t : PTm n) :
    let V := greedyBasis W G N m k y t
    let r := greedyRank W G N m k y t
    let g := greedyPick W G V r N m k y
    Γ ⊢[PRAAx] greedyBasis W G N m k y (succ t) ≐ absorbBasis G V (inst2 W g y) m r k :=
  (congrFst ((congrFst (greedyBlocks_succ_eq W G N m k y t)).eqTrans (fst_pair _ _))).eqTrans
    (fst_pair _ _)

theorem greedyRank_succ (W : PTm 2) (G N m k y t : PTm n) :
    let V := greedyBasis W G N m k y t
    let r := greedyRank W G N m k y t
    let g := greedyPick W G V r N m k y
    Γ ⊢[PRAAx] greedyRank W G N m k y (succ t) ≐ absorbRank G V (inst2 W g y) m r k :=
  (congrSnd ((congrFst (greedyBlocks_succ_eq W G N m k y t)).eqTrans (fst_pair _ _))).eqTrans
    (snd_pair _ _)

theorem greedyHist_succ (W : PTm 2) (G N m k y t : PTm n) :
    let V := greedyBasis W G N m k y t
    let r := greedyRank W G N m k y t
    let g := greedyPick W G V r N m k y
    Γ ⊢[PRAAx] greedyHist W G N m k y (succ t) ≐ pairT (greedyHist W G N m k y t) g :=
  (congrSnd (greedyBlocks_succ_eq W G N m k y t)).eqTrans (snd_pair _ _)

theorem inst2_greedyRankBody (W : PTm 2) (G N m k y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (greedyRankBody W) t (greedyParam G N m k y) ≐ greedyRank W G N m k y t := by
  simp only [greedyRankBody, greedyRank, greedyBlocks, inst2, subst_sndT, subst_fstT, subst_ap2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

/-- If `V₀` and the first `k` columns of `W` lie inside `G`-orthogonal projector `Pamb`,
then so do `absorbBasis`, its `metricProjector`, and `kernelCompProj`. -/
theorem absorb_in_subspace (G Pamb V₀ W m r₀ k : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀)
    (_hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hPambV₀ : Γ ⊢[PRAAx] matEq (matMul Pamb V₀ m m r₀) V₀ m r₀)
    (hPambW : Γ ⊢[PRAAx] matEq (matMul Pamb (subMat W zero zero m k) m m k) (subMat W zero zero m k) m k) :
    let V := absorbBasis G V₀ W m r₀ k
    let r := absorbRank G V₀ W m r₀ k
    let C := kernelCompProj G V₀ W m r₀ k
    Γ ⊢[PRAAx] matEq (matMul Pamb V m m r) V m r ⋏
      matEq (matMul Pamb (metricProjector G V m r) m m m) (metricProjector G V m r) m m ⋏
      matEq (matMul Pamb C m m m) C m m := by
  intro V r C
  have hAbs := absorbCols_kernel_complement G V₀ W m r₀ k hGsym hGpos hPos0
  have hrEq : Γ ⊢[PRAAx] r ≐ r₀ + absorbGain G V₀ W m r₀ k := hAbs.andE₂.andE₂.andE₁
  have hPrefix := hAbs.andE₂.andE₂.andE₂.andE₁
  have hCeq := hAbs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hIdx := hAbs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hPambV : Γ ⊢[PRAAx] matEq (matMul Pamb V m m r) V m r := by
    refine colVecs_eq_imp_matEq ?_
    refine .allI (.impI ?_)
    let j : PTm (n + 1) := var 0
    let Pamb₁ := Syn.shift Pamb
    let V₁ := Syn.shift V
    let V₀₁ := Syn.shift V₀
    let W₁ := Syn.shift W
    let m₁ := Syn.shift m
    let r₀₁ := Syn.shift r₀
    let r₁ := Syn.shift r
    let k₁ := Syn.shift k
    let idx₁ := Syn.shift (absorbIdx G V₀ W m r₀ k)
    let gain₁ := Syn.shift (absorbGain G V₀ W m r₀ k)
    let Δ := lt j r₁ :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j r₁ := Prf.hyp0
    have hMulCol := matMul_colVec Pamb₁ V₁ m₁ m₁ r₁ hj
    have hStep : Δ ⊢[PRAAx] matEq (colVec (matMul Pamb₁ V₁ m₁ m₁ r₁) m₁ j)
        (colVec V₁ m₁ j) m₁ one := by
      refine .orE (lt_or_le j r₀₁) ?_ ?_
      · let Δ₁ := lt j r₀₁ :: Δ
        have hj0 : Δ₁ ⊢[PRAAx] lt j r₀₁ := Prf.hyp0
        have hVcol : Δ₁ ⊢[PRAAx] matEq (colVec V₁ m₁ j) (colVec V₀₁ m₁ j) m₁ one := by
          have hSubV := colVec_subMat_zero (Γ := Δ₁) V₁ m₁ r₀₁ j hj0
          have hPre : Δ₁ ⊢[PRAAx] matEq (subMat V₁ zero zero m₁ r₀₁) V₀₁ m₁ r₀₁ := by
            simpa only [V₁, V₀₁, m₁, r₀₁, Fm.shift, subst_matEq, subst_subMat, PTm.subst_zero,
              subst_shift_fn] using hPrefix.shift.wk.wk
          exact matEq_trans (matEq_symm hSubV) (colVec_congr_matEq hPre hj0)
        have hMul0 := matMul_colVec Pamb₁ V₀₁ m₁ m₁ r₀₁ hj0
        have hIn0 : Δ₁ ⊢[PRAAx] matEq (matMul Pamb₁ V₀₁ m₁ m₁ r₀₁) V₀₁ m₁ r₀₁ := by
          simpa only [Pamb₁, V₀₁, m₁, r₀₁, Fm.shift, subst_matEq, subst_matMul,
            subst_shift_fn] using hPambV₀.shift.wk.wk
        exact matEq_trans hMulCol.wk
          (matEq_trans (matMul_congr_right Pamb₁ m₁ m₁ one hVcol)
            (matEq_trans (matEq_symm hMul0)
              (matEq_trans (colVec_congr_matEq hIn0 hj0) (matEq_symm hVcol))))
      · let Δ₂ := le r₀₁ j :: Δ
        have hjGe : Δ₂ ⊢[PRAAx] le r₀₁ j := Prf.hyp0
        have hjWk : Δ₂ ⊢[PRAAx] lt j r₁ := hj.wk
        let i : PTm (n + 1) := monus j r₀₁
        have hij : Δ₂ ⊢[PRAAx] r₀₁ + i ≐ j := (eq_add_of_le hjGe).eqSymm
        have hrEqWk : Δ₂ ⊢[PRAAx] r₁ ≐ r₀₁ + gain₁ := by
          simpa only [r₁, r₀₁, gain₁, Fm.shift, Fm.subst_eq, PTm.subst_add, subst_shift_fn] using
            hrEq.shift.wk.wk
        have hiLt : Δ₂ ⊢[PRAAx] lt i gain₁ := by
          have hSum : Δ₂ ⊢[PRAAx] lt (r₀₁ + i) (r₀₁ + gain₁) :=
            le_congr (congrSucc hij.eqSymm) hrEqWk hjWk
          have hS1 : Δ₂ ⊢[PRAAx] le (r₀₁ + succ i) (r₀₁ + gain₁) :=
            le_congr (by ipra_ring) (.eqRefl _) hSum
          exact ipra_le_of_add_le_add_left hS1
        have hIdxAll : Δ₂ ⊢[PRAAx] .all (lt (var 0) (Syn.shift gain₁) ⟶
            lt (cell (Syn.shift idx₁) zero (var 0)) (Syn.shift k₁) ⋏
            matEq (colVec (Syn.shift V₁) (Syn.shift m₁) (Syn.shift r₀₁ + var 0))
              (colVec (Syn.shift W₁) (Syn.shift m₁) (cell (Syn.shift idx₁) zero (var 0)))
              (Syn.shift m₁) one) := by
          simpa only [V₁, W₁, m₁, r₀₁, idx₁, gain₁, k₁, absorbIdxMatch, Fm.shift, Fm.subst_all,
            Fm.subst_imp, Fm.subst_and, subst_lt, subst_matEq, subst_colVec, subst_cell,
            PTm.subst_add, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero,
            PTm.subst_zero, one, PTm.subst_succ] using hIdx.shift.wk.wk
        have hIdxInst := hIdxAll.allE i
        simp only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_matEq, subst_colVec, subst_cell,
          PTm.subst_add, Syn.subst_var, Syn.inst_zero, subst_inst_shift, one, PTm.subst_succ,
          PTm.subst_zero] at hIdxInst
        have hIdxPair := hIdxInst.impE hiLt
        have hdLt : Δ₂ ⊢[PRAAx] lt (cell idx₁ zero i) k₁ := hIdxPair.andE₁
        have hColW : Δ₂ ⊢[PRAAx] matEq (colVec V₁ m₁ j) (colVec W₁ m₁ (cell idx₁ zero i)) m₁ one :=
          matEq_trans (colVec_congr_eq (m₁ := m₁) hij.eqSymm) hIdxPair.andE₂
        have hSubW := colVec_subMat_zero (Γ := Δ₂) W₁ m₁ k₁ (cell idx₁ zero i) hdLt
        have hVW : Δ₂ ⊢[PRAAx] matEq (colVec V₁ m₁ j)
            (colVec (subMat W₁ zero zero m₁ k₁) m₁ (cell idx₁ zero i)) m₁ one :=
          matEq_trans hColW (matEq_symm hSubW)
        have hMulW := matMul_colVec Pamb₁ (subMat W₁ zero zero m₁ k₁) m₁ m₁ k₁ hdLt
        have hInW : Δ₂ ⊢[PRAAx] matEq (matMul Pamb₁ (subMat W₁ zero zero m₁ k₁) m₁ m₁ k₁)
            (subMat W₁ zero zero m₁ k₁) m₁ k₁ := by
          simpa only [Pamb₁, W₁, m₁, k₁, Fm.shift, subst_matEq, subst_matMul, subst_subMat,
            PTm.subst_zero, subst_shift_fn] using hPambW.shift.wk.wk
        exact matEq_trans hMulCol.wk
          (matEq_trans (matMul_congr_right Pamb₁ m₁ m₁ one hVW)
            (matEq_trans (matEq_symm hMulW)
              (matEq_trans (colVec_congr_matEq hInW hdLt)
                (matEq_symm hVW))))
    have hMulShift : Syn.shift (matMul Pamb V m m r) = matMul Pamb₁ V₁ m₁ m₁ r₁ := by
      simp only [Pamb₁, V₁, m₁, r₁, Syn.shift, subst_matMul]
    rw [hMulShift]
    exact hStep
  have hPambPV : Γ ⊢[PRAAx] matEq (matMul Pamb (metricProjector G V m r) m m m)
      (metricProjector G V m r) m m := by
    unfold metricProjector
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Pamb V (ratInv (metricGram G V m r) r) m m r r)
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left (ratInv (metricGram G V m r) r) m r r hPambV
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb (matMul V (ratInv (metricGram G V m r) r) m r r) (transpose V m r) m m r m
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb (matMul (matMul V (ratInv (metricGram G V m r) r) m r r)
      (transpose V m r) m r m) G m m m m
    exact matEq_trans (matEq_symm p3)
      (matMul_congr_left G m m m
        (matEq_trans (matEq_symm p2) (matMul_congr_left (transpose V m r) m r m (matEq_trans q2 q3))))
  have hPambPV₀ : Γ ⊢[PRAAx] matEq (matMul Pamb (metricProjector G V₀ m r₀) m m m)
      (metricProjector G V₀ m r₀) m m := by
    unfold metricProjector
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Pamb V₀ (ratInv (metricGram G V₀ m r₀) r₀) m m r₀ r₀)
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left (ratInv (metricGram G V₀ m r₀) r₀) m r₀ r₀ hPambV₀
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb (matMul V₀ (ratInv (metricGram G V₀ m r₀) r₀) m r₀ r₀) (transpose V₀ m r₀) m m r₀ m
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb (matMul (matMul V₀ (ratInv (metricGram G V₀ m r₀) r₀) m r₀ r₀)
      (transpose V₀ m r₀) m r₀ m) G m m m m
    exact matEq_trans (matEq_symm p3)
      (matMul_congr_left G m m m
        (matEq_trans (matEq_symm p2) (matMul_congr_left (transpose V₀ m r₀) m r₀ m (matEq_trans q2 q3))))
  have hPambC : Γ ⊢[PRAAx] matEq (matMul Pamb C m m m) C m m := by
    have s1 : Γ ⊢[PRAAx] _ := matMul_congr_right Pamb m m m hCeq
    have s2 : Γ ⊢[PRAAx] _ := matMul_sub_right Pamb (metricProjector G V m r) (metricProjector G V₀ m r₀) m m m
    have s3 : Γ ⊢[PRAAx] _ := matSub_congr_matEq hPambPV hPambPV₀
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_symm hCeq)))
  exact .andI hPambV (.andI hPambPV hPambC)
where
  colVec_congr_eq {A : PTm (n + 1)} {m₁ i j : PTm (n + 1)} {Γ' : List (Fm PTm (n + 1))}
      (h : Γ' ⊢[PRAAx] i ≐ j) :
      Γ' ⊢[PRAAx] matEq (colVec A m₁ i) (colVec A m₁ j) m₁ one :=
    matEq_congr (.eqRefl _) (congrColVec A (.eqRefl m₁) h) (.eqRefl _) (.eqRefl _)
      (matEq_refl _ m₁ one)
  congrColVec (A : PTm (n + 1)) {m₁ m₁' j j' : PTm (n + 1)} {Γ' : List (Fm PTm (n + 1))}
      (hm : Γ' ⊢[PRAAx] m₁ ≐ m₁') (hj : Γ' ⊢[PRAAx] j ≐ j') :
      Γ' ⊢[PRAAx] colVec A m₁ j ≐ colVec A m₁' j' := by
    have ha : Γ' ⊢[PRAAx] A ≐ A := .eqRefl A
    ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3) with [ha, hm, hj] using [subst_colVec]

/-- Rank complement decomposition for `P ⊆ Pamb` in metric `G`. -/
theorem projector_complement_rank (G Pamb P v r m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m) (hP : Γ ⊢[PRAAx] orthProjector G P m)
    (hPambP : Γ ⊢[PRAAx] matEq (matMul Pamb P m m m) P m m)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hTrP : Γ ⊢[PRAAx] rationalEq (matTrace P m) (natCode r)) :
    let D := matSub Pamb P m m
    Γ ⊢[PRAAx] orthProjector G D m ⋏
      matEq (matMul Pamb D m m m) D m m ⋏
      matEq (matMul D Pamb m m m) D m m ⋏
      matEq (matMul D P m m m) (zeroMat m m) m m ⋏
      matEq (matMul P D m m m) (zeroMat m m) m m ⋏
      le r v ⋏
      rationalEq (matTrace D m) (natCode (monus v r)) := by
  intro D
  have hSub := orthProjector_sub_of_absorb G Pamb P m hGsym hGpos hPamb hP hPambP
  have hD := hSub.andE₁
  have hDP := hSub.andE₂.andE₁
  have hPD := hSub.andE₂.andE₂
  have hPambD : Γ ⊢[PRAAx] matEq (matMul Pamb D m m m) D m m :=
    matEq_trans (matMul_sub_right Pamb Pamb P m m m) (matSub_congr_matEq hPamb.andE₁ hPambP)
  have hDPamb : Γ ⊢[PRAAx] matEq (matMul D Pamb m m m) D m m :=
    orthProjector_absorb_right_of_left G Pamb D m hGsym hGpos hPamb hD hPambD
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hD_sq_hs : Γ ⊢[PRAAx] matTrace D m ≐ hsNormSq G G D m m :=
    (matTrace_congr_matEq (matEq_symm hD.andE₁)).eqTrans
      (matTrace_selfAdjoint_sq_eq_hsNormSq G D m hGnz hD.andE₂)
  have hD_nn : Γ ⊢[PRAAx] rationalLE scalarZero (matTrace D m) :=
    rationalLE_of_rationalEq_right (rationalEq_of_eq hD_sq_hs.eqSymm)
      (hsNormSq_nonneg G G D m m hGsym hGpos hGsym hGpos)
  have hSubRat : Γ ⊢[PRAAx] rationalEq (matTrace D m) (subtract (natCode v) (natCode r)) :=
    rationalEq_trans (rationalEq_of_eq (matTrace_sub Pamb P m))
      (rationalEq_of_eq (subtract_rationalEq_congr hTrPamb hTrP))
  have hDiffNN : Γ ⊢[PRAAx] rationalLE scalarZero (subtract (natCode v) (natCode r)) :=
    rationalLE_of_rationalEq_right hSubRat hD_nn
  have hSubRep : Γ ⊢[PRAAx] represents (subtract (natCode v) (natCode r))
      (ZT.ofNat v - ZT.ofNat r) (one * one) := by
    unfold RationalDivision.subtract
    have hAdd : Γ ⊢[PRAAx] _ := represents_add (natCode v) (negative (natCode r)) _ _ _ _
      (natCode_represents v) (represents_negative _ _ _ (natCode_represents r))
    have e := ZT.toZ_eq hAdd
    apply ZT.derive
    simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul,
      map_one, map_mul] at e ⊢
    linear_combination e
  have hAddZero : Γ ⊢[PRAAx] rationalEq (add scalarZero (natCode r)) (natCode r) :=
    rationalEq_trans (rationalEq_of_eq (add_zero_left (natCode r))) (rationalEq_recode _)
  have hCancel : Γ ⊢[PRAAx] rationalEq (add (subtract (natCode v) (natCode r)) (natCode r)) (natCode v) := by
    have hAddR := represents_add (subtract (natCode v) (natCode r)) (natCode r) _ _ _ _
      hSubRep (natCode_represents r)
    refine rationalEq_of_repr hAddR (natCode_represents v) (by ipra_pos) (le_refl one) ?_
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul,
      map_one, map_mul]; ring
  have hRatRV : Γ ⊢[PRAAx] rationalLE (natCode r) (natCode v) :=
    rationalLE_of_rationalEq hAddZero hCancel
      (add_monotone scalarZero (subtract (natCode v) (natCode r)) (natCode r) (natCode r)
        hDiffNN (reflexive _))
  have hrv : Γ ⊢[PRAAx] le r v := le_of_natCode_le hRatRV
  have hSubMonus : Γ ⊢[PRAAx] rationalEq (subtract (natCode v) (natCode r)) (natCode (monus v r)) := by
    have eV : Γ ⊢[PRAAx] r + monus v r ≐ v := (eq_add_of_le hrv).eqSymm
    have heV := natEq eV
    refine rationalEq_of_repr hSubRep (natCode_represents (monus v r)) (by ipra_pos) (le_refl one) ?_
    apply ZT.derive
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, Q.mk_add,
      map_one, map_mul, map_add] at heV ⊢
    linear_combination -heV
  exact .andI hD (.andI hPambD (.andI hDPamb (.andI hDP (.andI hPD (.andI hrv
    (rationalEq_trans hSubRat hSubMonus))))))

private theorem shift_le_one {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {N : PTm k₁}
    (hN : Γ' ⊢[PRAAx] le one N) :
    (Γ'.map Fm.shift) ⊢[PRAAx] le one (Syn.shift N) := by
  simpa only [Fm.shift, subst_shift_fn, subst_le, one, PTm.subst_succ, PTm.subst_zero] using hN.shift

private theorem shift_hInPamb {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} (W : PTm 2)
    {Pamb N m k y : PTm k₁}
    (hInPamb : Γ' ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift m) (Syn.shift k))
        (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift k))) :
    (Γ'.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      matEq (matMul (Syn.shift (Syn.shift Pamb))
        (subMat (inst2 W (var 0) (Syn.shift (Syn.shift y))) zero zero (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k)))
        (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k)))
        (subMat (inst2 W (var 0) (Syn.shift (Syn.shift y))) zero zero (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k)))
        (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k))) := by
  simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
    subst_subMat, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero,
    PTm.subst_zero] using hInPamb.shift

/-- Step-wise subspace and rank invariants for `greedyBlocks`. -/
theorem greedyBlocks_invariant (W : PTm 2) (G Pamb N m k y t : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m) (hN : Γ ⊢[PRAAx] le one N)
    (hInPamb : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift m) (Syn.shift k))
        (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift k))) :
    let V := greedyBasis W G N m k y t
    let r := greedyRank W G N m k y t
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r ⋏
      matEq (matMul Pamb V m m r) V m r ⋏
      orthProjector G P m ⋏
      matEq (matMul Pamb P m m m) P m m ⋏
      matEq (matMul P Pamb m m m) P m m ⋏
      matTrace P m ≐ natCode r := by
  let G₁ := Syn.shift G
  let Pamb₁ := Syn.shift Pamb
  let N₁ := Syn.shift N
  let m₁ := Syn.shift m
  let k₁ := Syn.shift k
  let y₁ := Syn.shift y
  let invB : BFm (n + 1) :=
    .and
      (positivePivotsB (metricGram G₁ (greedyBasis W G₁ N₁ m₁ k₁ y₁ (var 0)) m₁
        (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0))) (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0)))
      (matEqB (matMul Pamb₁ (greedyBasis W G₁ N₁ m₁ k₁ y₁ (var 0)) m₁ m₁
        (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0)))
        (greedyBasis W G₁ N₁ m₁ k₁ y₁ (var 0)) m₁ (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0)))
  let invFm : Fm PTm (n + 1) :=
    positivePivots (metricGram G₁ (greedyBasis W G₁ N₁ m₁ k₁ y₁ (var 0)) m₁
      (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0))) (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0)) ⋏
    matEq (matMul Pamb₁ (greedyBasis W G₁ N₁ m₁ k₁ y₁ (var 0)) m₁ m₁
      (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0)))
      (greedyBasis W G₁ N₁ m₁ k₁ y₁ (var 0)) m₁ (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0))
  have hForm : formula invB = invFm := by
    simp only [invB, invFm, formula, formula_matEqB]
    rfl
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hForm ?_ ?_
    · dsimp only [invFm, G₁, Pamb₁, N₁, m₁, k₁, y₁]
      ipra_ind_simp [subst_positivePivots, subst_metricGram, subst_greedyBasis, subst_greedyRank,
        subst_matEq, subst_matMul, subst_inst_shift]
      have hB0 := greedyBasis_zero (Γ := Γ) W G N m k y
      have hr0 := greedyRank_zero (Γ := Γ) W G N m k y
      refine .andI ?_ ?_
      · exact positivePivots_congr (congr_metricGram (.eqRefl G) hB0.eqSymm (.eqRefl m) hr0.eqSymm)
          hr0.eqSymm (positivePivots_zero _)
      · exact matEq_congr (.eqRefl _) (.eqRefl _) (.eqRefl m) hr0.eqSymm (matEq_zero_cols _ _ m)
    · dsimp only [invFm, G₁, Pamb₁, N₁, m₁, k₁, y₁]
      ipra_ind_simp [subst_positivePivots, subst_metricGram, subst_greedyBasis, subst_greedyRank,
        subst_matEq, subst_matMul, subst_repl_shift]
      let s : PTm (n + 1) := var 0
      let Δ := invFm :: Γ.map Fm.shift
      let Vs := greedyBasis W G₁ N₁ m₁ k₁ y₁ s
      let rs := greedyRank W G₁ N₁ m₁ k₁ y₁ s
      let gs := greedyPick W G₁ Vs rs N₁ m₁ k₁ y₁
      let Ws := inst2 W gs y₁
      have hPosS : Δ ⊢[PRAAx] positivePivots (metricGram G₁ Vs m₁ rs) rs := Prf.hyp0.andE₁
      have hInS : Δ ⊢[PRAAx] matEq (matMul Pamb₁ Vs m₁ m₁ rs) Vs m₁ rs := Prf.hyp0.andE₂
      have hgLt : Δ ⊢[PRAAx] lt gs N₁ := greedyPick_in_range W (shift_le_one hN).wk
      have hWin : Δ ⊢[PRAAx] matEq (matMul Pamb₁ (subMat Ws zero zero m₁ k₁) m₁ m₁ k₁)
          (subMat Ws zero zero m₁ k₁) m₁ k₁ := by
        have hInst := (shift_hInPamb W hInPamb |>.wk (ψ := invFm)).allE gs
        simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_subMat, subst_inst2,
          Syn.subst_var, Syn.inst_zero, subst_inst_shift, PTm.subst_zero] at hInst
        exact hInst.impE hgLt
      have hAbs := absorb_in_subspace G₁ Pamb₁ Vs Ws m₁ rs k₁ (shift_symmetric hGsym).wk
        (shift_positivePivots hGpos).wk hPosS (shift_orthProjector hPamb).wk hInS hWin
      have hKernel := absorbCols_kernel_complement G₁ Vs Ws m₁ rs k₁ (shift_symmetric hGsym).wk
        (shift_positivePivots hGpos).wk hPosS
      have hBsucc := greedyBasis_succ (Γ := Δ) W G₁ N₁ m₁ k₁ y₁ s
      have hrsucc := greedyRank_succ (Γ := Δ) W G₁ N₁ m₁ k₁ y₁ s
      refine .andI ?_ ?_
      · exact positivePivots_congr
          (congr_metricGram (.eqRefl G₁) hBsucc.eqSymm (.eqRefl m₁) hrsucc.eqSymm)
          hrsucc.eqSymm hKernel.andE₁
      · exact matEq_congr (matMul_congr (.eqRefl Pamb₁) hBsucc.eqSymm (.eqRefl m₁) (.eqRefl m₁) hrsucc.eqSymm)
          hBsucc.eqSymm (.eqRefl m₁) hrsucc.eqSymm hAbs.andE₁
  have hBase := hAll.allE t
  dsimp only [invFm, G₁, Pamb₁, N₁, m₁, k₁, y₁] at hBase
  simp only [Fm.subst_and, subst_positivePivots, subst_metricGram, subst_greedyBasis,
    subst_greedyRank, subst_matEq, subst_matMul, Syn.subst_var, Syn.inst_zero,
    subst_inst_shift] at hBase
  let V := greedyBasis W G N m k y t
  let r := greedyRank W G N m k y t
  let P := metricProjector G V m r
  have hPosV := hBase.andE₁
  have hPambV := hBase.andE₂
  have hGramNZ := symmetric_positive_nonzero (metricGram G V m r) r
    (metricGram_symmetric G V m r hGsym) hPosV
  have hP := orthProjector_metricProjector G V m r hGsym hGramNZ
  have hPambP : Γ ⊢[PRAAx] matEq (matMul Pamb P m m m) P m m := by
    unfold P metricProjector
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Pamb V (ratInv (metricGram G V m r) r) m m r r)
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left (ratInv (metricGram G V m r) r) m r r hPambV
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb (matMul V (ratInv (metricGram G V m r) r) m r r) (transpose V m r) m m r m
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb (matMul (matMul V (ratInv (metricGram G V m r) r) m r r)
      (transpose V m r) m r m) G m m m m
    exact matEq_trans (matEq_symm p3)
      (matMul_congr_left G m m m
        (matEq_trans (matEq_symm p2) (matMul_congr_left (transpose V m r) m r m (matEq_trans q2 q3))))
  have hPPamb := orthProjector_absorb_right_of_left G Pamb P m hGsym hGpos hPamb hP hPambP
  have hTrP := metricProjector_trace G V m r hGramNZ
  exact .andI hPosV (.andI hPambV (.andI hP (.andI hPambP (.andI hPPamb hTrP))))

private theorem greedyRank_step_le {k₁ : ℕ} {Γ' : List (Fm PTm k₁)}
    (W : PTm 2) (G Pamb N m k y u : PTm k₁)
    (hGs : Γ' ⊢[PRAAx] symmetric G m) (hGp : Γ' ⊢[PRAAx] positivePivots G m)
    (hP : Γ' ⊢[PRAAx] orthProjector G Pamb m) (hN' : Γ' ⊢[PRAAx] le one N)
    (hI : Γ' ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift m) (Syn.shift k))
        (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift k))) :
    Γ' ⊢[PRAAx] le (greedyRank W G N m k y u) (greedyRank W G N m k y (succ u)) := by
  have hInv := greedyBlocks_invariant W G Pamb N m k y u hGs hGp hP hN' hI
  have hKer := absorbCols_kernel_complement G (greedyBasis W G N m k y u)
    (inst2 W (greedyPick W G (greedyBasis W G N m k y u) (greedyRank W G N m k y u) N m k y) y)
    m (greedyRank W G N m k y u) k hGs hGp hInv.andE₁
  have hrSucc := greedyRank_succ (Γ := Γ') W G N m k y u
  have hEq := hrSucc.eqTrans hKer.andE₂.andE₂.andE₁
  exact le_of_eq_add hEq

/-- Stepwise monotonicity `r_t ≤ r_{t+1}` and `s ≤ t → r_s ≤ r_t` for `greedyRank`. -/
theorem greedyRank_mono (W : PTm 2) (G Pamb N m k y : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m) (hN : Γ ⊢[PRAAx] le one N)
    (hInPamb : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift m) (Syn.shift k))
        (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift k)))
    {s t : PTm n} (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (greedyRank W G N m k y s) (greedyRank W G N m k y t) := by
  let G₁ := Syn.shift G
  let Pamb₁ := Syn.shift Pamb
  let N₁ := Syn.shift N
  let m₁ := Syn.shift m
  let k₁ := Syn.shift k
  let y₁ := Syn.shift y
  let s₁ := Syn.shift s
  let P : Fm PTm (n + 1) :=
    le s₁ (var 0) ⟶ le (greedyRank W G₁ N₁ m₁ k₁ y₁ s₁) (greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0))
  have hAll : Γ ⊢[PRAAx] .all P := by
    refine PRA.qfInd P ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
    · simp only [P, s₁, G₁, N₁, m₁, k₁, y₁, Fm.subst_imp, subst_le, subst_greedyRank, Syn.subst_var,
        Syn.inst_zero, subst_inst_shift, PTm.subst_zero]
      refine .impI ?_
      have hs0 : (le s zero :: Γ) ⊢[PRAAx] s ≐ zero := le_antisymm Prf.hyp0 (zero_le s)
      exact le_congr (greedyRank_congr_t hs0.eqSymm) (.eqRefl _) (le_refl _)
    · simp only [P, s₁, G₁, N₁, m₁, k₁, y₁, Fm.subst_imp, subst_le, subst_greedyRank, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let u : PTm (n + 1) := var 0
      let Δ := le s₁ (succ u) :: P :: Γ.map Fm.shift
      have hsu : Δ ⊢[PRAAx] le s₁ (succ u) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] le s₁ u ⟶ le (greedyRank W G₁ N₁ m₁ k₁ y₁ s₁) (greedyRank W G₁ N₁ m₁ k₁ y₁ u) :=
        Prf.hyp1
      have hStepU : Δ ⊢[PRAAx] le (greedyRank W G₁ N₁ m₁ k₁ y₁ u) (greedyRank W G₁ N₁ m₁ k₁ y₁ (succ u)) :=
        greedyRank_step_le W G₁ Pamb₁ N₁ m₁ k₁ y₁ u
          (shift_symmetric hGsym).wk.wk (shift_positivePivots hGpos).wk.wk
          (shift_orthProjector hPamb).wk.wk (shift_le_one hN).wk.wk (shift_hInPamb W hInPamb).wk.wk
      refine .orE (lt_or_eq_of_le hsu) ?_ ?_
      · have hleU := LeanProofs.IPRA.Order.le_of_lt_succ (Γ := lt s₁ (succ u) :: Δ) Prf.hyp0
        exact le_trans (ih.wk.impE hleU) hStepU.wk
      · exact le_congr (greedyRank_congr_t (Prf.hyp0.eqSymm)) (.eqRefl _) (le_refl _)
  have hOut := hAll.allE t
  simp only [P, s₁, G₁, N₁, m₁, k₁, y₁, Fm.subst_imp, subst_le, subst_greedyRank, Syn.subst_var,
    Syn.inst_zero, subst_inst_shift] at hOut
  exact hOut.impE hst
where
  greedyRank_congr_t {k₁ : ℕ} {G' N' m' k' y' s' t' : PTm k₁} {Γ' : List (Fm PTm k₁)}
      (ht : Γ' ⊢[PRAAx] s' ≐ t') :
      Γ' ⊢[PRAAx] greedyRank W G' N' m' k' y' s' ≐ greedyRank W G' N' m' k' y' t' := by
    have := greedyBlocks_congr W (.eqRefl G') (.eqRefl N') (.eqRefl m') (.eqRefl k') (.eqRefl y') ht
    exact congrSnd (congrFst this)

/-- `greedyRankBody` forms a valid bounded `rankSequence` under target subspace `Pamb` of rank `v`. -/
theorem greedyBlocks_rankSequence (W : PTm 2) (G Pamb N m k y v J : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m) (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hInPamb : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift m) (Syn.shift k))
        (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift k))) :
    Γ ⊢[PRAAx] rankSequence (greedyRankBody W) J v (greedyParam G N m k y) := by
  unfold rankSequence
  refine .allI (.andI (.impI ?_) (.impI ?_))
  · let t : PTm (n + 1) := var 0
    let Δ := le t (Syn.shift J) :: Γ.map Fm.shift
    have hInv : Δ ⊢[PRAAx] positivePivots
        (metricGram (Syn.shift G) (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
          (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t))
          (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t) ⋏
        matEq (matMul (Syn.shift Pamb) (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
          (Syn.shift m) (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t))
          (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
          (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t) ⋏
        orthProjector (Syn.shift G) (metricProjector (Syn.shift G)
          (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
          (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)) (Syn.shift m) ⋏
        matEq (matMul (Syn.shift Pamb) (metricProjector (Syn.shift G)
          (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
          (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t))
          (Syn.shift m) (Syn.shift m) (Syn.shift m))
          (metricProjector (Syn.shift G)
            (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
            (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t))
          (Syn.shift m) (Syn.shift m) ⋏
        matEq (matMul (metricProjector (Syn.shift G)
          (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
          (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t))
          (Syn.shift Pamb) (Syn.shift m) (Syn.shift m) (Syn.shift m))
          (metricProjector (Syn.shift G)
            (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
            (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t))
          (Syn.shift m) (Syn.shift m) ⋏
        matTrace (metricProjector (Syn.shift G)
          (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
          (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)) (Syn.shift m) ≐
          natCode (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t) :=
      greedyBlocks_invariant W (Syn.shift G) (Syn.shift Pamb) (Syn.shift N) (Syn.shift m)
        (Syn.shift k) (Syn.shift y) t (shift_symmetric hGsym).wk (shift_positivePivots hGpos).wk
        (shift_orthProjector hPamb).wk (shift_le_one hN).wk (shift_hInPamb W hInPamb).wk
    have hComp := projector_complement_rank (Syn.shift G) (Syn.shift Pamb)
      (metricProjector (Syn.shift G) (greedyBasis W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
        (Syn.shift m) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t))
      (Syn.shift v) (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t) (Syn.shift m)
      (shift_symmetric hGsym).wk (shift_positivePivots hGpos).wk (shift_orthProjector hPamb).wk
      hInv.andE₂.andE₂.andE₁ hInv.andE₂.andE₂.andE₂.andE₁
      (by simpa only [Fm.shift, subst_rationalEq, subst_matTrace, subst_natCode,
        subst_shift_fn] using hTrPamb.shift.wk :
        Δ ⊢[PRAAx] rationalEq (matTrace (Syn.shift Pamb) (Syn.shift m)) (natCode (Syn.shift v)))
      (rationalEq_of_eq hInv.andE₂.andE₂.andE₂.andE₂.andE₂)
    have hrLeV := hComp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hBody := inst2_greedyRankBody (Γ := Δ) W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t
    have hPShift : Syn.shift (greedyParam G N m k y) =
        greedyParam (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) := by
      simp only [Syn.shift, subst_greedyParam]
    rw [hPShift]
    exact le_congr hBody.eqSymm (.eqRefl _) hrLeV
  · let t : PTm (n + 1) := var 0
    let Δ := lt t (Syn.shift J) :: Γ.map Fm.shift
    have hM : Δ ⊢[PRAAx] le (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t)
        (greedyRank W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) (succ t)) :=
      greedyRank_mono W (Syn.shift G) (Syn.shift Pamb) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y)
        (shift_symmetric hGsym).wk (shift_positivePivots hGpos).wk (shift_orthProjector hPamb).wk
        (shift_le_one hN).wk (shift_hInPamb W hInPamb).wk (le_succ_self t)
    have hB1 := inst2_greedyRankBody (Γ := Δ) W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) t
    have hB2 := inst2_greedyRankBody (Γ := Δ) W (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) (succ t)
    have hPShift : Syn.shift (greedyParam G N m k y) =
        greedyParam (Syn.shift G) (Syn.shift N) (Syn.shift m) (Syn.shift k) (Syn.shift y) := by
      simp only [Syn.shift, subst_greedyParam]
    rw [hPShift]
    exact le_congr hB1.eqSymm hB2.eqSymm hM

/-- Every column of `greedyBasis` inherits uniform quadratic-form upper bound `a / d` from the candidate blocks. -/
theorem greedyBlocks_short_cols (W : PTm 2) (G N m k y a d t : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (hShortW : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
        rationalLE (quadForm (Syn.shift (Syn.shift G))
          (colVec (inst2 W (var 1) (Syn.shift (Syn.shift y))) (Syn.shift (Syn.shift m)) (var 0))
          (Syn.shift (Syn.shift m)))
          (Syn.shift (Syn.shift (ratio a d)))))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (greedyRank W G N m k y t)) ⟶
      rationalLE (quadForm (Syn.shift G)
        (colVec (Syn.shift (greedyBasis W G N m k y t)) (Syn.shift m) (var 0)) (Syn.shift m))
        (Syn.shift (ratio a d))) := by
  let G₁ := Syn.shift G
  let N₁ := Syn.shift N
  let m₁ := Syn.shift m
  let k₁ := Syn.shift k
  let y₁ := Syn.shift y
  let cap₁ := Syn.shift (ratio a d)
  let Vt1 := greedyBasis W G₁ N₁ m₁ k₁ y₁ (var 0)
  let rt1 := greedyRank W G₁ N₁ m₁ k₁ y₁ (var 0)
  let invB : BFm (n + 1) :=
    .and
      (positivePivotsB (metricGram G₁ Vt1 m₁ rt1) rt1)
      (.all rt1 (rationalLEB (quadForm (Syn.shift G₁) (colVec (Syn.shift Vt1) (Syn.shift m₁) (var 0)) (Syn.shift m₁))
        (Syn.shift cap₁)))
  let invFm : Fm PTm (n + 1) :=
    positivePivots (metricGram G₁ Vt1 m₁ rt1) rt1 ⋏
    .all (lt (var 0) (Syn.shift rt1) ⟶
      rationalLE (quadForm (Syn.shift G₁) (colVec (Syn.shift Vt1) (Syn.shift m₁) (var 0)) (Syn.shift m₁))
        (Syn.shift cap₁))
  have hForm : formula invB = invFm := by
    simp only [invB, invFm, formula, formula_rationalLEB]
    rfl
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hForm ?_ ?_
    · dsimp only [invFm, Vt1, rt1, G₁, N₁, m₁, k₁, y₁, cap₁]
      ipra_ind_simp [Fm.subst_all, subst_lt, subst_positivePivots, subst_metricGram,
        subst_greedyBasis, subst_greedyRank, subst_rationalLE, subst_quadForm, subst_colVec,
        subst_inst_shift, subst_up_shift, Syn.up_zero]
      have hr0 := greedyRank_zero (Γ := Γ) W G N m k y
      have hB0 := greedyBasis_zero (Γ := Γ) W G N m k y
      refine .andI ?_ ?_
      · exact positivePivots_congr (congr_metricGram (.eqRefl G) hB0.eqSymm (.eqRefl m) hr0.eqSymm)
          hr0.eqSymm (positivePivots_zero _)
      · refine .allI (.impI ?_)
        have hr0' : (lt (var 0) (Syn.shift (greedyRank W G N m k y zero)) :: Γ.map Fm.shift) ⊢[PRAAx]
            Syn.shift (greedyRank W G N m k y zero) ≐ zero := by
          simpa only [Fm.shift, Fm.subst_eq, PTm.subst_zero, subst_shift_fn] using hr0.shift.wk
        have hj0 := lt_congr (.eqRefl (var 0)) hr0' Prf.hyp0
        exact lt_zero_absurd hj0
    · dsimp only [invFm, Vt1, rt1, G₁, N₁, m₁, k₁, y₁, cap₁]
      ipra_ind_simp [Fm.subst_all, subst_lt, subst_positivePivots, subst_metricGram,
        subst_greedyBasis, subst_greedyRank, subst_rationalLE, subst_quadForm, subst_colVec,
        subst_repl_shift, subst_up_shift, Syn.up_zero]
      let u : PTm (n + 1) := var 0
      let Δ := invFm :: Γ.map Fm.shift
      let Vu := greedyBasis W G₁ N₁ m₁ k₁ y₁ u
      let rs := greedyRank W G₁ N₁ m₁ k₁ y₁ u
      let gu := greedyPick W G₁ Vu rs N₁ m₁ k₁ y₁
      let Wu := inst2 W gu y₁
      have hPosU : Δ ⊢[PRAAx] positivePivots (metricGram G₁ Vu m₁ rs) rs := Prf.hyp0.andE₁
      have hColsU : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift rs) ⟶
          rationalLE (quadForm (Syn.shift G₁) (colVec (Syn.shift Vu) (Syn.shift m₁) (var 0)) (Syn.shift m₁))
            (Syn.shift cap₁)) := Prf.hyp0.andE₂
      have hKer := absorbCols_kernel_complement G₁ Vu Wu m₁ rs k₁
        (shift_symmetric hGsym).wk (shift_positivePivots hGpos).wk hPosU
      have hBsucc := greedyBasis_succ (Γ := Δ) W G₁ N₁ m₁ k₁ y₁ u
      have hrsucc := greedyRank_succ (Γ := Δ) W G₁ N₁ m₁ k₁ y₁ u
      have hPosS : Δ ⊢[PRAAx] positivePivots
          (metricGram G₁ (greedyBasis W G₁ N₁ m₁ k₁ y₁ (succ u)) m₁ (greedyRank W G₁ N₁ m₁ k₁ y₁ (succ u)))
          (greedyRank W G₁ N₁ m₁ k₁ y₁ (succ u)) :=
        positivePivots_congr
          (congr_metricGram (.eqRefl G₁) hBsucc.eqSymm (.eqRefl m₁) hrsucc.eqSymm)
          hrsucc.eqSymm hKer.andE₁
      refine .andI hPosS (.allI (.impI ?_))
      let j : PTm (n + 2) := var 0
      let Δ' := lt j (Syn.shift (greedyRank W G₁ N₁ m₁ k₁ y₁ (succ u))) :: Δ.map Fm.shift
      have hj : Δ' ⊢[PRAAx] lt j (Syn.shift (greedyRank W G₁ N₁ m₁ k₁ y₁ (succ u))) := Prf.hyp0
      have hjA : Δ' ⊢[PRAAx] lt j (Syn.shift rs + Syn.shift (absorbGain G₁ Vu Wu m₁ rs k₁)) := by
        have hR1 : Δ' ⊢[PRAAx] Syn.shift (greedyRank W G₁ N₁ m₁ k₁ y₁ (succ u)) ≐
            Syn.shift (absorbRank G₁ Vu Wu m₁ rs k₁) := (shift_eq hrsucc).wk
        have hR2 : Δ' ⊢[PRAAx] Syn.shift (absorbRank G₁ Vu Wu m₁ rs k₁) ≐
            Syn.shift rs + Syn.shift (absorbGain G₁ Vu Wu m₁ rs k₁) := by
          simpa only [Fm.shift, Fm.subst_eq, PTm.subst_add, subst_shift_fn] using
            hKer.andE₂.andE₂.andE₁.shift.wk
        exact lt_congr (.eqRefl j) (hR1.eqTrans hR2) hj
      have hPrefix : Δ' ⊢[PRAAx] matEq
          (subMat (Syn.shift (absorbBasis G₁ Vu Wu m₁ rs k₁)) zero zero (Syn.shift m₁) (Syn.shift rs))
          (Syn.shift Vu) (Syn.shift m₁) (Syn.shift rs) := by
        simpa only [Fm.shift, subst_matEq, subst_subMat, PTm.subst_zero, subst_shift_fn] using
          hKer.andE₂.andE₂.andE₂.andE₁.shift.wk
      have hIdx : Δ' ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift (absorbGain G₁ Vu Wu m₁ rs k₁))) ⟶
          lt (cell (Syn.shift (Syn.shift (absorbIdx G₁ Vu Wu m₁ rs k₁))) zero (var 0)) (Syn.shift (Syn.shift k₁)) ⋏
          matEq (colVec (Syn.shift (Syn.shift (absorbBasis G₁ Vu Wu m₁ rs k₁))) (Syn.shift (Syn.shift m₁))
              (Syn.shift (Syn.shift rs) + var 0))
            (colVec (Syn.shift (Syn.shift Wu)) (Syn.shift (Syn.shift m₁))
              (cell (Syn.shift (Syn.shift (absorbIdx G₁ Vu Wu m₁ rs k₁))) zero (var 0)))
            (Syn.shift (Syn.shift m₁)) one) := by
        simpa only [absorbIdxMatch, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_and,
          subst_lt, subst_matEq, subst_colVec, subst_cell, PTm.subst_add, subst_up_shift,
          subst_shift_fn, Syn.subst_var, Syn.up_zero, PTm.subst_zero, one, PTm.subst_succ] using
          hKer.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.shift.wk
      have hgLt : Δ' ⊢[PRAAx] lt (Syn.shift gu) (Syn.shift N₁) := by
        simpa only [Fm.shift, subst_lt, subst_shift_fn] using
          (greedyPick_in_range W (shift_le_one hN).wk).shift.wk
      have hShortG : Δ' ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift k₁)) ⟶
          rationalLE (quadForm (Syn.shift (Syn.shift G₁))
            (colVec (Syn.shift (Syn.shift Wu)) (Syn.shift (Syn.shift m₁)) (var 0)) (Syn.shift (Syn.shift m₁)))
            (Syn.shift (Syn.shift cap₁))) := by
        have hSW1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
            .all (lt (var 0) (Syn.shift (Syn.shift k₁)) ⟶
              rationalLE (quadForm (Syn.shift (Syn.shift G₁))
                (colVec (inst2 W (var 1) (Syn.shift (Syn.shift y₁))) (Syn.shift (Syn.shift m₁)) (var 0))
                (Syn.shift (Syn.shift m₁)))
                (Syn.shift (Syn.shift cap₁)))) := by
          simpa only [N₁, k₁, G₁, y₁, m₁, cap₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
            subst_rationalLE, subst_quadForm, subst_colVec, subst_inst2, subst_up_shift,
            subst_shift_fn, Syn.subst_var, Syn.up_zero, up_up_one, PTm.subst_zero] using
            hShortW.shift
        have hSW2_raw : ((Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift N₁)) ⟶
            .all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift k₁))) ⟶
              rationalLE (quadForm (Syn.shift (Syn.shift (Syn.shift G₁)))
                (colVec (inst2 W (var 1) (Syn.shift (Syn.shift (Syn.shift y₁))))
                  (Syn.shift (Syn.shift (Syn.shift m₁))) (var 0))
                (Syn.shift (Syn.shift (Syn.shift m₁))))
                (Syn.shift (Syn.shift (Syn.shift cap₁))))) := by
          simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_rationalLE,
            subst_quadForm, subst_colVec, subst_inst2, subst_up_shift, subst_shift_fn,
            Syn.subst_var, Syn.up_zero, up_up_one, PTm.subst_zero] using hSW1.shift
        have hSW2 : Δ' ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift N₁)) ⟶
            .all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift k₁))) ⟶
              rationalLE (quadForm (Syn.shift (Syn.shift (Syn.shift G₁)))
                (colVec (inst2 W (var 1) (Syn.shift (Syn.shift (Syn.shift y₁))))
                  (Syn.shift (Syn.shift (Syn.shift m₁))) (var 0))
                (Syn.shift (Syn.shift (Syn.shift m₁))))
                (Syn.shift (Syn.shift (Syn.shift cap₁))))) := hSW2_raw.wk.wk
        have hInst := hSW2.allE (Syn.shift gu)
        simp only [Fm.subst_imp, Fm.subst_all, subst_lt, subst_rationalLE, subst_quadForm,
          subst_colVec, subst_inst2, Syn.subst_var, Syn.inst_zero, subst_inst_shift,
          subst_up_shift, Syn.up_zero, Syn.up_succ] at hInst
        have hWu2 : Syn.shift (Syn.shift Wu) =
            inst2 W (Syn.shift (Syn.shift gu)) (Syn.shift (Syn.shift y₁)) := by
          simp only [Wu, Syn.shift, subst_inst2]
        rw [hWu2]
        exact hInst.impE hgLt
      refine .orE (lt_or_le j (Syn.shift rs)) ?_ ?_
      · let Δ₁ := lt j (Syn.shift rs) :: Δ'
        have hj0 : Δ₁ ⊢[PRAAx] lt j (Syn.shift rs) := Prf.hyp0
        have hColsU1 : Δ₁ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift rs)) ⟶
            rationalLE (quadForm (Syn.shift (Syn.shift G₁))
              (colVec (Syn.shift (Syn.shift Vu)) (Syn.shift (Syn.shift m₁)) (var 0))
              (Syn.shift (Syn.shift m₁)))
              (Syn.shift (Syn.shift cap₁))) := by
          simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_rationalLE,
            subst_quadForm, subst_colVec, subst_up_shift, subst_shift_fn, Syn.subst_var,
            Syn.up_zero] using hColsU.shift.wk.wk
        have hPrevInst := hColsU1.allE j
        simp only [Fm.subst_imp, subst_lt, subst_rationalLE, subst_quadForm, subst_colVec,
          Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hPrevInst
        have hCapU := hPrevInst.impE hj0
        have hVcol : Δ₁ ⊢[PRAAx] matEq
            (colVec (Syn.shift (greedyBasis W G₁ N₁ m₁ k₁ y₁ (succ u))) (Syn.shift m₁) j)
            (colVec (Syn.shift Vu) (Syn.shift m₁) j) (Syn.shift m₁) one := by
          have eB : Δ₁ ⊢[PRAAx] Syn.shift (greedyBasis W G₁ N₁ m₁ k₁ y₁ (succ u)) ≐
              Syn.shift (absorbBasis G₁ Vu Wu m₁ rs k₁) := (shift_eq hBsucc).wk.wk
          have eS : Δ₁ ⊢[PRAAx]
              colVec (Syn.shift (greedyBasis W G₁ N₁ m₁ k₁ y₁ (succ u))) (Syn.shift m₁) j ≐
              colVec (Syn.shift (absorbBasis G₁ Vu Wu m₁ rs k₁)) (Syn.shift m₁) j :=
            colVec_congr eB (.eqRefl (Syn.shift m₁)) (.eqRefl j)
          have hSub := colVec_subMat_zero (Γ := Δ₁) (Syn.shift (absorbBasis G₁ Vu Wu m₁ rs k₁))
            (Syn.shift m₁) (Syn.shift rs) j hj0
          have hPre := colVec_congr_matEq hPrefix.wk hj0
          exact matEq_trans (matEq_of_eq eS) (matEq_trans (matEq_symm hSub) hPre)
        exact rationalLE_of_rationalEq_left
          (quadForm_congr_vec (matEq_symm hVcol)) hCapU
      · let Δ₂ := le (Syn.shift rs) j :: Δ'
        have hjGe : Δ₂ ⊢[PRAAx] le (Syn.shift rs) j := Prf.hyp0
        let i : PTm (n + 2) := monus j (Syn.shift rs)
        have hij : Δ₂ ⊢[PRAAx] Syn.shift rs + i ≐ j := (eq_add_of_le hjGe).eqSymm
        have hiLt : Δ₂ ⊢[PRAAx] lt i (Syn.shift (absorbGain G₁ Vu Wu m₁ rs k₁)) := by
          have hSum := le_congr (congrSucc hij.eqSymm) (.eqRefl _) hjA.wk
          have hS1 : Δ₂ ⊢[PRAAx] le (Syn.shift rs + succ i)
              (Syn.shift rs + Syn.shift (absorbGain G₁ Vu Wu m₁ rs k₁)) :=
            le_congr (by ipra_ring) (.eqRefl _) hSum
          exact ipra_le_of_add_le_add_left hS1
        have hIdxInst := (hIdx.wk (ψ := le (Syn.shift rs) j)).allE i
        simp only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_matEq, subst_colVec, subst_cell,
          PTm.subst_add, Syn.subst_var, Syn.inst_zero, subst_inst_shift, PTm.subst_zero, one,
          PTm.subst_succ] at hIdxInst
        have hIdxPair := hIdxInst.impE hiLt
        let c := cell (Syn.shift (absorbIdx G₁ Vu Wu m₁ rs k₁)) zero i
        have hcLt : Δ₂ ⊢[PRAAx] lt c (Syn.shift k₁) := hIdxPair.andE₁
        have hShortInst := (hShortG.wk (ψ := le (Syn.shift rs) j)).allE c
        simp only [Fm.subst_imp, subst_lt, subst_rationalLE, subst_quadForm, subst_colVec,
          Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hShortInst
        have hCapC := hShortInst.impE hcLt
        have eB : Δ₂ ⊢[PRAAx] Syn.shift (greedyBasis W G₁ N₁ m₁ k₁ y₁ (succ u)) ≐
            Syn.shift (absorbBasis G₁ Vu Wu m₁ rs k₁) := (shift_eq hBsucc).wk.wk
        have eS : Δ₂ ⊢[PRAAx]
            colVec (Syn.shift (greedyBasis W G₁ N₁ m₁ k₁ y₁ (succ u))) (Syn.shift m₁) j ≐
            colVec (Syn.shift (absorbBasis G₁ Vu Wu m₁ rs k₁)) (Syn.shift m₁) (Syn.shift rs + i) :=
          colVec_congr eB (.eqRefl (Syn.shift m₁)) hij.eqSymm
        have hVcol : Δ₂ ⊢[PRAAx] matEq
            (colVec (Syn.shift (greedyBasis W G₁ N₁ m₁ k₁ y₁ (succ u))) (Syn.shift m₁) j)
            (colVec (Syn.shift Wu) (Syn.shift m₁) c) (Syn.shift m₁) one :=
          matEq_trans (matEq_of_eq eS) hIdxPair.andE₂
        exact rationalLE_of_rationalEq_left (quadForm_congr_vec (matEq_symm hVcol)) hCapC
  have hOut := hAll.allE t
  dsimp only [invFm, Vt1, rt1, G₁, N₁, m₁, k₁, y₁, cap₁] at hOut
  simp only [Fm.subst_and, Fm.subst_all, Fm.subst_imp, subst_positivePivots, subst_metricGram,
    subst_greedyBasis, subst_greedyRank, subst_lt, subst_rationalLE, subst_quadForm, subst_colVec,
    Syn.subst_var, Syn.inst_zero, subst_inst_shift, subst_up_shift, Syn.up_zero] at hOut
  exact hOut.andE₂
where
  colVec_congr {A A' m₁ m₁' j j' : PTm (n + 2)} {Γ' : List (Fm PTm (n + 2))}
      (hA : Γ' ⊢[PRAAx] A ≐ A') (hm : Γ' ⊢[PRAAx] m₁ ≐ m₁') (hj : Γ' ⊢[PRAAx] j ≐ j') :
      Γ' ⊢[PRAAx] colVec A m₁ j ≐ colVec A' m₁' j' := by
    ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3) with [hA, hm, hj] using [subst_colVec]

/-- Step-level relation between `D = Pamb - PV₀`, `C = kernelCompProj G V₀ W m r₀ k`, and `Q_W = blockProj G W m k`. -/
theorem kernelCompProj_sub_complement (G Pamb V₀ W m r₀ k : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hPambV₀ : Γ ⊢[PRAAx] matEq (matMul Pamb V₀ m m r₀) V₀ m r₀)
    (hPambW : Γ ⊢[PRAAx] matEq (matMul Pamb (subMat W zero zero m k) m m k) (subMat W zero zero m k) m k) :
    let PV₀ := metricProjector G V₀ m r₀
    let D := matSub Pamb PV₀ m m
    let C := kernelCompProj G V₀ W m r₀ k
    let QW := blockProj G W m k
    let gain := absorbGain G V₀ W m r₀ k
    Γ ⊢[PRAAx] matEq (matMul D C m m m) C m m ⋏
      matEq (matMul C D m m m) C m m ⋏
      matEq (matMul D (subMat W zero zero m k) m m k) (matMul C (subMat W zero zero m k) m m k) m k ⋏
      matEq (matMul D QW m m m) (matMul C QW m m m) m m ⋏
      rationalLE (matTrace (matMul D QW m m m) m) (natCode gain) := by
  intro PV₀ D C QW gain
  have hAbs := absorbCols_kernel_complement G V₀ W m r₀ k hGsym hGpos hPos0
  have hIn := absorb_in_subspace G Pamb V₀ W m r₀ k hGsym hGpos hPos0 hPamb hPambV₀ hPambW
  have hPV := hAbs.andE₂.andE₂.andE₂.andE₂.andE₁
  have hC := hAbs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hCeq := hAbs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hPV₀C := hAbs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hCPV₀ := hAbs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hTrC := hAbs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hPambC := hIn.andE₂.andE₂
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hDC : Γ ⊢[PRAAx] matEq (matMul D C m m m) C m m :=
    matEq_trans (matMul_sub_left Pamb PV₀ C m m m)
      (matEq_trans (matSub_congr_matEq hPambC hPV₀C) (matSub_zero_right C m m))
  have hCD : Γ ⊢[PRAAx] matEq (matMul C D m m m) C m m :=
    matEq_trans (matMul_sub_right C Pamb PV₀ m m m)
      (matEq_trans (matSub_congr_matEq (orthProjector_absorb_right_of_left G Pamb C m hGsym hGpos hPamb hC hPambC)
        hCPV₀) (matSub_zero_right C m m))
  have hPV₀W : Γ ⊢[PRAAx] matEq (matMul D (subMat W zero zero m k) m m k)
      (matMul C (subMat W zero zero m k) m m k) m k := by
    let Wk := subMat W zero zero m k
    have hD1 := matEq_trans (matMul_sub_left Pamb PV₀ Wk m m k)
      (matSub_congr_matEq hPambW (matEq_refl _ m k))
    have hD2 := matEq_trans hD1 (matEq_symm (matSub_congr_matEq hPV (matEq_refl _ m k)))
    have hD3 := matEq_trans hD2 (matEq_symm (matMul_sub_left (metricProjector G (absorbBasis G V₀ W m r₀ k) m (absorbRank G V₀ W m r₀ k)) PV₀ Wk m m k))
    exact matEq_trans hD3 (matMul_congr_left Wk m m k (matEq_symm hCeq))
  have hAbs0 := absorbCols_kernel_complement G (zeroMat m zero) W m zero k hGsym hGpos (positivePivots_zero _)
  let Vw := absorbBasis G (zeroMat m zero) W m zero k
  let rw := absorbRank G (zeroMat m zero) W m zero k
  let gw := absorbGain G (zeroMat m zero) W m zero k
  let idxw := absorbIdx G (zeroMat m zero) W m zero k
  have hrwEq : Γ ⊢[PRAAx] rw ≐ zero + gw := hAbs0.andE₂.andE₂.andE₁
  have hQW_orth : Γ ⊢[PRAAx] orthProjector G QW m :=
    hAbs0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hPVw_eq : Γ ⊢[PRAAx] matEq (metricProjector G Vw m rw) QW m m := by
    have p1 := hAbs0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have p2 : Γ ⊢[PRAAx] matEq (matAdd (metricProjector G (zeroMat m zero) m zero) QW m m)
        (matAdd (zeroMat m m) QW m m) m m :=
      matAdd_congr_matEq (metricProjector_zero_cols G (zeroMat m zero) m) (matEq_refl QW m m)
    exact matEq_trans p1 (matEq_trans p2 (matAdd_zero_left QW m m))
  have hIdxW := hAbs0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hDVw : Γ ⊢[PRAAx] matEq (matMul D Vw m m rw) (matMul C Vw m m rw) m rw := by
    refine colVecs_eq_imp_matEq ?_
    refine .allI (.impI ?_)
    let j : PTm (n + 1) := var 0
    let D₁ := Syn.shift D
    let C₁ := Syn.shift C
    let Vw₁ := Syn.shift Vw
    let W₁ := Syn.shift W
    let m₁ := Syn.shift m
    let k₁ := Syn.shift k
    let rw₁ := Syn.shift rw
    let gw₁ := Syn.shift gw
    let idxw₁ := Syn.shift idxw
    let Δ := lt j rw₁ :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j rw₁ := Prf.hyp0
    have hrwEq1 : Δ ⊢[PRAAx] rw₁ ≐ zero + gw₁ := by
      simpa only [rw₁, gw₁, Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_zero, subst_shift_fn] using
        hrwEq.shift.wk
    have hjGw : Δ ⊢[PRAAx] lt j gw₁ :=
      lt_congr (.eqRefl j) (hrwEq1.eqTrans (zero_add gw₁)) hj
    have hIdxAll : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift gw₁) ⟶
        lt (cell (Syn.shift idxw₁) zero (var 0)) (Syn.shift k₁) ⋏
        matEq (colVec (Syn.shift Vw₁) (Syn.shift m₁) (Syn.shift zero + var 0))
          (colVec (Syn.shift W₁) (Syn.shift m₁) (cell (Syn.shift idxw₁) zero (var 0)))
          (Syn.shift m₁) one) := by
      simpa only [Vw₁, W₁, m₁, idxw₁, gw₁, k₁, absorbIdxMatch, Fm.shift, Fm.subst_all,
        Fm.subst_imp, Fm.subst_and, subst_lt, subst_matEq, subst_colVec, subst_cell,
        PTm.subst_add, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero,
        PTm.subst_zero, one, PTm.subst_succ] using hIdxW.shift.wk
    have hIdxInst := hIdxAll.allE j
    simp only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_matEq, subst_colVec, subst_cell,
      PTm.subst_add, Syn.subst_var, Syn.inst_zero, subst_inst_shift, PTm.subst_zero, one,
      PTm.subst_succ] at hIdxInst
    have hPair := hIdxInst.impE hjGw
    have hdLt : Δ ⊢[PRAAx] lt (cell idxw₁ zero j) k₁ := hPair.andE₁
    have hColV : Δ ⊢[PRAAx] matEq (colVec Vw₁ m₁ j) (colVec W₁ m₁ (cell idxw₁ zero j)) m₁ one :=
      matEq_trans (colVec_congr_eq (m₁ := m₁) (zero_add j).eqSymm) hPair.andE₂
    have hSubW := colVec_subMat_zero (Γ := Δ) W₁ m₁ k₁ (cell idxw₁ zero j) hdLt
    have hVW : Δ ⊢[PRAAx] matEq (colVec Vw₁ m₁ j)
        (colVec (subMat W₁ zero zero m₁ k₁) m₁ (cell idxw₁ zero j)) m₁ one :=
      matEq_trans hColV (matEq_symm hSubW)
    have hMulD := matMul_colVec D₁ Vw₁ m₁ m₁ rw₁ hj
    have hMulC := matMul_colVec C₁ Vw₁ m₁ m₁ rw₁ hj
    have hMulDW := matMul_colVec D₁ (subMat W₁ zero zero m₁ k₁) m₁ m₁ k₁ hdLt
    have hMulCW := matMul_colVec C₁ (subMat W₁ zero zero m₁ k₁) m₁ m₁ k₁ hdLt
    have hPV0W1 : Δ ⊢[PRAAx] matEq (matMul D₁ (subMat W₁ zero zero m₁ k₁) m₁ m₁ k₁)
        (matMul C₁ (subMat W₁ zero zero m₁ k₁) m₁ m₁ k₁) m₁ k₁ := by
      simpa only [D₁, C₁, W₁, m₁, k₁, Fm.shift, subst_matEq, subst_matMul, subst_subMat,
        PTm.subst_zero, subst_shift_fn] using hPV₀W.shift.wk
    have hColEq := colVec_congr_matEq hPV0W1 hdLt
    have hStep : Δ ⊢[PRAAx] matEq (colVec (matMul D₁ Vw₁ m₁ m₁ rw₁) m₁ j)
        (colVec (matMul C₁ Vw₁ m₁ m₁ rw₁) m₁ j) m₁ one :=
      matEq_trans hMulD
        (matEq_trans (matMul_congr_right D₁ m₁ m₁ one hVW)
          (matEq_trans (matEq_symm hMulDW)
            (matEq_trans hColEq
              (matEq_trans hMulCW
                (matEq_trans (matMul_congr_right C₁ m₁ m₁ one (matEq_symm hVW))
                  (matEq_symm hMulC))))))
    have hDShift : Syn.shift (matMul D Vw m m rw) = matMul D₁ Vw₁ m₁ m₁ rw₁ := by
      simp only [D₁, Vw₁, m₁, rw₁, Syn.shift, subst_matMul]
    have hCShift : Syn.shift (matMul C Vw m m rw) = matMul C₁ Vw₁ m₁ m₁ rw₁ := by
      simp only [C₁, Vw₁, m₁, rw₁, Syn.shift, subst_matMul]
    rw [hDShift, hCShift]
    exact hStep
  have hDPVw : Γ ⊢[PRAAx] matEq (matMul D (metricProjector G Vw m rw) m m m)
      (matMul C (metricProjector G Vw m rw) m m m) m m := by
    unfold metricProjector
    have p1D : Γ ⊢[PRAAx] _ := matMul_assoc D (matMul Vw (ratInv (metricGram G Vw m rw) rw) m rw rw) (transpose Vw m rw) m m rw m
    have p2D : Γ ⊢[PRAAx] _ := matMul_assoc D (matMul (matMul Vw (ratInv (metricGram G Vw m rw) rw) m rw rw) (transpose Vw m rw) m rw m) G m m m m
    have p1C : Γ ⊢[PRAAx] _ := matMul_assoc C (matMul Vw (ratInv (metricGram G Vw m rw) rw) m rw rw) (transpose Vw m rw) m m rw m
    have p2C : Γ ⊢[PRAAx] _ := matMul_assoc C (matMul (matMul Vw (ratInv (metricGram G Vw m rw) rw) m rw rw) (transpose Vw m rw) m rw m) G m m m m
    have qD : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc D Vw (ratInv (metricGram G Vw m rw) rw) m m rw rw)
    have qC : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc C Vw (ratInv (metricGram G Vw m rw) rw) m m rw rw)
    have qMid : Γ ⊢[PRAAx] _ := matMul_congr_left (ratInv (metricGram G Vw m rw) rw) m rw rw hDVw
    have mid : Γ ⊢[PRAAx] _ := matEq_trans qD (matEq_trans qMid (matEq_symm qC))
    exact matEq_trans (matEq_symm p2D)
      (matEq_trans (matMul_congr_left G m m m (matEq_trans (matEq_symm p1D)
        (matEq_trans (matMul_congr_left (transpose Vw m rw) m rw m mid) p1C))) p2C)
  have hDQW : Γ ⊢[PRAAx] matEq (matMul D QW m m m) (matMul C QW m m m) m m :=
    matEq_trans (matMul_congr_right D m m m (matEq_symm hPVw_eq))
      (matEq_trans hDPVw (matMul_congr_right C m m m hPVw_eq))
  have hHsQW : Γ ⊢[PRAAx] hsNormSq G G (matMul QW C m m m) m m ≐ matTrace (matMul C QW m m m) m := by
    unfold hsNormSq hsInner
    have hQadj := rectMetricAdjoint_eq_self_of_selfAdjoint hGnz hQW_orth.andE₂
    have hCadj := rectMetricAdjoint_eq_self_of_selfAdjoint hGnz hC.andE₂
    have hAdj := matEq_trans (rectMetricAdjoint_mul G G G QW C m m m hGnz)
      (matMul_congr_matEq hCadj hQadj)
    have hProd1 := matEq_trans (matMul_congr_left (matMul QW C m m m) m m m hAdj)
      (matMul_assoc C QW (matMul QW C m m m) m m m m)
    have hQ2 := matEq_trans (matEq_symm (matMul_assoc QW QW C m m m m))
      (matMul_congr_left C m m m hQW_orth.andE₁)
    have hProd2 := matEq_trans hProd1
      (matEq_trans (matMul_congr_right C m m m hQ2)
        (matEq_symm (matMul_assoc C QW C m m m m)))
    have hTr1 := matTrace_congr_matEq hProd2
    have hCyc := matTrace_mul_cyclic (Γ := Γ) (matMul C QW m m m) C m m
    have hTr2 := matTrace_congr_matEq (matEq_trans (matEq_symm (matMul_assoc C C QW m m m m))
      (matMul_congr_left QW m m m hC.andE₁))
    exact (hTr1.eqTrans hCyc).eqTrans hTr2
  have hHsLe := hsNormSq_left_projector_le G G QW C m m hGsym hGpos hGsym hGpos hQW_orth
  have hHsC : Γ ⊢[PRAAx] hsNormSq G G C m m ≐ natCode gain :=
    ((matTrace_selfAdjoint_sq_eq_hsNormSq G C m hGnz hC.andE₂).eqSymm.eqTrans
      (matTrace_congr_matEq hC.andE₁)).eqTrans hTrC
  have hTraceLe : Γ ⊢[PRAAx] rationalLE (matTrace (matMul D QW m m m) m) (natCode gain) :=
    rationalLE_of_rationalEq
      (rationalEq_of_eq (hHsQW.eqTrans (matTrace_congr_matEq hDQW).eqSymm))
      (rationalEq_of_eq hHsC)
      hHsLe
  exact .andI hDC (.andI hCD (.andI hPV₀W (.andI hDQW hTraceLe)))
where
  colVec_congr_eq {A : PTm (n + 1)} {m₁ i j : PTm (n + 1)} {Γ' : List (Fm PTm (n + 1))}
      (h : Γ' ⊢[PRAAx] i ≐ j) :
      Γ' ⊢[PRAAx] matEq (colVec A m₁ i) (colVec A m₁ j) m₁ one :=
    matEq_congr (.eqRefl _) (congrColVec A (.eqRefl m₁) h) (.eqRefl _) (.eqRefl _)
      (matEq_refl _ m₁ one)
  congrColVec (A : PTm (n + 1)) {m₁ m₁' j j' : PTm (n + 1)} {Γ' : List (Fm PTm (n + 1))}
      (hm : Γ' ⊢[PRAAx] m₁ ≐ m₁') (hj : Γ' ⊢[PRAAx] j ≐ j') :
      Γ' ⊢[PRAAx] colVec A m₁ j ≐ colVec A m₁' j' := by
    have ha : Γ' ⊢[PRAAx] A ≐ A := .eqRefl A
    ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3) with [ha, hm, hj] using [subst_colVec]

/-! ## Section 3: Orbit Greedy Selection (`lm:th:rank`) -/

private theorem shift_le {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {a b : PTm k₁}
    (h : Γ' ⊢[PRAAx] le a b) : (Γ'.map Fm.shift) ⊢[PRAAx] le (Syn.shift a) (Syn.shift b) := by
  simpa only [Fm.shift, subst_shift_fn, subst_le] using h.shift

private theorem shift_rationalLE {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} {x y : PTm k₁}
    (h : Γ' ⊢[PRAAx] rationalLE x y) :
    (Γ'.map Fm.shift) ⊢[PRAAx] rationalLE (Syn.shift x) (Syn.shift y) := by
  simpa only [Fm.shift, subst_shift_fn, subst_rationalLE] using h.shift

private theorem orthProjector_id (G m : PTm n) :
    Γ ⊢[PRAAx] orthProjector G (identityMat m) m :=
  .andI (matMul_id_left (identityMat m) m m) (selfAdjoint_id G m)

private theorem inst2_congr (B : PTm 2) {i i' x x' : PTm n}
    (hi : Γ ⊢[PRAAx] i ≐ i') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] inst2 B i x ≐ inst2 B i' x' := by
  ipra_congr (inst2 B (var 0) (var 1) : PTm 2) with [hi, hx] using [subst_inst2]

/-- Two-cohort Gram-entropy transfer from a rank-fraction lower bound `E · v ≤ E₁ · r`
(`r ≤ m`, `α₁ ≤ α₂`, `1 ≤ E₁`): turns `(E·v) α₁ + (E₁·m ∸ E·v) α₂ ≤ E₁ · γ` into
`r α₁ + (m ∸ r) α₂ ≤ γ`. -/
theorem cohort_gamma_of_rank_fraction (E E1 v r m : PTm n) (α₁ α₂ γ : ZT n)
    (hE1 : Γ ⊢[PRAAx] le one E1)
    (hRank : Γ ⊢[PRAAx] le (E * v) (E1 * r))
    (hr_le_m : Γ ⊢[PRAAx] le r m)
    (hMono : Γ ⊢[PRAAx] zle α₁ α₂)
    (hγ : Γ ⊢[PRAAx] zle (ZT.ofNat (E * v) * α₁ + ZT.ofNat (monus (E1 * m) (E * v)) * α₂)
      (ZT.ofNat E1 * γ)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat r * α₁ + ZT.ofNat (monus m r) * α₂) γ := by
  refine zt_mul_cancel_left_le hE1 ?_
  let d := monus (E1 * r) (E * v)
  let q := monus m r
  let c := monus (E1 * m) (E * v)
  have hE1m : Γ ⊢[PRAAx] le (E * v) (E1 * m) :=
    le_trans hRank (mul_le_mul_left E1 hr_le_m)
  have e1 : Groth.ι (Q.mk Γ E) * Groth.ι (Q.mk Γ v) + Groth.ι (Q.mk Γ d) =
      Groth.ι (Q.mk Γ E1) * Groth.ι (Q.mk Γ r) := by
    simpa only [Q.mk_add, Q.mk_mul, map_add, map_mul] using
      natEq ((eq_add_of_le hRank).eqSymm : Γ ⊢[PRAAx] E * v + d ≐ E1 * r)
  have e2 : Groth.ι (Q.mk Γ r) + Groth.ι (Q.mk Γ q) = Groth.ι (Q.mk Γ m) := by
    simpa only [Q.mk_add, map_add] using
      natEq ((eq_add_of_le hr_le_m).eqSymm : Γ ⊢[PRAAx] r + q ≐ m)
  have e3 : Groth.ι (Q.mk Γ E) * Groth.ι (Q.mk Γ v) + Groth.ι (Q.mk Γ c) =
      Groth.ι (Q.mk Γ E1) * Groth.ι (Q.mk Γ m) := by
    simpa only [Q.mk_add, Q.mk_mul, map_add, map_mul] using
      natEq ((eq_add_of_le hE1m).eqSymm : Γ ⊢[PRAAx] E * v + c ≐ E1 * m)
  refine zle_of_comb (zsl hγ + Groth.ι (Q.mk Γ d) * zsl hMono) ?_
    (nn_add (nn_zsl hγ) (nn_mul (nn_term d) (nn_zsl hMono)))
  zsimp
  ipra_simps
  linear_combination (ZT.toZ Γ α₁ - ZT.toZ Γ α₂) * e1 -
    (Groth.ι (Q.mk Γ E1) * ZT.toZ Γ α₂) * e2 + ZT.toZ Γ α₂ * e3

/-- **Orbit greedy subspace selection under operator domination (`lm:th:rank`)**:
given candidate subspaces `W(g, y) ⊆ Pamb` (`tr(Pamb) = v`) and self-adjoint operators
`F(g, yF)` with `tr(D F_g) ≤ tr(D Q_{W_g})` for all `G`-orthogonal projectors `D` and
`tr((matAvg F - (ρ_num/ρ_den) Pamb)²) ≤ Δ²_num/Δ²_den`, the greedy selector reaches
`K · v ≤ (K + 1) · greedyRank W G N m k y j`. -/
theorem orbit_greedy_selection_of_dom (W F : PTm 2)
    (G Pamb N m k y yF v K a₁ b₁ ρ_num ρ_den Δ2_num Δ2_den j : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hInPamb : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift m) (Syn.shift k))
        (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift k)))
    (hFsa : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      RationalMetricTraceInequalities.selfAdjoint (Syn.shift G)
        (inst2 F (var 0) (Syn.shift yF)) (Syn.shift m)))
    (hDom : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      .all (orthProjector (Syn.shift (Syn.shift G)) (var 0) (Syn.shift (Syn.shift m)) ⟶
        rationalLE
          (matTrace (matMul (var 0) (inst2 F (var 1) (Syn.shift (Syn.shift yF)))
            (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)))
            (Syn.shift (Syn.shift m)))
          (matTrace (matMul (var 0)
            (blockProj (Syn.shift (Syn.shift G)) (inst2 W (var 1) (Syn.shift (Syn.shift y)))
              (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k)))
            (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)))
            (Syn.shift (Syn.shift m))))))
    (hb₁ : Γ ⊢[PRAAx] le one b₁) (hρd : Γ ⊢[PRAAx] le one ρ_den)
    (hΔd : Γ ⊢[PRAAx] le one Δ2_den)
    (hab : Γ ⊢[PRAAx] le a₁ b₁)
    (hρ : Γ ⊢[PRAAx] le (a₁ * ρ_den) (b₁ * ρ_num))
    (hΔ : Γ ⊢[PRAAx] le ((K + one) * Δ2_num * (b₁ * ρ_den) * (b₁ * ρ_den))
      (v * monus (b₁ * ρ_num) (a₁ * ρ_den) * monus (b₁ * ρ_num) (a₁ * ρ_den) * Δ2_den))
    (hVar : let A := matAvg F N yF m
      Γ ⊢[PRAAx] rationalLE
        (matTrace (matMul (matSub A (scaleMat (divide (natCode ρ_num) (natCode ρ_den)) Pamb m m) m m)
                          (matSub A (scaleMat (divide (natCode ρ_num) (natCode ρ_den)) Pamb m m) m m) m m m) m)
        (divide (natCode Δ2_num) (natCode Δ2_den)))
    (hEnough : Γ ⊢[PRAAx] le ((K + one) * pw (monus b₁ a₁) j) (pw b₁ j)) :
    Γ ⊢[PRAAx] le (K * v) ((K + one) * greedyRank W G N m k y j) := by
  let x := greedyParam G N m k y
  have hSeq := greedyBlocks_rankSequence W G Pamb N m k y v j hGsym hGpos hPamb hTrPamb hN hInPamb
  have hSpread : Γ ⊢[PRAAx] spreadGain (greedyRankBody W) b₁ a₁ K (K + one) v j x := by
    unfold spreadGain
    refine .allI (.impI (.impI ?_))
    let t : PTm (n + 1) := var 0
    let G₁ := Syn.shift G
    let Pamb₁ := Syn.shift Pamb
    let N₁ := Syn.shift N
    let m₁ := Syn.shift m
    let k₁ := Syn.shift k
    let y₁ := Syn.shift y
    let yF₁ := Syn.shift yF
    let v₁ := Syn.shift v
    let K₁ := Syn.shift K
    let a₁₁ := Syn.shift a₁
    let b₁₁ := Syn.shift b₁
    let ρn₁ := Syn.shift ρ_num
    let ρd₁ := Syn.shift ρ_den
    let Δn₁ := Syn.shift Δ2_num
    let Δd₁ := Syn.shift Δ2_den
    let j₁ := Syn.shift j
    let Δ₁ := lt t j₁ :: Γ.map Fm.shift
    let Δ := lt (Syn.shift (K + one) * inst2 (greedyRankBody W) t (Syn.shift x)) (K₁ * v₁) :: Δ₁
    let liftΔ {φ : Fm PTm (n + 1)} (h : (Γ.map Fm.shift) ⊢[PRAAx] φ) : Δ ⊢[PRAAx] φ := h.wk.wk
    have ht_lt : Δ ⊢[PRAAx] lt t j₁ := (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt t j₁).wk
    have hPShift : Syn.shift x = greedyParam G₁ N₁ m₁ k₁ y₁ := by
      simp only [x, G₁, N₁, m₁, k₁, y₁, Syn.shift, subst_greedyParam]
    have hK1Shift : Syn.shift (K + one) = K₁ + one := by
      simp only [K₁, Syn.shift, PTm.subst_add, one, PTm.subst_succ, PTm.subst_zero]
    let Vt := greedyBasis W G₁ N₁ m₁ k₁ y₁ t
    let rt := greedyRank W G₁ N₁ m₁ k₁ y₁ t
    let rt1 := greedyRank W G₁ N₁ m₁ k₁ y₁ (succ t)
    let PVt := metricProjector G₁ Vt m₁ rt
    let D := matSub Pamb₁ PVt m₁ m₁
    have hB0 : Δ ⊢[PRAAx] inst2 (greedyRankBody W) t (greedyParam G₁ N₁ m₁ k₁ y₁) ≐ rt :=
      inst2_greedyRankBody W G₁ N₁ m₁ k₁ y₁ t
    have hB1 : Δ ⊢[PRAAx] inst2 (greedyRankBody W) (succ t) (greedyParam G₁ N₁ m₁ k₁ y₁) ≐ rt1 :=
      inst2_greedyRankBody W G₁ N₁ m₁ k₁ y₁ (succ t)
    have hRankGap : Δ ⊢[PRAAx] lt ((K₁ + one) * rt) (K₁ * v₁) := by
      have h0 : Δ ⊢[PRAAx]
          lt (Syn.shift (K + one) * inst2 (greedyRankBody W) t (Syn.shift x)) (K₁ * v₁) := Prf.hyp0
      rw [hPShift, hK1Shift] at h0
      exact le_congr (congrSucc (congrMul (.eqRefl (K₁ + one)) hB0)) (.eqRefl (K₁ * v₁)) h0
    have hGsymΔ : Δ ⊢[PRAAx] symmetric G₁ m₁ := liftΔ (shift_symmetric hGsym)
    have hGposΔ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := liftΔ (shift_positivePivots hGpos)
    have hPambΔ : Δ ⊢[PRAAx] orthProjector G₁ Pamb₁ m₁ := liftΔ (shift_orthProjector hPamb)
    have hNΔ : Δ ⊢[PRAAx] le one N₁ := liftΔ (shift_le_one hN)
    have hInPambΔ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        matEq (matMul (Syn.shift Pamb₁) (subMat (inst2 W (var 0) (Syn.shift y₁)) zero zero
          (Syn.shift m₁) (Syn.shift k₁)) (Syn.shift m₁) (Syn.shift m₁) (Syn.shift k₁))
          (subMat (inst2 W (var 0) (Syn.shift y₁)) zero zero (Syn.shift m₁) (Syn.shift k₁))
          (Syn.shift m₁) (Syn.shift k₁)) := liftΔ (shift_hInPamb W hInPamb)
    have hTrPambΔ : Δ ⊢[PRAAx] rationalEq (matTrace Pamb₁ m₁) (natCode v₁) := liftΔ (by
      simpa only [Pamb₁, m₁, v₁, Fm.shift, subst_rationalEq, subst_matTrace, subst_natCode,
        subst_shift_fn] using hTrPamb.shift)
    have hInv := greedyBlocks_invariant W G₁ Pamb₁ N₁ m₁ k₁ y₁ t
      hGsymΔ hGposΔ hPambΔ hNΔ hInPambΔ
    have hPosT : Δ ⊢[PRAAx] positivePivots (metricGram G₁ Vt m₁ rt) rt := hInv.andE₁
    have hPambVt : Δ ⊢[PRAAx] matEq (matMul Pamb₁ Vt m₁ m₁ rt) Vt m₁ rt := hInv.andE₂.andE₁
    have hPVt_orth : Δ ⊢[PRAAx] orthProjector G₁ PVt m₁ := hInv.andE₂.andE₂.andE₁
    have hPambPVt : Δ ⊢[PRAAx] matEq (matMul Pamb₁ PVt m₁ m₁ m₁) PVt m₁ m₁ :=
      hInv.andE₂.andE₂.andE₂.andE₁
    have hTrPVt : Δ ⊢[PRAAx] rationalEq (matTrace PVt m₁) (natCode rt) :=
      rationalEq_of_eq hInv.andE₂.andE₂.andE₂.andE₂.andE₂
    have hComp := projector_complement_rank G₁ Pamb₁ PVt v₁ rt m₁
      hGsymΔ hGposΔ hPambΔ hPVt_orth hPambPVt hTrPambΔ hTrPVt
    have hD_orth : Δ ⊢[PRAAx] orthProjector G₁ D m₁ := hComp.andE₁
    have hPambD : Δ ⊢[PRAAx] matEq (matMul Pamb₁ D m₁ m₁ m₁) D m₁ m₁ := hComp.andE₂.andE₁
    have hrt_le_v : Δ ⊢[PRAAx] le rt v₁ := hComp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    let l := monus v₁ rt
    have hTrD : Δ ⊢[PRAAx] rationalEq (matTrace D m₁) (natCode l) :=
      hComp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
    have hl_eq : Δ ⊢[PRAAx] rt + l ≐ v₁ := (eq_add_of_le hrt_le_v).eqSymm
    have hl_v : Δ ⊢[PRAAx] le v₁ ((K₁ + one) * l) := by
      have h1 := le_of_lt hRankGap
      have h2 : Δ ⊢[PRAAx] le ((K₁ + one) * rt + v₁) (K₁ * v₁ + v₁) := add_le_add_right v₁ h1
      have eA : Δ ⊢[PRAAx] K₁ * v₁ + v₁ ≐ (K₁ + one) * v₁ := by ipra_ring
      have eB : Δ ⊢[PRAAx] (K₁ + one) * v₁ ≐ (K₁ + one) * (rt + l) :=
        congrMul (.eqRefl _) hl_eq.eqSymm
      have eC : Δ ⊢[PRAAx] (K₁ + one) * (rt + l) ≐ (K₁ + one) * rt + (K₁ + one) * l := by
        ipra_ring
      exact ipra_le_of_add_le_add_left (le_congr (.eqRefl _) ((eA.eqTrans eB).eqTrans eC) h2)
    let pick := greedyPick W G₁ Vt rt N₁ m₁ k₁ y₁
    let gain_pick := absorbGain G₁ Vt (inst2 W pick y₁) m₁ rt k₁
    have hFsaΔ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        RationalMetricTraceInequalities.selfAdjoint (Syn.shift G₁)
          (inst2 F (var 0) (Syn.shift yF₁)) (Syn.shift m₁)) := liftΔ (by
      simpa only [G₁, N₁, yF₁, m₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_selfAdjoint, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
        Syn.up_zero] using hFsa.shift)
    have hAsa : Δ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G₁ (matAvg F N₁ yF₁ m₁) m₁ :=
      selfAdjoint_matAvg F G₁ N₁ yF₁ m₁ hFsaΔ
    have hDom1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        .all (orthProjector (Syn.shift (Syn.shift G₁)) (var 0) (Syn.shift (Syn.shift m₁)) ⟶
          rationalLE
            (matTrace (matMul (var 0) (inst2 F (var 1) (Syn.shift (Syn.shift yF₁)))
              (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₁)))
              (Syn.shift (Syn.shift m₁)))
            (matTrace (matMul (var 0)
              (blockProj (Syn.shift (Syn.shift G₁)) (inst2 W (var 1) (Syn.shift (Syn.shift y₁)))
                (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift k₁)))
              (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₁)))
              (Syn.shift (Syn.shift m₁))))) := by
      simpa only [G₁, N₁, m₁, k₁, y₁, yF₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_orthProjector, subst_rationalLE, subst_matTrace, subst_matMul, subst_inst2,
        subst_blockProj, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero,
        up_up_one] using hDom.shift
    have hDomΔ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        .all (orthProjector (Syn.shift (Syn.shift G₁)) (var 0) (Syn.shift (Syn.shift m₁)) ⟶
          rationalLE
            (matTrace (matMul (var 0) (inst2 F (var 1) (Syn.shift (Syn.shift yF₁)))
              (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₁)))
              (Syn.shift (Syn.shift m₁)))
            (matTrace (matMul (var 0)
              (blockProj (Syn.shift (Syn.shift G₁)) (inst2 W (var 1) (Syn.shift (Syn.shift y₁)))
                (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift k₁)))
              (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₁)))
              (Syn.shift (Syn.shift m₁))))) := liftΔ hDom1
    have hAvgBound : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        rationalLE
          (matTrace (matMul (Syn.shift D) (inst2 F (var 0) (Syn.shift yF₁))
            (Syn.shift m₁) (Syn.shift m₁) (Syn.shift m₁)) (Syn.shift m₁))
          (Syn.shift (natCode gain_pick))) := by
      refine .allI (.impI ?_)
      let g : PTm (n + 2) := var 0
      let Δ' := lt g (Syn.shift N₁) :: Δ.map Fm.shift
      let G₂ := Syn.shift G₁
      let Pamb₂ := Syn.shift Pamb₁
      let N₂ := Syn.shift N₁
      let m₂ := Syn.shift m₁
      let k₂ := Syn.shift k₁
      let y₂ := Syn.shift y₁
      let yF₂ := Syn.shift yF₁
      let Vt₂ := Syn.shift Vt
      let rt₂ := Syn.shift rt
      let D₂ := Syn.shift D
      let Wg := inst2 W g y₂
      have hDom2_raw : (Δ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
          .all (orthProjector (Syn.shift (Syn.shift G₂)) (var 0) (Syn.shift (Syn.shift m₂)) ⟶
            rationalLE
              (matTrace (matMul (var 0) (inst2 F (var 1) (Syn.shift (Syn.shift yF₂)))
                (Syn.shift (Syn.shift m₂)) (Syn.shift (Syn.shift m₂)) (Syn.shift (Syn.shift m₂)))
                (Syn.shift (Syn.shift m₂)))
              (matTrace (matMul (var 0)
                (blockProj (Syn.shift (Syn.shift G₂)) (inst2 W (var 1) (Syn.shift (Syn.shift y₂)))
                  (Syn.shift (Syn.shift m₂)) (Syn.shift (Syn.shift k₂)))
                (Syn.shift (Syn.shift m₂)) (Syn.shift (Syn.shift m₂)) (Syn.shift (Syn.shift m₂)))
                (Syn.shift (Syn.shift m₂))))) := by
        simpa only [G₂, N₂, m₂, k₂, y₂, yF₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
          subst_orthProjector, subst_rationalLE, subst_matTrace, subst_matMul, subst_inst2,
          subst_blockProj, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero,
          up_up_one] using hDomΔ.shift
      have hDomInst1 := (hDom2_raw.wk (ψ := lt g N₂)).allE g
      simp only [Fm.subst_imp, Fm.subst_all, subst_lt, subst_orthProjector, subst_rationalLE,
        subst_matTrace, subst_matMul, subst_inst2, subst_blockProj, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift, subst_up_shift, Syn.up_zero, Syn.up_succ, up_one] at hDomInst1
      have hDomAtG := hDomInst1.impE (Prf.hyp0 : Δ' ⊢[PRAAx] lt g N₂)
      have hDomInst2 := hDomAtG.allE D₂
      simp only [Fm.subst_imp, subst_orthProjector, subst_rationalLE, subst_matTrace, subst_matMul,
        subst_inst2, subst_blockProj, Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hDomInst2
      have hD₂ : Δ' ⊢[PRAAx] orthProjector G₂ D₂ m₂ := (shift_orthProjector hD_orth).wk
      have hTraceDom := hDomInst2.impE hD₂
      have hInWg : Δ' ⊢[PRAAx] matEq (matMul Pamb₂ (subMat Wg zero zero m₂ k₂) m₂ m₂ k₂)
          (subMat Wg zero zero m₂ k₂) m₂ k₂ := by
        have hS1 : (Δ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
            matEq (matMul (Syn.shift Pamb₂) (subMat (inst2 W (var 0) (Syn.shift y₂)) zero zero
              (Syn.shift m₂) (Syn.shift k₂)) (Syn.shift m₂) (Syn.shift m₂) (Syn.shift k₂))
              (subMat (inst2 W (var 0) (Syn.shift y₂)) zero zero (Syn.shift m₂) (Syn.shift k₂))
              (Syn.shift m₂) (Syn.shift k₂)) := by
          simpa only [Pamb₂, N₂, y₂, m₂, k₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
            subst_matEq, subst_matMul, subst_subMat, subst_inst2, PTm.subst_zero, subst_up_shift,
            subst_shift_fn, Syn.subst_var, Syn.up_zero] using hInPambΔ.shift
        have hI := (hS1.wk (ψ := lt g N₂)).allE g
        simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_subMat, subst_inst2,
          PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hI
        exact hI.impE (Prf.hyp0 : Δ' ⊢[PRAAx] lt g N₂)
      have hSubComp := kernelCompProj_sub_complement G₂ Pamb₂ Vt₂ Wg m₂ rt₂ k₂
        (shift_symmetric hGsymΔ).wk (shift_positivePivots hGposΔ).wk
        (by simpa only [G₂, Vt₂, m₂, rt₂, Fm.shift, subst_positivePivots, subst_metricGram,
          subst_shift_fn] using hPosT.shift.wk)
        (shift_orthProjector hPambΔ).wk
        (by simpa only [Pamb₂, Vt₂, m₂, rt₂, Fm.shift, subst_matEq, subst_matMul,
          subst_shift_fn] using hPambVt.shift.wk)
        hInWg
      have hD₂Eq : D₂ = matSub Pamb₂ (metricProjector G₂ Vt₂ m₂ rt₂) m₂ m₂ := by
        simp only [D₂, D, PVt, Pamb₂, Vt₂, rt₂, G₂, m₂, Syn.shift, subst_matSub,
          subst_metricProjector]
      have hCompLe : Δ' ⊢[PRAAx] rationalLE
          (matTrace (matMul D₂ (blockProj G₂ Wg m₂ k₂) m₂ m₂ m₂) m₂)
          (natCode (absorbGain G₂ Vt₂ Wg m₂ rt₂ k₂)) := by
        rw [hD₂Eq]
        exact hSubComp.andE₂.andE₂.andE₂.andE₂
      have hGainShift : Syn.shift gain_pick =
          absorbGain G₂ Vt₂ (inst2 W (greedyPick W G₂ Vt₂ rt₂ N₂ m₂ k₂ y₂) y₂) m₂ rt₂ k₂ := by
        simp only [gain_pick, pick, G₂, Vt₂, rt₂, N₂, m₂, k₂, y₂, Syn.shift, subst_absorbGain,
          subst_inst2, subst_greedyPick, subst_greedyParam]
      have hMax : Δ' ⊢[PRAAx] rationalLE (natCode (absorbGain G₂ Vt₂ Wg m₂ rt₂ k₂))
          (Syn.shift (natCode gain_pick)) := by
        have hM := natCode_order _ _ (greedyPick_maximal_gain W (Γ := Δ')
          (G := G₂) (V := Vt₂) (r := rt₂) (N := N₂) (m := m₂) (k := k₂) (y := y₂) (g := g)
          (Prf.hyp0 : Δ' ⊢[PRAAx] lt g N₂))
        have hNatShift : Syn.shift (natCode gain_pick) = natCode (Syn.shift gain_pick) := by
          simp only [Syn.shift, subst_natCode]
        rw [hNatShift, hGainShift]
        exact hM
      exact transitive (transitive hTraceDom hCompLe) hMax
    have hAvgD : Δ ⊢[PRAAx] rationalLE (matTrace (matMul D (matAvg F N₁ yF₁ m₁) m₁ m₁ m₁) m₁)
        (natCode gain_pick) := matTrace_mul_matAvg_le F D (natCode gain_pick) N₁ yF₁ m₁ hNΔ hAvgBound
    have hAvgLeft : Δ ⊢[PRAAx] rationalLE (matTrace (matMul (matAvg F N₁ yF₁ m₁) D m₁ m₁ m₁) m₁)
        (divide (natCode gain_pick) (natCode one)) :=
      rationalLE_of_rationalEq
        (rationalEq_of_eq (matTrace_mul_cyclic (Γ := Δ) D (matAvg F N₁ yF₁ m₁) m₁ m₁))
        (rationalEq_symm (rationalEq_of_divide_natCode_one gain_pick))
        hAvgD
    have hb₁Δ : Δ ⊢[PRAAx] le one b₁₁ := liftΔ (shift_le_one hb₁)
    have hρdΔ : Δ ⊢[PRAAx] le one ρd₁ := liftΔ (shift_le_one hρd)
    have hΔdΔ : Δ ⊢[PRAAx] le one Δd₁ := liftΔ (shift_le_one hΔd)
    have habΔ : Δ ⊢[PRAAx] le a₁₁ b₁₁ := liftΔ (shift_le hab)
    have hρΔ : Δ ⊢[PRAAx] le (a₁₁ * ρd₁) (b₁₁ * ρn₁) := liftΔ (by
      simpa only [a₁₁, ρd₁, b₁₁, ρn₁, Fm.shift, subst_le, PTm.subst_mul, subst_shift_fn] using
        hρ.shift)
    have hΔΔ : Δ ⊢[PRAAx] le ((K₁ + one) * Δn₁ * (b₁₁ * ρd₁) * (b₁₁ * ρd₁))
        (v₁ * monus (b₁₁ * ρn₁) (a₁₁ * ρd₁) * monus (b₁₁ * ρn₁) (a₁₁ * ρd₁) * Δd₁) := liftΔ (by
      simpa only [K₁, Δn₁, b₁₁, ρd₁, v₁, ρn₁, a₁₁, Δd₁, Fm.shift, subst_le, PTm.subst_add,
        PTm.subst_mul, PTm.subst_monus, one, PTm.subst_succ, PTm.subst_zero, subst_shift_fn] using
        hΔ.shift)
    have hVarΔ : Δ ⊢[PRAAx] rationalLE
        (matTrace (matMul (matSub (matAvg F N₁ yF₁ m₁)
          (scaleMat (divide (natCode ρn₁) (natCode ρd₁)) Pamb₁ m₁ m₁) m₁ m₁)
          (matSub (matAvg F N₁ yF₁ m₁)
          (scaleMat (divide (natCode ρn₁) (natCode ρd₁)) Pamb₁ m₁ m₁) m₁ m₁) m₁ m₁ m₁) m₁)
        (divide (natCode Δn₁) (natCode Δd₁)) := liftΔ (by
      simpa only [N₁, yF₁, m₁, ρn₁, ρd₁, Pamb₁, Δn₁, Δd₁, Fm.shift, subst_rationalLE,
        subst_matTrace, subst_matMul, subst_matSub, subst_matAvg, subst_scaleMat, subst_divide,
        subst_natCode, subst_shift_fn] using hVar.shift)
    have hStepRaw := matrix_orbit_step_gain G₁ (matAvg F N₁ yF₁ m₁) Pamb₁ D v₁ K₁ a₁₁ b₁₁
      ρn₁ ρd₁ Δn₁ Δd₁ l gain_pick one m₁ hGsymΔ hGposΔ hAsa hPambΔ hD_orth hPambD
      hb₁Δ hρdΔ hΔdΔ (le_refl one) habΔ hρΔ hΔΔ hl_v hTrD hVarΔ hAvgLeft
    have hGain : Δ ⊢[PRAAx] le (a₁₁ * l) (b₁₁ * gain_pick) :=
      le_congr (by ipra_ring) (.eqRefl _) hStepRaw
    have hAbsPick := absorbCols_kernel_complement G₁ Vt (inst2 W pick y₁) m₁ rt k₁
      hGsymΔ hGposΔ hPosT
    have hr1_eq : Δ ⊢[PRAAx] rt1 ≐ rt + gain_pick :=
      (greedyRank_succ (Γ := Δ) W G₁ N₁ m₁ k₁ y₁ t).eqTrans hAbsPick.andE₂.andE₂.andE₁
    have hAdd := add_le_add_left (b₁₁ * rt + a₁₁ * rt) hGain
    have eL1 : Δ ⊢[PRAAx] a₁₁ * rt + a₁₁ * l ≐ a₁₁ * v₁ :=
      (by ipra_ring : Δ ⊢[PRAAx] a₁₁ * rt + a₁₁ * l ≐ a₁₁ * (rt + l)).eqTrans
        (congrMul (.eqRefl a₁₁) hl_eq)
    have eL : Δ ⊢[PRAAx] b₁₁ * rt + a₁₁ * rt + a₁₁ * l ≐ b₁₁ * rt + a₁₁ * v₁ :=
      (by ipra_ring : Δ ⊢[PRAAx] b₁₁ * rt + a₁₁ * rt + a₁₁ * l ≐
        b₁₁ * rt + (a₁₁ * rt + a₁₁ * l)).eqTrans (congrAdd (.eqRefl (b₁₁ * rt)) eL1)
    have eR1 : Δ ⊢[PRAAx] b₁₁ * rt + b₁₁ * gain_pick ≐ b₁₁ * rt1 :=
      (by ipra_ring : Δ ⊢[PRAAx] b₁₁ * rt + b₁₁ * gain_pick ≐ b₁₁ * (rt + gain_pick)).eqTrans
        (congrMul (.eqRefl b₁₁) hr1_eq.eqSymm)
    have eR : Δ ⊢[PRAAx] b₁₁ * rt + a₁₁ * rt + b₁₁ * gain_pick ≐ b₁₁ * rt1 + a₁₁ * rt :=
      (by ipra_ring : Δ ⊢[PRAAx] b₁₁ * rt + a₁₁ * rt + b₁₁ * gain_pick ≐
        (b₁₁ * rt + b₁₁ * gain_pick) + a₁₁ * rt).eqTrans (congrAdd eR1 (.eqRefl (a₁₁ * rt)))
    have hFinal := le_congr eL eR hAdd
    have hOut : Δ ⊢[PRAAx] le (b₁₁ * inst2 (greedyRankBody W) t (Syn.shift x) + a₁₁ * v₁)
        (b₁₁ * inst2 (greedyRankBody W) (succ t) (Syn.shift x) +
          a₁₁ * inst2 (greedyRankBody W) t (Syn.shift x)) := by
      rw [hPShift]
      exact le_congr
        (congrAdd (congrMul (.eqRefl b₁₁) hB0.eqSymm) (.eqRefl (a₁₁ * v₁)))
        (congrAdd (congrMul (.eqRefl b₁₁) hB1.eqSymm) (congrMul (.eqRefl a₁₁) hB0.eqSymm))
        hFinal
    exact hOut
  have hFrac := orbit_rank_fraction (greedyRankBody W) a₁ b₁ K v j x hb₁ hab hSeq hSpread hEnough
  exact le_congr (.eqRefl (K * v))
    (congrMul (.eqRefl (K + one)) (inst2_greedyRankBody W G N m k y j)) hFrac

/-- Quadratic-envelope operator body `(g, (yB, m)) ↦ 2 B_g - B_g²`. -/
def quadEnvBody (B : PTm 2) : PTm 2 :=
  let Bg := inst2 B (var 0) (fstT (var 1))
  let m := sndT (var 1)
  matSub (scaleMat (natCode two) Bg m m) (matMul Bg Bg m m m) m m

/-- Pointwise evaluation of `quadEnvBody B`. -/
theorem inst2_quadEnvBody (B : PTm 2) (g y m : PTm n) :
    Γ ⊢[PRAAx] inst2 (quadEnvBody B) g (pairT y m) ≐
      matSub (scaleMat (natCode two) (inst2 B g y) m m)
        (matMul (inst2 B g y) (inst2 B g y) m m m) m m := by
  have hB : Γ ⊢[PRAAx] inst2 B g (fstT (pairT y m)) ≐ inst2 B g y :=
    inst2_congr B (.eqRefl g) (fst_pair y m)
  have hM : Γ ⊢[PRAAx] sndT (pairT y m) ≐ m := snd_pair y m
  have hCg : Γ ⊢[PRAAx]
      matSub (scaleMat (natCode two) (inst2 B g (fstT (pairT y m))) (sndT (pairT y m)) (sndT (pairT y m)))
        (matMul (inst2 B g (fstT (pairT y m))) (inst2 B g (fstT (pairT y m)))
          (sndT (pairT y m)) (sndT (pairT y m)) (sndT (pairT y m)))
        (sndT (pairT y m)) (sndT (pairT y m)) ≐
      matSub (scaleMat (natCode two) (inst2 B g y) m m)
        (matMul (inst2 B g y) (inst2 B g y) m m m) m m := by
    ipra_congr (matSub (scaleMat (natCode two) (var 0) (var 1) (var 1))
        (matMul (var 0) (var 0) (var 1) (var 1) (var 1)) (var 1) (var 1) : PTm 2)
      with [hB, hM] using [subst_matSub, subst_scaleMat, subst_matMul, subst_natCode, PTm.subst_num]
  change Γ ⊢[PRAAx] Syn.subst ![g, pairT y m]
      (matSub (scaleMat (natCode two) (inst2 B (var 0) (fstT (var 1))) (sndT (var 1)) (sndT (var 1)))
        (matMul (inst2 B (var 0) (fstT (var 1))) (inst2 B (var 0) (fstT (var 1)))
          (sndT (var 1)) (sndT (var 1)) (sndT (var 1)))
        (sndT (var 1)) (sndT (var 1))) ≐ _
  simp only [subst_matSub, subst_scaleMat, subst_matMul, subst_natCode, subst_inst2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, two, one,
    PTm.subst_succ, PTm.subst_zero]
  exact hCg

/-- **Quadratic-envelope specialization of `orbit_greedy_selection_of_dom` (`lm:th:rank`)**:
for any `G`-self-adjoint family `B_g` supported inside `blockProj G W_g` (`Q_{W_g} B_g = B_g`),
automatic majorization `tr(D (2 B_g - B_g²)) ≤ tr(D Q_{W_g})` gives `K · v ≤ (K + 1) · r_j`. -/
theorem orbit_greedy_selection_quad_envelope (W B : PTm 2)
    (G Pamb N m k y yB v K a₁ b₁ ρ_num ρ_den Δ2_num Δ2_den j : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hInPamb : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift m) (Syn.shift k))
        (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift k)))
    (hBsa : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      RationalMetricTraceInequalities.selfAdjoint (Syn.shift G)
        (inst2 B (var 0) (Syn.shift yB)) (Syn.shift m)))
    (hBsub : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (blockProj (Syn.shift G) (inst2 W (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift k))
        (inst2 B (var 0) (Syn.shift yB)) (Syn.shift m) (Syn.shift m) (Syn.shift m))
        (inst2 B (var 0) (Syn.shift yB)) (Syn.shift m) (Syn.shift m)))
    (hb₁ : Γ ⊢[PRAAx] le one b₁) (hρd : Γ ⊢[PRAAx] le one ρ_den)
    (hΔd : Γ ⊢[PRAAx] le one Δ2_den)
    (hab : Γ ⊢[PRAAx] le a₁ b₁)
    (hρ : Γ ⊢[PRAAx] le (a₁ * ρ_den) (b₁ * ρ_num))
    (hΔ : Γ ⊢[PRAAx] le ((K + one) * Δ2_num * (b₁ * ρ_den) * (b₁ * ρ_den))
      (v * monus (b₁ * ρ_num) (a₁ * ρ_den) * monus (b₁ * ρ_num) (a₁ * ρ_den) * Δ2_den))
    (hVar : let A := matAvg (quadEnvBody B) N (pairT yB m) m
      Γ ⊢[PRAAx] rationalLE
        (matTrace (matMul (matSub A (scaleMat (divide (natCode ρ_num) (natCode ρ_den)) Pamb m m) m m)
                          (matSub A (scaleMat (divide (natCode ρ_num) (natCode ρ_den)) Pamb m m) m m) m m m) m)
        (divide (natCode Δ2_num) (natCode Δ2_den)))
    (hEnough : Γ ⊢[PRAAx] le ((K + one) * pw (monus b₁ a₁) j) (pw b₁ j)) :
    Γ ⊢[PRAAx] le (K * v) ((K + one) * greedyRank W G N m k y j) := by
  have hFsa : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      RationalMetricTraceInequalities.selfAdjoint (Syn.shift G)
        (inst2 (quadEnvBody B) (var 0) (Syn.shift (pairT yB m))) (Syn.shift m)) := by
    refine .allI (.impI ?_)
    let g : PTm (n + 1) := var 0
    let G₁ := Syn.shift G
    let N₁ := Syn.shift N
    let yB₁ := Syn.shift yB
    let m₁ := Syn.shift m
    let Δ := lt g N₁ :: Γ.map Fm.shift
    have hBsa1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        RationalMetricTraceInequalities.selfAdjoint (Syn.shift G₁)
          (inst2 B (var 0) (Syn.shift yB₁)) (Syn.shift m₁)) := by
      simpa only [G₁, N₁, yB₁, m₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_selfAdjoint, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
        Syn.up_zero] using hBsa.shift
    have hInst := (hBsa1.wk (ψ := lt g N₁)).allE g
    simp only [Fm.subst_imp, subst_lt, subst_selfAdjoint, subst_inst2, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] at hInst
    have hBgSA := hInst.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt g N₁)
    have hEnvSA : Δ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G₁
        (matSub (scaleMat (natCode two) (inst2 B g yB₁) m₁ m₁)
          (matMul (inst2 B g yB₁) (inst2 B g yB₁) m₁ m₁ m₁) m₁ m₁) m₁ :=
      selfAdjoint_sub (selfAdjoint_scale hBgSA) (selfAdjoint_sq hBgSA)
    have hEnv := selfAdjoint_congr_matEq (matEq_of_eq (inst2_quadEnvBody B g yB₁ m₁).eqSymm) hEnvSA
    have hPShift : Syn.shift (pairT yB m) = pairT yB₁ m₁ := by
      simp only [yB₁, m₁, Syn.shift, subst_pairT]
    rw [hPShift]
    exact hEnv
  have hDom : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      .all (orthProjector (Syn.shift (Syn.shift G)) (var 0) (Syn.shift (Syn.shift m)) ⟶
        rationalLE
          (matTrace (matMul (var 0) (inst2 (quadEnvBody B) (var 1) (Syn.shift (Syn.shift (pairT yB m))))
            (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)))
            (Syn.shift (Syn.shift m)))
          (matTrace (matMul (var 0)
            (blockProj (Syn.shift (Syn.shift G)) (inst2 W (var 1) (Syn.shift (Syn.shift y)))
              (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k)))
            (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)))
            (Syn.shift (Syn.shift m))))) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let g : PTm (n + 2) := var 1
    let D : PTm (n + 2) := var 0
    let G₂ := Syn.shift (Syn.shift G)
    let N₂ := Syn.shift (Syn.shift N)
    let yB₂ := Syn.shift (Syn.shift yB)
    let y₂ := Syn.shift (Syn.shift y)
    let m₂ := Syn.shift (Syn.shift m)
    let k₂ := Syn.shift (Syn.shift k)
    let Δ₁ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let Δ₂ := orthProjector G₂ D m₂ :: Δ₁.map Fm.shift
    have hBsa1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        RationalMetricTraceInequalities.selfAdjoint (Syn.shift (Syn.shift G))
          (inst2 B (var 0) (Syn.shift (Syn.shift yB))) (Syn.shift (Syn.shift m))) := by
      simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_selfAdjoint, subst_inst2,
        subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero] using hBsa.shift
    have hBsa2 : (Δ₁.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
        RationalMetricTraceInequalities.selfAdjoint (Syn.shift G₂)
          (inst2 B (var 0) (Syn.shift yB₂)) (Syn.shift m₂)) := by
      simpa only [G₂, N₂, yB₂, m₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_selfAdjoint, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
        Syn.up_zero] using (hBsa1.wk (ψ := lt (var 0) (Syn.shift N))).shift
    have hBsub1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        matEq (matMul (blockProj (Syn.shift (Syn.shift G)) (inst2 W (var 0) (Syn.shift (Syn.shift y)))
          (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k)))
          (inst2 B (var 0) (Syn.shift (Syn.shift yB))) (Syn.shift (Syn.shift m))
          (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)))
          (inst2 B (var 0) (Syn.shift (Syn.shift yB))) (Syn.shift (Syn.shift m))
          (Syn.shift (Syn.shift m))) := by
      simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
        subst_blockProj, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
        Syn.up_zero] using hBsub.shift
    have hBsub2 : (Δ₁.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
        matEq (matMul (blockProj (Syn.shift G₂) (inst2 W (var 0) (Syn.shift y₂))
          (Syn.shift m₂) (Syn.shift k₂))
          (inst2 B (var 0) (Syn.shift yB₂)) (Syn.shift m₂) (Syn.shift m₂) (Syn.shift m₂))
          (inst2 B (var 0) (Syn.shift yB₂)) (Syn.shift m₂) (Syn.shift m₂)) := by
      simpa only [G₂, N₂, y₂, yB₂, m₂, k₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_matEq, subst_matMul, subst_blockProj, subst_inst2, subst_up_shift, subst_shift_fn,
        Syn.subst_var, Syn.up_zero] using (hBsub1.wk (ψ := lt (var 0) (Syn.shift N))).shift
    have hgLt : Δ₂ ⊢[PRAAx] lt g N₂ := by
      have h0 : Δ₂ ⊢[PRAAx] lt (var (Fin.succ (0 : Fin (n + 1)))) N₂ := by
        simpa only [N₂, Fm.shift, subst_lt, subst_shift_fn, Syn.subst_var] using
          (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt (var 0) (Syn.shift N)).shift.wk
      exact h0
    have hD_orth : Δ₂ ⊢[PRAAx] orthProjector G₂ D m₂ := Prf.hyp0
    have hBsaI := (hBsa2.wk (ψ := orthProjector G₂ D m₂)).allE g
    simp only [Fm.subst_imp, subst_lt, subst_selfAdjoint, subst_inst2, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] at hBsaI
    have hBgSA := hBsaI.impE hgLt
    have hBsubI := (hBsub2.wk (ψ := orthProjector G₂ D m₂)).allE g
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_blockProj, subst_inst2,
      Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hBsubI
    have hBgSub := hBsubI.impE hgLt
    have hGsym2 : Δ₂ ⊢[PRAAx] symmetric G₂ m₂ := (shift_symmetric (shift_symmetric hGsym).wk).wk
    have hGpos2 : Δ₂ ⊢[PRAAx] positivePivots G₂ m₂ :=
      (shift_positivePivots (shift_positivePivots hGpos).wk).wk
    have hQorth : Δ₂ ⊢[PRAAx] orthProjector G₂ (blockProj G₂ (inst2 W g y₂) m₂ k₂) m₂ :=
      (absorbCols_kernel_complement G₂ (zeroMat m₂ zero) (inst2 W g y₂) m₂ zero k₂
        hGsym2 hGpos2 (positivePivots_zero _)).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hQuad := trace_quad_le_projector G₂ D (blockProj G₂ (inst2 W g y₂) m₂ k₂)
      (inst2 B g yB₂) m₂ hGsym2 hGpos2 hD_orth hQorth hBgSA hBgSub
    have hEnvEq : Δ₂ ⊢[PRAAx] matTrace (matMul D (inst2 (quadEnvBody B) g (pairT yB₂ m₂)) m₂ m₂ m₂) m₂ ≐
        matTrace (matMul D (matSub (scaleMat (natCode two) (inst2 B g yB₂) m₂ m₂)
          (matMul (inst2 B g yB₂) (inst2 B g yB₂) m₂ m₂ m₂) m₂ m₂) m₂ m₂ m₂) m₂ :=
      matTrace_congr_matEq (matMul_congr_right D m₂ m₂ m₂
        (matEq_of_eq (inst2_quadEnvBody B g yB₂ m₂)))
    have hPShift : Syn.shift (Syn.shift (pairT yB m)) = pairT yB₂ m₂ := by
      simp only [yB₂, m₂, Syn.shift, subst_pairT]
    rw [hPShift]
    exact rationalLE_of_rationalEq (rationalEq_of_eq hEnvEq.eqSymm) (rationalEq_refl _) hQuad
  exact orbit_greedy_selection_of_dom W (quadEnvBody B) G Pamb N m k y (pairT yB m)
    v K a₁ b₁ ρ_num ρ_den Δ2_num Δ2_den j
    hGsym hGpos hPamb hTrPamb hN hInPamb hFsa hDom hb₁ hρd hΔd hab hρ hΔ hVar hEnough

/-- **Orbit greedy subspace selection + two-cohort Gram log-determinant bound (`lm:th:rank`)**:
selects `V_j = greedyBasis W G N m k y j` via `orbit_greedy_selection_of_dom`, completes
`B = completeBasis G V_j m r_j`, and certifies `det B ≠ 0`, `Q ≠ 0`, and `D · log|Q| ≤ γ`. -/
theorem orbit_greedy_completeBasis_gram_log_under (W F : PTm 2)
    (G Pamb N m k y yF v K a₁ b₁ ρ_num ρ_den Δ2_num Δ2_den j a_blk d_blk a_amb d_amb D : PTm n)
    (α₁ α₂ γ : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hInPamb : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift m) (Syn.shift k))
        (subMat (inst2 W (var 0) (Syn.shift y)) zero zero (Syn.shift m) (Syn.shift k))
        (Syn.shift m) (Syn.shift k)))
    (hShortW : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
        rationalLE (quadForm (Syn.shift (Syn.shift G))
          (colVec (inst2 W (var 1) (Syn.shift (Syn.shift y))) (Syn.shift (Syn.shift m)) (var 0))
          (Syn.shift (Syn.shift m)))
          (Syn.shift (Syn.shift (ratio a_blk d_blk))))))
    (hFsa : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      RationalMetricTraceInequalities.selfAdjoint (Syn.shift G)
        (inst2 F (var 0) (Syn.shift yF)) (Syn.shift m)))
    (hDom : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      .all (orthProjector (Syn.shift (Syn.shift G)) (var 0) (Syn.shift (Syn.shift m)) ⟶
        rationalLE
          (matTrace (matMul (var 0) (inst2 F (var 1) (Syn.shift (Syn.shift yF)))
            (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)))
            (Syn.shift (Syn.shift m)))
          (matTrace (matMul (var 0)
            (blockProj (Syn.shift (Syn.shift G)) (inst2 W (var 1) (Syn.shift (Syn.shift y)))
              (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k)))
            (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)))
            (Syn.shift (Syn.shift m))))))
    (hb₁ : Γ ⊢[PRAAx] le one b₁) (hρd : Γ ⊢[PRAAx] le one ρ_den)
    (hΔd : Γ ⊢[PRAAx] le one Δ2_den)
    (hab : Γ ⊢[PRAAx] le a₁ b₁)
    (hρ : Γ ⊢[PRAAx] le (a₁ * ρ_den) (b₁ * ρ_num))
    (hΔ : Γ ⊢[PRAAx] le ((K + one) * Δ2_num * (b₁ * ρ_den) * (b₁ * ρ_den))
      (v * monus (b₁ * ρ_num) (a₁ * ρ_den) * monus (b₁ * ρ_num) (a₁ * ρ_den) * Δ2_den))
    (hVar : let A := matAvg F N yF m
      Γ ⊢[PRAAx] rationalLE
        (matTrace (matMul (matSub A (scaleMat (divide (natCode ρ_num) (natCode ρ_den)) Pamb m m) m m)
                          (matSub A (scaleMat (divide (natCode ρ_num) (natCode ρ_den)) Pamb m m) m m) m m m) m)
        (divide (natCode Δ2_num) (natCode Δ2_den)))
    (hEnough : Γ ⊢[PRAAx] le ((K + one) * pw (monus b₁ a₁) j) (pw b₁ j))
    (hGCap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (cell (Syn.shift G) (var 0) (var 0)) (Syn.shift (ratio a_amb d_amb))))
    (hRate1 : Γ ⊢[PRAAx] under a_blk d_blk D α₁)
    (hRate2 : Γ ⊢[PRAAx] under a_amb d_amb D α₂)
    (hMono : Γ ⊢[PRAAx] zle α₁ α₂)
    (hγ : Γ ⊢[PRAAx] zle
      (ZT.ofNat (K * v) * α₁ + ZT.ofNat (monus ((K + one) * m) (K * v)) * α₂)
      (ZT.ofNat (K + one) * γ)) :
    let Vj := greedyBasis W G N m k y j
    let rj := greedyRank W G N m k y j
    let B := completeBasis G Vj m rj
    let Q := determinant (gramMatrix G B m) m
    Γ ⊢[PRAAx] nonzero (determinant B m) ⋏ nonzero Q ⋏
      under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro Vj rj B Q
  have hRank := orbit_greedy_selection_of_dom W F G Pamb N m k y yF v K a₁ b₁
    ρ_num ρ_den Δ2_num Δ2_den j hGsym hGpos hPamb hTrPamb hN hInPamb hFsa hDom
    hb₁ hρd hΔd hab hρ hΔ hVar hEnough
  have hInv := greedyBlocks_invariant W G Pamb N m k y j hGsym hGpos hPamb hN hInPamb
  have hPosJ := hInv.andE₁
  have hPJ_orth := hInv.andE₂.andE₂.andE₁
  have hTrPJ := hInv.andE₂.andE₂.andE₂.andE₂.andE₂
  have hComp := projector_complement_rank G (identityMat m) (metricProjector G Vj m rj) m rj m
    hGsym hGpos (orthProjector_id G m) hPJ_orth (matMul_id_left _ m m)
    (rationalEq_of_eq (matTrace_id m)) (rationalEq_of_eq hTrPJ)
  have hrj_le_m := hComp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hCols := greedyBlocks_short_cols W G N m k y a_blk d_blk j hGsym hGpos hN hShortW
  have hE1 : Γ ⊢[PRAAx] le one (K + one) := by ipra_pos
  have hγ_eff := cohort_gamma_of_rank_fraction K (K + one) v rj m α₁ α₂ γ
    hE1 hRank hrj_le_m hMono hγ
  exact completeBasis_gram_log_under G Vj m rj a_blk d_blk a_amb d_amb D α₁ α₂ γ
    hD hGsym hGpos hPosJ hCols hGCap hRate1 hRate2 hγ_eff

/-! ## Section 4: Near-Isometric Translate Greedy Selection (`fr:thm:greedy`) -/

/-- Packed parameters `(G, G0, P0, m, s, y)` for the translate greedy selector. -/
def greedy199Param (G G0 P0 m s y : PTm n) : PTm n :=
  pairT (pairT (pairT G G0) P0) (pairT (pairT m s) y)

ipra_subst greedy199Param [subst_pairT]

/-- Candidate block body `(g, greedy199Param G G0 P0 m s y) ↦ U(g, y) P0`. -/
def translateBlockBody (U : PTm 2) : PTm 2 :=
  let g := var 0
  let p := var 1
  let P0 := sndT (fstT p)
  let ms := fstT (sndT p)
  let m := fstT ms
  let s := sndT ms
  let y := sndT (sndT p)
  matMul (inst2 U g y) P0 m m s

/-- Frame operator summand body `(g, greedy199Param G G0 P0 m s y) ↦ (U(g, y) P0) (U(g, y) P0)^*_{G,G0}`. -/
def translateEnergyBody (U : PTm 2) : PTm 2 :=
  let g := var 0
  let p := var 1
  let G := fstT (fstT (fstT p))
  let G0 := sndT (fstT (fstT p))
  let P0 := sndT (fstT p)
  let ms := fstT (sndT p)
  let m := fstT ms
  let s := sndT ms
  let y := sndT (sndT p)
  let W := matMul (inst2 U g y) P0 m m s
  matMul W (rectMetricAdjoint G G0 W m s) m s m

/-- Pointwise evaluation of `translateBlockBody U`. -/
theorem inst2_translateBlockBody (U : PTm 2) (g G G0 P0 m s y : PTm n) :
    Γ ⊢[PRAAx] inst2 (translateBlockBody U) g (greedy199Param G G0 P0 m s y) ≐
      matMul (inst2 U g y) P0 m m s := by
  let param := greedy199Param G G0 P0 m s y
  have ePair1 : Γ ⊢[PRAAx] fstT param ≐ pairT (pairT G G0) P0 := fst_pair _ _
  have ePair2 : Γ ⊢[PRAAx] sndT param ≐ pairT (pairT m s) y := snd_pair _ _
  have eP0 : Γ ⊢[PRAAx] sndT (fstT param) ≐ P0 :=
    (congrSnd ePair1).eqTrans (snd_pair _ _)
  have eMS : Γ ⊢[PRAAx] fstT (sndT param) ≐ pairT m s :=
    (congrFst ePair2).eqTrans (fst_pair _ _)
  have eM : Γ ⊢[PRAAx] fstT (fstT (sndT param)) ≐ m :=
    (congrFst eMS).eqTrans (fst_pair _ _)
  have eS : Γ ⊢[PRAAx] sndT (fstT (sndT param)) ≐ s :=
    (congrSnd eMS).eqTrans (snd_pair _ _)
  have eY : Γ ⊢[PRAAx] sndT (sndT param) ≐ y :=
    (congrSnd ePair2).eqTrans (snd_pair _ _)
  have eU : Γ ⊢[PRAAx] inst2 U g (sndT (sndT param)) ≐ inst2 U g y :=
    inst2_congr U (.eqRefl g) eY
  have hCg : Γ ⊢[PRAAx]
      matMul (inst2 U g (sndT (sndT param))) (sndT (fstT param))
        (fstT (fstT (sndT param))) (fstT (fstT (sndT param))) (sndT (fstT (sndT param))) ≐
      matMul (inst2 U g y) P0 m m s := by
    ipra_congr (matMul (var 0) (var 1) (var 2) (var 2) (var 3) : PTm 4)
      with [eU, eP0, eM, eS] using [subst_matMul]
  change Γ ⊢[PRAAx] Syn.subst ![g, param]
      (matMul (inst2 U (var 0) (sndT (sndT (var 1)))) (sndT (fstT (var 1)))
        (fstT (fstT (sndT (var 1)))) (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))) ≐ _
  simp only [subst_matMul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hCg

/-- Pointwise evaluation of `translateEnergyBody U`. -/
theorem inst2_translateEnergyBody (U : PTm 2) (g G G0 P0 m s y : PTm n) :
    let W := matMul (inst2 U g y) P0 m m s
    Γ ⊢[PRAAx] inst2 (translateEnergyBody U) g (greedy199Param G G0 P0 m s y) ≐
      matMul W (rectMetricAdjoint G G0 W m s) m s m := by
  intro W
  let param := greedy199Param G G0 P0 m s y
  have ePair1 : Γ ⊢[PRAAx] fstT param ≐ pairT (pairT G G0) P0 := fst_pair _ _
  have ePair2 : Γ ⊢[PRAAx] sndT param ≐ pairT (pairT m s) y := snd_pair _ _
  have eGG0 : Γ ⊢[PRAAx] fstT (fstT param) ≐ pairT G G0 :=
    (congrFst ePair1).eqTrans (fst_pair _ _)
  have eG : Γ ⊢[PRAAx] fstT (fstT (fstT param)) ≐ G :=
    (congrFst eGG0).eqTrans (fst_pair _ _)
  have eG0 : Γ ⊢[PRAAx] sndT (fstT (fstT param)) ≐ G0 :=
    (congrSnd eGG0).eqTrans (snd_pair _ _)
  have eP0 : Γ ⊢[PRAAx] sndT (fstT param) ≐ P0 :=
    (congrSnd ePair1).eqTrans (snd_pair _ _)
  have eMS : Γ ⊢[PRAAx] fstT (sndT param) ≐ pairT m s :=
    (congrFst ePair2).eqTrans (fst_pair _ _)
  have eM : Γ ⊢[PRAAx] fstT (fstT (sndT param)) ≐ m :=
    (congrFst eMS).eqTrans (fst_pair _ _)
  have eS : Γ ⊢[PRAAx] sndT (fstT (sndT param)) ≐ s :=
    (congrSnd eMS).eqTrans (snd_pair _ _)
  have eY : Γ ⊢[PRAAx] sndT (sndT param) ≐ y :=
    (congrSnd ePair2).eqTrans (snd_pair _ _)
  have eU : Γ ⊢[PRAAx] inst2 U g (sndT (sndT param)) ≐ inst2 U g y :=
    inst2_congr U (.eqRefl g) eY
  have hCg : Γ ⊢[PRAAx]
      matMul
        (matMul (inst2 U g (sndT (sndT param))) (sndT (fstT param))
          (fstT (fstT (sndT param))) (fstT (fstT (sndT param))) (sndT (fstT (sndT param))))
        (rectMetricAdjoint (fstT (fstT (fstT param))) (sndT (fstT (fstT param)))
          (matMul (inst2 U g (sndT (sndT param))) (sndT (fstT param))
            (fstT (fstT (sndT param))) (fstT (fstT (sndT param))) (sndT (fstT (sndT param))))
          (fstT (fstT (sndT param))) (sndT (fstT (sndT param))))
        (fstT (fstT (sndT param))) (sndT (fstT (sndT param))) (fstT (fstT (sndT param))) ≐
      matMul W (rectMetricAdjoint G G0 W m s) m s m := by
    ipra_congr (let Wv := matMul (var 0) (var 3) (var 4) (var 4) (var 5)
        matMul Wv (rectMetricAdjoint (var 1) (var 2) Wv (var 4) (var 5))
          (var 4) (var 5) (var 4) : PTm 6)
      with [eU, eG, eG0, eP0, eM, eS]
      using [subst_matMul, subst_rectMetricAdjoint, vec6_5]
  change Γ ⊢[PRAAx] Syn.subst ![g, param]
      (let Wv := matMul (inst2 U (var 0) (sndT (sndT (var 1)))) (sndT (fstT (var 1)))
        (fstT (fstT (sndT (var 1)))) (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
      matMul Wv
        (rectMetricAdjoint (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) Wv
          (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))))
        (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (fstT (fstT (sndT (var 1))))) ≐ _
  simp only [subst_matMul, subst_rectMetricAdjoint, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hCg

private theorem quadForm_isometry {G U v m : PTm n}
    (hU : Γ ⊢[PRAAx] isMetricIsometry G U m) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (matMul U v m m one) m) (quadForm G v m) := by
  unfold quadForm bilinearForm
  have a1 : Γ ⊢[PRAAx] _ := matMul_congr_left G one m m (transpose_matMul U v m m one)
  have a2 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose v m one) (transpose U m m) G one m m m
  have a3 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul U v m m one) one m one (matEq_trans a1 a2)
  have a4 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose v m one)
    (matMul (transpose U m m) G m m m) (matMul U v m m one) one m m one
  have a5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul (transpose U m m) G m m m) U v m m m one)
  have a6 : Γ ⊢[PRAAx] _ := matMul_congr_left v m m one hU
  have a7 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose v m one) one m one (matEq_trans a5 a6)
  have a8 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose v m one) G v one m m one)
  exact matEq_at (matEq_trans a3 (matEq_trans a4 (matEq_trans a7 a8))) zero_lt_one zero_lt_one

/-- Exact trace energy identity for a `G`-orthogonal projector `D` and translate `W`:
`tr(D W W^*) = ‖D W‖²_{G, G0}`. -/
theorem matTrace_translateEnergy_eq_hsNormSq (G G0 D W m s : PTm n)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hD : Γ ⊢[PRAAx] orthProjector G D m) :
    Γ ⊢[PRAAx] matTrace (matMul D (matMul W (rectMetricAdjoint G G0 W m s) m s m) m m m) m ≐
      hsNormSq G G0 (matMul D W m m s) m s := by
  unfold hsNormSq hsInner
  have hAdj1 := rectMetricAdjoint_mul G G G0 D W m m s hGnz
  have hDadj := rectMetricAdjoint_eq_self_of_selfAdjoint hGnz hD.andE₂
  have hAdj := matEq_trans hAdj1 (matMul_congr_right (rectMetricAdjoint G G0 W m s) s m m hDadj)
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul D W m m s) s m s hAdj
  have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (rectMetricAdjoint G G0 W m s) D (matMul D W m m s) s m m s
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc D D W m m m s)
  have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left W m m s hD.andE₁
  have p5 : Γ ⊢[PRAAx] _ := matMul_congr_right (rectMetricAdjoint G G0 W m s) s m s (matEq_trans p3 p4)
  have hL : Γ ⊢[PRAAx] matTrace (matMul (rectMetricAdjoint G G0 (matMul D W m m s) m s)
      (matMul D W m m s) s m s) s ≐
      matTrace (matMul (rectMetricAdjoint G G0 W m s) (matMul D W m m s) s m s) s :=
    matTrace_congr_matEq (matEq_trans p1 (matEq_trans p2 p5))
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul (rectMetricAdjoint G G0 W m s) (matMul D W m m s) s m s) s ≐
      matTrace (matMul (matMul D W m m s) (rectMetricAdjoint G G0 W m s) m s m) m :=
    matTrace_mul_cyclic (rectMetricAdjoint G G0 W m s) (matMul D W m m s) s m
  have hR : Γ ⊢[PRAAx] matTrace (matMul (matMul D W m m s) (rectMetricAdjoint G G0 W m s) m s m) m ≐
      matTrace (matMul D (matMul W (rectMetricAdjoint G G0 W m s) m s m) m m m) m :=
    matTrace_congr_matEq (matMul_assoc D W (rectMetricAdjoint G G0 W m s) m m s m)
  exact ((hL.eqTrans hCyc).eqTrans hR).eqSymm

/-- **Source-domain rank-matching projector `C_k` for step absorption**:
given `W` inside `Pamb` and `Kc = kernelCompBasis G V₀ W m r₀ s` (`gain = absorbGain`),
the `G0`-orthogonal projector `C_k = blockProj G0 (W^* Kc) s gain` satisfies
`orthProjector G0 C_k s`, `tr(C_k) = k_src ≤ gain`, `k_src ≤ s`, and `(D W) C_k = D W`
with `D = Pamb - PV₀`. -/
theorem source_kernel_complement_projector (G G0 Pamb V0 W m r0 s : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hG0sym : Γ ⊢[PRAAx] symmetric G0 s) (hG0pos : Γ ⊢[PRAAx] positivePivots G0 s)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V0 m r0) r0)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hPambV0 : Γ ⊢[PRAAx] matEq (matMul Pamb V0 m m r0) V0 m r0)
    (hPambW : Γ ⊢[PRAAx] matEq (matMul Pamb W m m s) W m s) :
    let PV0 := metricProjector G V0 m r0
    let D := matSub Pamb PV0 m m
    let Kc := kernelCompBasis G V0 W m r0 s
    let gain := absorbGain G V0 W m r0 s
    let T := matMul (rectMetricAdjoint G G0 W m s) Kc s m gain
    let Ck := blockProj G0 T s gain
    let k_src := absorbGain G0 (zeroMat s zero) T s zero gain
    Γ ⊢[PRAAx] orthProjector G0 Ck s ⋏
      matTrace Ck s ≐ natCode k_src ⋏
      le k_src gain ⋏
      le k_src s ⋏
      matEq (matMul (matMul D W m m s) Ck m s s) (matMul D W m m s) m s := by
  intro PV0 D Kc gain T Ck k_src
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hG0nz := symmetric_positive_nonzero G0 s hG0sym hG0pos
  have hWsub : Γ ⊢[PRAAx] matEq (subMat W zero zero m s) W m s := subMat_full W m s
  have hPambWsub : Γ ⊢[PRAAx] matEq (matMul Pamb (subMat W zero zero m s) m m s)
      (subMat W zero zero m s) m s :=
    matEq_trans (matMul_congr_right Pamb m m s hWsub) (matEq_trans hPambW (matEq_symm hWsub))
  have hAbs := absorbCols_kernel_complement G V0 W m r0 s hGsym hGpos hPos0
  let C := kernelCompProj G V0 W m r0 s
  have hC_orth : Γ ⊢[PRAAx] orthProjector G C m := hAbs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hAbs0 := absorbCols_kernel_complement G0 (zeroMat s zero) T s zero gain
    hG0sym hG0pos (positivePivots_zero _)
  have hCk_orth : Γ ⊢[PRAAx] orthProjector G0 Ck s :=
    hAbs0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hTrCk : Γ ⊢[PRAAx] matTrace Ck s ≐ natCode k_src :=
    hAbs0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hk_le_gain : Γ ⊢[PRAAx] le k_src gain := absorbGain_le_cols G0 (zeroMat s zero) T s zero gain
  have hCompS := projector_complement_rank G0 (identityMat s) Ck s k_src s
    hG0sym hG0pos (orthProjector_id G0 s) hCk_orth (matMul_id_left Ck s s)
    (rationalEq_of_eq (matTrace_id s)) (rationalEq_of_eq hTrCk)
  have hk_le_s : Γ ⊢[PRAAx] le k_src s := hCompS.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hCkT : Γ ⊢[PRAAx] matEq (matMul Ck T s s gain) T s gain := by
    have hVSub := hAbs0.andE₂.andE₂.andE₂.andE₂.andE₁
    have hEqV := hAbs0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have hZAdd : Γ ⊢[PRAAx] matEq (matAdd (metricProjector G0 (zeroMat s zero) s zero) Ck s s)
        (matAdd (zeroMat s s) Ck s s) s s :=
      matAdd_congr_matEq (metricProjector_zero_cols G0 (zeroMat s zero) s) (matEq_refl Ck s s)
    have hV_Ck : Γ ⊢[PRAAx] matEq
        (metricProjector G0 (absorbBasis G0 (zeroMat s zero) T s zero gain) s
          (absorbRank G0 (zeroMat s zero) T s zero gain)) Ck s s :=
      matEq_trans hEqV (matEq_trans hZAdd (matAdd_zero_left Ck s s))
    have hTsub := subMat_full (Γ := Γ) T s gain
    have h1 := matEq_trans (matMul_congr_left (subMat T zero zero s gain) s s gain (matEq_symm hV_Ck)) hVSub
    exact matEq_trans (matMul_congr_right Ck s s gain (matEq_symm hTsub)) (matEq_trans h1 hTsub)
  let R := matMul (matMul (ratInv (metricGram G Kc m gain) gain) (transpose Kc m gain) gain gain m) G gain m m
  have hCR : Γ ⊢[PRAAx] matEq C (matMul Kc R m gain m) m m := by
    unfold C kernelCompProj metricProjector R Kc gain
    have p1 : Γ ⊢[PRAAx] _ := matMul_assoc Kc (ratInv (metricGram G Kc m gain) gain)
      (transpose Kc m gain) m gain gain m
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left G m m m p1
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc Kc
      (matMul (ratInv (metricGram G Kc m gain) gain) (transpose Kc m gain) gain gain m) G m gain m m
    exact matEq_trans p2 p3
  have hWCR : Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G G0 W m s) C s m m)
      (matMul T R s gain m) s m :=
    matEq_trans (matMul_congr_right (rectMetricAdjoint G G0 W m s) s m m hCR)
      (matEq_symm (matMul_assoc (rectMetricAdjoint G G0 W m s) Kc R s m gain m))
  have hCkTR : Γ ⊢[PRAAx] matEq (matMul Ck (matMul T R s gain m) s s m) (matMul T R s gain m) s m :=
    matEq_trans (matEq_symm (matMul_assoc Ck T R s s gain m)) (matMul_congr_left R s gain m hCkT)
  have hCkWC : Γ ⊢[PRAAx] matEq (matMul Ck (matMul (rectMetricAdjoint G G0 W m s) C s m m) s s m)
      (matMul (rectMetricAdjoint G G0 W m s) C s m m) s m :=
    matEq_trans (matMul_congr_right Ck s s m hWCR) (matEq_trans hCkTR (matEq_symm hWCR))
  have hAdjEq := rectMetricAdjoint_congr_matEq (G₁ := G0) (G₂ := G) hCkWC
  have hAdjL : Γ ⊢[PRAAx] matEq
      (rectMetricAdjoint G0 G (matMul Ck (matMul (rectMetricAdjoint G G0 W m s) C s m m) s s m) s m)
      (matMul (matMul C W m m s) Ck m s s) m s := by
    have p1 : Γ ⊢[PRAAx] _ := rectMetricAdjoint_mul G0 G0 G Ck
      (matMul (rectMetricAdjoint G G0 W m s) C s m m) s s m hG0nz
    have pCk := rectMetricAdjoint_eq_self_of_selfAdjoint hG0nz hCk_orth.andE₂
    have p2 : Γ ⊢[PRAAx] _ := rectMetricAdjoint_mul G0 G G (rectMetricAdjoint G G0 W m s) C s m m hGnz
    have pC := rectMetricAdjoint_eq_self_of_selfAdjoint hGnz hC_orth.andE₂
    have pW := rectMetricAdjoint_involution hGsym hGnz hG0sym hG0nz (A := W) (M := m) (N := s)
    have pMid := matEq_trans p2 (matMul_congr_matEq pC pW)
    exact matEq_trans p1 (matMul_congr_matEq pMid pCk)
  have hAdjR : Γ ⊢[PRAAx] matEq
      (rectMetricAdjoint G0 G (matMul (rectMetricAdjoint G G0 W m s) C s m m) s m)
      (matMul C W m m s) m s := by
    have p2 : Γ ⊢[PRAAx] _ := rectMetricAdjoint_mul G0 G G (rectMetricAdjoint G G0 W m s) C s m m hGnz
    have pC := rectMetricAdjoint_eq_self_of_selfAdjoint hGnz hC_orth.andE₂
    have pW := rectMetricAdjoint_involution hGsym hGnz hG0sym hG0nz (A := W) (M := m) (N := s)
    exact matEq_trans p2 (matMul_congr_matEq pC pW)
  have hCWCk : Γ ⊢[PRAAx] matEq (matMul (matMul C W m m s) Ck m s s) (matMul C W m m s) m s :=
    matEq_trans (matEq_symm hAdjL) (matEq_trans hAdjEq hAdjR)
  have hKSub := kernelCompProj_sub_complement G Pamb V0 W m r0 s
    hGsym hGpos hPos0 hPamb hPambV0 hPambWsub
  have hDW_CW : Γ ⊢[PRAAx] matEq (matMul D W m m s) (matMul C W m m s) m s := by
    have h1 := hKSub.andE₂.andE₂.andE₁
    exact matEq_trans (matMul_congr_right D m m s (matEq_symm hWsub))
      (matEq_trans h1 (matMul_congr_right C m m s hWsub))
  have hDWCk : Γ ⊢[PRAAx] matEq (matMul (matMul D W m m s) Ck m s s) (matMul D W m m s) m s :=
    matEq_trans (matMul_congr_left Ck m s s hDW_CW) (matEq_trans hCWCk (matEq_symm hDW_CW))
  exact .andI hCk_orth (.andI hTrCk (.andI hk_le_gain (.andI hk_le_s hDWCk)))

/-- **Projector energy majorant along a near-isometric translate**:
for `W = U P0` with `Uᵀ G U = G` and `W ⊆ Pamb`, the translate residual energy
`tr(D W W^*)` is bounded by the source energy `tr(C_k (P0^* P0))`. -/
theorem translate_energy_le_source_projector (G G0 Pamb V0 U P0 m r0 s : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hG0sym : Γ ⊢[PRAAx] symmetric G0 s) (hG0pos : Γ ⊢[PRAAx] positivePivots G0 s)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V0 m r0) r0)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hPambV0 : Γ ⊢[PRAAx] matEq (matMul Pamb V0 m m r0) V0 m r0)
    (hU : Γ ⊢[PRAAx] isMetricIsometry G U m)
    (hPambW : Γ ⊢[PRAAx] matEq (matMul Pamb (matMul U P0 m m s) m m s) (matMul U P0 m m s) m s) :
    let W := matMul U P0 m m s
    let D := matSub Pamb (metricProjector G V0 m r0) m m
    let Kc := kernelCompBasis G V0 W m r0 s
    let gain := absorbGain G V0 W m r0 s
    let T := matMul (rectMetricAdjoint G G0 W m s) Kc s m gain
    let Ck := blockProj G0 T s gain
    Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul D (matMul W (rectMetricAdjoint G G0 W m s) m s m) m m m) m)
      (matTrace (matMul Ck (matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s) s s s) s) := by
  intro W D Kc gain T Ck
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hG0nz := symmetric_positive_nonzero G0 s hG0sym hG0pos
  have hGramNZ := symmetric_positive_nonzero (metricGram G V0 m r0) r0
    (metricGram_symmetric G V0 m r0 hGsym) hPos0
  have hPV0_orth := orthProjector_metricProjector G V0 m r0 hGsym hGramNZ
  have hPambPV0 : Γ ⊢[PRAAx] matEq (matMul Pamb (metricProjector G V0 m r0) m m m)
      (metricProjector G V0 m r0) m m := by
    unfold metricProjector
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Pamb V0 (ratInv (metricGram G V0 m r0) r0) m m r0 r0)
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left (ratInv (metricGram G V0 m r0) r0) m r0 r0 hPambV0
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb (matMul V0 (ratInv (metricGram G V0 m r0) r0) m r0 r0)
      (transpose V0 m r0) m m r0 m
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb
      (matMul (matMul V0 (ratInv (metricGram G V0 m r0) r0) m r0 r0) (transpose V0 m r0) m r0 m) G m m m m
    exact matEq_trans (matEq_symm p3)
      (matMul_congr_left G m m m
        (matEq_trans (matEq_symm p2) (matMul_congr_left (transpose V0 m r0) m r0 m (matEq_trans q2 q3))))
  have hD_orth : Γ ⊢[PRAAx] orthProjector G D m :=
    (orthProjector_sub_of_absorb G Pamb (metricProjector G V0 m r0) m
      hGsym hGpos hPamb hPV0_orth hPambPV0).andE₁
  have hSrc := source_kernel_complement_projector G G0 Pamb V0 W m r0 s
    hGsym hGpos hG0sym hG0pos hPos0 hPamb hPambV0 hPambW
  have hCk_orth : Γ ⊢[PRAAx] orthProjector G0 Ck s := hSrc.andE₁
  have hDWCk : Γ ⊢[PRAAx] matEq (matMul (matMul D W m m s) Ck m s s) (matMul D W m m s) m s :=
    hSrc.andE₂.andE₂.andE₂.andE₂
  have eEnergy := matTrace_translateEnergy_eq_hsNormSq G G0 D W m s hGnz hD_orth
  have eAssoc : Γ ⊢[PRAAx] matEq (matMul D W m m s) (matMul D (matMul W Ck m s s) m m s) m s :=
    matEq_trans (matEq_symm hDWCk) (matMul_assoc D W Ck m m s s)
  have eNorm1 : Γ ⊢[PRAAx] hsNormSq G G0 (matMul D W m m s) m s ≐
      hsNormSq G G0 (matMul D (matMul W Ck m s s) m m s) m s :=
    hsNormSq_congr_matEq eAssoc
  have hProjLe := hsNormSq_left_projector_le G G0 D (matMul W Ck m s s) m s
    hGsym hGpos hG0sym hG0pos hD_orth
  have eWCk : Γ ⊢[PRAAx] matEq (matMul W Ck m s s) (matMul U (matMul P0 Ck m s s) m m s) m s :=
    matMul_assoc U P0 Ck m m s s
  have eNorm2 : Γ ⊢[PRAAx] hsNormSq G G0 (matMul W Ck m s s) m s ≐
      hsNormSq G G0 (matMul U (matMul P0 Ck m s s) m m s) m s :=
    hsNormSq_congr_matEq eWCk
  have eIso := hsNormSq_unitary_left G G0 U (matMul P0 Ck m s s) m s hU
  have eSrc : Γ ⊢[PRAAx] hsNormSq G G0 (matMul P0 Ck m s s) m s ≐
      matTrace (matMul Ck (matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s) s s s) s := by
    unfold hsNormSq hsInner
    have p1 : Γ ⊢[PRAAx] _ := rectMetricAdjoint_mul G G0 G0 P0 Ck m s s hG0nz
    have pCk := rectMetricAdjoint_eq_self_of_selfAdjoint hG0nz hCk_orth.andE₂
    have pAdj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G0 (matMul P0 Ck m s s) m s)
        (matMul Ck (rectMetricAdjoint G G0 P0 m s) s s m) s m :=
      matEq_trans p1 (matMul_congr_left (rectMetricAdjoint G G0 P0 m s) s s m pCk)
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul P0 Ck m s s) s m s pAdj
    have q2 : Γ ⊢[PRAAx] _ := matMul_assoc Ck (rectMetricAdjoint G G0 P0 m s) (matMul P0 Ck m s s) s s m s
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (rectMetricAdjoint G G0 P0 m s) P0 Ck s m s s)
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_right Ck s s s q3
    have q5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Ck (matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s) Ck s s s s)
    have hT1 := matTrace_congr_matEq (matEq_trans q1 (matEq_trans q2 (matEq_trans q4 q5)))
    have hCyc := matTrace_mul_cyclic (Γ := Γ) (matMul Ck (matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s) s s s) Ck s s
    have hT2 := matTrace_congr_matEq (matEq_trans
      (matEq_symm (matMul_assoc Ck Ck (matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s) s s s s))
      (matMul_congr_left (matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s) s s s hCk_orth.andE₁))
    exact (hT1.eqTrans hCyc).eqTrans hT2
  exact rationalLE_of_rationalEq
    (rationalEq_of_eq (eEnergy.eqTrans eNorm1).eqSymm)
    (rationalEq_of_eq ((eNorm2.eqTrans eIso).eqTrans eSrc))
    hProjLe

private theorem selfAdjoint_translateEnergy_avg (U : PTm 2) (G G0 P0 N m s y : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hG0sym : Γ ⊢[PRAAx] symmetric G0 s) (hG0pos : Γ ⊢[PRAAx] positivePivots G0 s) :
    Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G
      (matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m) m := by
  refine selfAdjoint_matAvg (translateEnergyBody U) G N (greedy199Param G G0 P0 m s y) m ?_
  refine .allI (.impI ?_)
  let g : PTm (n + 1) := var 0
  let G₁ := Syn.shift G
  let G0₁ := Syn.shift G0
  let P0₁ := Syn.shift P0
  let m₁ := Syn.shift m
  let s₁ := Syn.shift s
  let y₁ := Syn.shift y
  let Δ := lt g (Syn.shift N) :: Γ.map Fm.shift
  let Wg := matMul (inst2 U g y₁) P0₁ m₁ m₁ s₁
  have hEv := inst2_translateEnergyBody (Γ := Δ) U g G₁ G0₁ P0₁ m₁ s₁ y₁
  have hPShift : Syn.shift (greedy199Param G G0 P0 m s y) = greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁ := by
    simp only [G₁, G0₁, P0₁, m₁, s₁, y₁, Syn.shift, subst_greedy199Param]
  have hGsym1 : Δ ⊢[PRAAx] symmetric G₁ m₁ := (shift_symmetric hGsym).wk
  have hGnz1 : Δ ⊢[PRAAx] nonzero (determinant G₁ m₁) :=
    symmetric_positive_nonzero G₁ m₁ hGsym1 (shift_positivePivots hGpos).wk
  have hG0sym1 : Δ ⊢[PRAAx] symmetric G0₁ s₁ := (shift_symmetric hG0sym).wk
  have hG0nz1 : Δ ⊢[PRAAx] nonzero (determinant G0₁ s₁) :=
    symmetric_positive_nonzero G0₁ s₁ hG0sym1 (shift_positivePivots hG0pos).wk
  have hSA : Δ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G₁
      (matMul Wg (rectMetricAdjoint G₁ G0₁ Wg m₁ s₁) m₁ s₁ m₁) m₁ :=
    selfAdjoint_mul_adjoint_right hGsym1 hGnz1 hG0sym1 hG0nz1
  rw [hPShift]
  exact selfAdjoint_congr_matEq (matEq_of_eq hEv.eqSymm) hSA

private theorem scaleMat_natCode_represents (a d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] represents (divide (natCode a) (natCode d)) (ZT.ofNat a) d :=
  nat_ratio_represents a d hd

open RationalProjectedEnergy (energyBudget subst_energyBudget budget_of_near energy_at)

/-- The single-step bound needs only an upper estimate on each source projector. -/
theorem greedy_199_200_step_gain_of_budget (U : PTm 2)
    (G G0 Pamb V0 P0 N m r0 s v a₀ b K y : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hG0sym : Γ ⊢[PRAAx] symmetric G0 s) (hG0pos : Γ ⊢[PRAAx] positivePivots G0 s)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V0 m r0) r0)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hPambV0 : Γ ⊢[PRAAx] matEq (matMul Pamb V0 m m r0) V0 m r0)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hIsoU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      isMetricIsometry (Syn.shift G) (inst2 U (var 0) (Syn.shift y)) (Syn.shift m)))
    (hInPambU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0)
        (Syn.shift m) (Syn.shift m) (Syn.shift s)) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (Syn.shift m) (Syn.shift s)))
    (hBudget : Γ ⊢[PRAAx] energyBudget G0 (matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s) s b)
    (hb : Γ ⊢[PRAAx] le (num 1000) b)
    (hv : Γ ⊢[PRAAx] le one v)
    (hs : Γ ⊢[PRAAx] le one s)
    (ha0_le : Γ ⊢[PRAAx] le a₀ s)
    (h_a0 : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a₀))
    (hK : Γ ⊢[PRAAx] le K (pw b two))
    (hl : Γ ⊢[PRAAx] le v (K * monus v r0))
    (hE2 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (multiply (natCode (v * pw b (num 4))) (matTrace (matMul Eavg Eavg m m m) m))
        (natCode ((pw b (num 4) + num 9) * s * s)))
    (hE1 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (subtract (natCode (pw b (num 4) * a₀)) (natCode (num 5 * s)))
        (multiply (natCode (pw b (num 4))) (matTrace Eavg m))) :
    let param := greedy199Param G G0 P0 m s y
    let g_pick := greedyPick (translateBlockBody U) G V0 r0 N m s param
    let k_pick := absorbGain G V0 (inst2 (translateBlockBody U) g_pick param) m r0 s
    let l := monus v r0
    Γ ⊢[PRAAx] le (num 199 * l * s) (num 200 * v * k_pick) ⋏
      le (num 199 * l * a₀) (num 200 * v * k_pick) := by
  intro param g_pick k_pick l
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans (OrderTactics.one_le_num (by decide)) hb
  let Eavg := matAvg (translateEnergyBody U) N param m
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hG0nz := symmetric_positive_nonzero G0 s hG0sym hG0pos
  have hGramNZ := symmetric_positive_nonzero (metricGram G V0 m r0) r0
    (metricGram_symmetric G V0 m r0 hGsym) hPos0
  have hPV0_orth := orthProjector_metricProjector G V0 m r0 hGsym hGramNZ
  have hTrPV0 := rationalEq_of_eq (metricProjector_trace G V0 m r0 hGramNZ)
  have hPambPV0 : Γ ⊢[PRAAx] matEq (matMul Pamb (metricProjector G V0 m r0) m m m)
      (metricProjector G V0 m r0) m m := by
    unfold metricProjector
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Pamb V0 (ratInv (metricGram G V0 m r0) r0) m m r0 r0)
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left (ratInv (metricGram G V0 m r0) r0) m r0 r0 hPambV0
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb (matMul V0 (ratInv (metricGram G V0 m r0) r0) m r0 r0)
      (transpose V0 m r0) m m r0 m
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc Pamb
      (matMul (matMul V0 (ratInv (metricGram G V0 m r0) r0) m r0 r0) (transpose V0 m r0) m r0 m) G m m m m
    exact matEq_trans (matEq_symm p3)
      (matMul_congr_left G m m m
        (matEq_trans (matEq_symm p2) (matMul_congr_left (transpose V0 m r0) m r0 m (matEq_trans q2 q3))))
  let D := matSub Pamb (metricProjector G V0 m r0) m m
  have hComp := projector_complement_rank G Pamb (metricProjector G V0 m r0) v r0 m
    hGsym hGpos hPamb hPV0_orth hPambPV0 hTrPamb hTrPV0
  have hD_orth : Γ ⊢[PRAAx] orthProjector G D m := hComp.andE₁
  have hPambD : Γ ⊢[PRAAx] matEq (matMul Pamb D m m m) D m m := hComp.andE₂.andE₁
  have hTrD : Γ ⊢[PRAAx] rationalEq (matTrace D m) (natCode l) := hComp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hEavgSA := selfAdjoint_translateEnergy_avg U G G0 P0 N m s y hGsym hGpos hG0sym hG0pos
  have hPambE_g : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (inst2 (translateEnergyBody U) (var 0) (Syn.shift param))
        (Syn.shift m) (Syn.shift m) (Syn.shift m))
        (inst2 (translateEnergyBody U) (var 0) (Syn.shift param)) (Syn.shift m) (Syn.shift m)) := by
    refine .allI (.impI ?_)
    let g : PTm (n + 1) := var 0
    let G₁ := Syn.shift G
    let G0₁ := Syn.shift G0
    let Pamb₁ := Syn.shift Pamb
    let P0₁ := Syn.shift P0
    let N₁ := Syn.shift N
    let m₁ := Syn.shift m
    let s₁ := Syn.shift s
    let y₁ := Syn.shift y
    let Δ := lt g N₁ :: Γ.map Fm.shift
    let Wg := matMul (inst2 U g y₁) P0₁ m₁ m₁ s₁
    have hIn1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        matEq (matMul (Syn.shift Pamb₁) (matMul (inst2 U (var 0) (Syn.shift y₁)) (Syn.shift P0₁)
          (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁)) (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁))
          (matMul (inst2 U (var 0) (Syn.shift y₁)) (Syn.shift P0₁) (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁))
          (Syn.shift m₁) (Syn.shift s₁)) := by
      simpa only [Pamb₁, N₁, y₁, P0₁, m₁, s₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_matEq, subst_matMul, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
        Syn.up_zero] using hInPambU.shift
    have hInI := (hIn1.wk (ψ := lt g N₁)).allE g
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_inst2, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] at hInI
    have hPambWg := hInI.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt g N₁)
    have hPShift : Syn.shift param = greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁ := by
      simp only [param, G₁, G0₁, P0₁, m₁, s₁, y₁, Syn.shift, subst_greedy199Param]
    have hEv := inst2_translateEnergyBody (Γ := Δ) U g G₁ G0₁ P0₁ m₁ s₁ y₁
    have hPambMul : Δ ⊢[PRAAx] matEq
        (matMul Pamb₁ (matMul Wg (rectMetricAdjoint G₁ G0₁ Wg m₁ s₁) m₁ s₁ m₁) m₁ m₁ m₁)
        (matMul Wg (rectMetricAdjoint G₁ G0₁ Wg m₁ s₁) m₁ s₁ m₁) m₁ m₁ :=
      matEq_trans (matEq_symm (matMul_assoc Pamb₁ Wg (rectMetricAdjoint G₁ G0₁ Wg m₁ s₁) m₁ m₁ s₁ m₁))
        (matMul_congr_left (rectMetricAdjoint G₁ G0₁ Wg m₁ s₁) m₁ s₁ m₁ hPambWg)
    rw [hPShift]
    exact matEq_trans (matMul_congr_right Pamb₁ m₁ m₁ m₁ (matEq_of_eq hEv))
      (matEq_trans hPambMul (matEq_symm (matEq_of_eq hEv)))
  have hPambE := matMul_matAvg_absorb_left (translateEnergyBody U) Pamb N param m hPambE_g
  have hEPamb : Γ ⊢[PRAAx] matEq (matMul Eavg Pamb m m m) Eavg m m :=
    selfAdjoint_absorb_right_of_left hGnz hPamb.andE₂ hEavgSA hPambE
  let c := divide (natCode v) (natCode s)
  let Z := matSub (scaleMat c Eavg m m) Pamb m m
  have hZsa : Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G Z m :=
    selfAdjoint_sub (selfAdjoint_scale hEavgSA) hPamb.andE₂
  let rA := matTrace Eavg m
  let rA2 := matTrace (matMul Eavg Eavg m m m) m
  let rZ2 := matTrace (matMul Z Z m m m) m
  let rDZ := matTrace (matMul Z D m m m) m
  let rE := matTrace (matMul D Eavg m m m) m
  let dA := denominatorOf rA
  let dA2 := denominatorOf rA2
  let tA := numeratorOf rA
  let tA2 := numeratorOf rA2
  let d1 := denominatorOf rZ2
  let d2 := denominatorOf rDZ
  let dE := denominatorOf rE
  let dZ := d1 * d2
  let tZ2 := numeratorOf rZ2 * ZT.ofNat d2
  let tDZ := numeratorOf rDZ * ZT.ofNat d1
  let tE := numeratorOf rE
  have hdA : Γ ⊢[PRAAx] le one dA := denominator_positive rA
  have hdA2 : Γ ⊢[PRAAx] le one dA2 := denominator_positive rA2
  have hd1 : Γ ⊢[PRAAx] le one d1 := denominator_positive rZ2
  have hd2 : Γ ⊢[PRAAx] le one d2 := denominator_positive rDZ
  have hdZ : Γ ⊢[PRAAx] le one dZ := by ipra_pos with [hd1, hd2]
  have hdE : Γ ⊢[PRAAx] le one dE := denominator_positive rE
  have hrA2_repr : Γ ⊢[PRAAx] zle (ZT.ofNat (v * pw b (num 4)) * tA2)
      (ZT.ofNat ((pw b (num 4) + num 9) * s * s * dA2)) := by
    have rL := represents_multiply (Γ := Γ) (natCode (v * pw b (num 4))) rA2 _ _ _ _
      (natCode_represents _) (represents_self rA2)
    have hZ := zle_of_rationalLE_repr rL (natCode_represents ((pw b (num 4) + num 9) * s * s))
      (by ipra_pos with [hdA2]) (le_refl one) hE2
    refine zle_of_comb (zsl hZ) ?_ (nn_zsl hZ)
    dsimp only [tA2, dA2]; zsimp; ipra_simps; ring
  have hrA1_repr : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 4) * a₀ * dA) - ZT.ofNat (num 5 * s * dA))
      (ZT.ofNat (pw b (num 4)) * tA) := by
    have rSub := represents_add (Γ := Γ) (natCode (pw b (num 4) * a₀)) (negative (natCode (num 5 * s))) _ _ _ _
      (natCode_represents _) (represents_negative _ _ _ (natCode_represents _))
    have rR := represents_multiply (Γ := Γ) (natCode (pw b (num 4))) rA _ _ _ _
      (natCode_represents _) (represents_self rA)
    have hZ := zle_of_rationalLE_repr rSub rR (by ipra_pos) (by ipra_pos with [hdA]) hE1
    refine zle_of_comb (zsl hZ) ?_ (nn_zsl hZ)
    dsimp only [tA, dA]; zsimp; ipra_simps; ring
  have hDefZ2 : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (s * s * dA * dA2) * tZ2)
      (ZT.ofNat dZ * (ZT.ofNat (v * v * dA) * tA2 - ZT.ofNat (two * v * s * dA2) * tA +
        ZT.ofNat (v * s * s * dA * dA2))) := by
    have hZ_sc : Γ ⊢[PRAAx] matEq Z (matSub (scaleMat c Eavg m m) (scaleMat scalarOne Pamb m m) m m) m m :=
      matSub_congr_matEq (matEq_refl _ m m) (matEq_symm (scaleMat_one Pamb m m))
    have hZ2_eq : Γ ⊢[PRAAx] rZ2 ≐ matTrace (matMul (matSub (scaleMat c Eavg m m) (scaleMat scalarOne Pamb m m) m m)
        (matSub (scaleMat c Eavg m m) (scaleMat scalarOne Pamb m m) m m) m m m) m :=
      matTrace_congr_matEq (matMul_congr_matEq hZ_sc hZ_sc)
    have hLin := matTrace_linear_sub_sq (Γ := Γ) Eavg Pamb c scalarOne m
    have hTrEP : Γ ⊢[PRAAx] matTrace (matMul Eavg Pamb m m m) m ≐ rA :=
      matTrace_congr_matEq hEPamb
    have hTrPP : Γ ⊢[PRAAx] rationalEq (matTrace (matMul Pamb Pamb m m m) m) (natCode v) :=
      rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq hPamb.andE₁)) hTrPamb
    have hS1 : Γ ⊢[PRAAx] rationalEq
        (multiply (multiply (natCode two) (multiply c scalarOne)) (matTrace (matMul Eavg Pamb m m m) m))
        (multiply (multiply (natCode two) c) rA) :=
      rationalEq_multiply_congr
        (rationalEq_multiply_congr (rationalEq_refl _)
          (rationalEq_trans (rationalEq_of_eq (multiply_one_right c)) (rationalEq_recode c)))
        (rationalEq_of_eq hTrEP)
    have hS2 : Γ ⊢[PRAAx] rationalEq (multiply (multiply scalarOne scalarOne) (matTrace (matMul Pamb Pamb m m m) m))
        (natCode v) :=
      rationalEq_trans (rationalEq_multiply_congr
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne))
        hTrPP)
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left (natCode v))) (rationalEq_recode _))
    have hComb := rationalEq_add_congr (rationalEq_refl (multiply (multiply c c) rA2))
      (rationalEq_add_congr (rationalEq_negative_congr hS1) hS2)
    have hReq := rationalEq_trans (rationalEq_of_eq hZ2_eq) (rationalEq_trans hLin hComb)
    have rC := nat_ratio_represents v s hs
    have rRHS := represents_add (multiply (multiply c c) rA2)
      (add (negative (multiply (multiply (natCode two) c) rA)) (natCode v)) _ _ _ _
      (represents_multiply _ _ _ _ _ _ (represents_multiply _ _ _ _ _ _ rC rC) (represents_self rA2))
      (represents_add (negative (multiply (multiply (natCode two) c) rA)) (natCode v) _ _ _ _
        (represents_negative _ _ _ (represents_multiply _ _ _ _ _ _
          (represents_multiply _ _ _ _ _ _ (natCode_represents two) rC) (represents_self rA)))
        (natCode_represents v))
    have hCross := ZT.toZ_eq (zt_eq_of_rationalEq_repr (represents_self rZ2) rRHS hReq)
    apply zt_mul_cancel_left_eq hs
    apply ZT.derive
    dsimp only [dZ, tZ2, d1, d2, dA, dA2, tA, tA2]
    zsimp
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
      Q.mk_add, Q.mk_mul, Q.mk_one, Q.mk_zero, map_add, map_mul, map_one, map_zero] at hCross ⊢
    linear_combination Groth.ι (Q.mk Γ (denominatorOf rDZ)) * hCross
  have hZ2 := trace_Z_sq_bound v s a₀ b dA dA2 dZ tA tA2 tZ2
    hb1 hs hdA hdA2 ha0_le h_a0 hrA2_repr hrA1_repr hDefZ2
  have hDZ : Γ ⊢[PRAAx] zle (-(ZT.ofNat (l * dZ) + ZT.ofNat (num 40000) * tZ2))
      (ZT.ofNat (num 400) * tDZ) := by
    have hLow := matrix_greedy_complement_lower G Z D m hGsym hGpos hZsa hD_orth
    have rL := represents_negative _ _ _
      (represents_add (matTrace D m) (multiply (natCode (num 40000)) rZ2) _ _ _ _
        (represents_of_rationalEq hTrD (natCode_represents l))
        (represents_multiply (natCode (num 40000)) rZ2 _ _ _ _
          (natCode_represents _) (represents_self rZ2)))
    have rR := represents_multiply (Γ := Γ) (natCode (num 400)) rDZ _ _ _ _
      (natCode_represents _) (represents_self rDZ)
    have hZ := zle_of_rationalLE_repr rL rR (by ipra_pos with [hd1]) (by ipra_pos with [hd2]) hLow
    refine zle_of_comb (zsl hZ) ?_ (nn_zsl hZ)
    dsimp only [dZ, tZ2, tDZ, d1, d2]; zsimp; ipra_simps; ring
  have hE_lower : Γ ⊢[PRAAx] zle (ZT.ofNat (s * dE) * (tDZ + ZT.ofNat (l * dZ)))
      (ZT.ofNat (v * dZ) * tE) := by
    have p1 : Γ ⊢[PRAAx] matEq (matMul Z D m m m)
        (matSub (matMul (scaleMat c Eavg m m) D m m m) (matMul Pamb D m m m) m m) m m :=
      matMul_sub_left (scaleMat c Eavg m m) Pamb D m m m
    have p2 : Γ ⊢[PRAAx] matEq (matMul (scaleMat c Eavg m m) D m m m)
        (scaleMat c (matMul Eavg D m m m) m m) m m :=
      scaleMat_mul_right c Eavg D m m m
    have hZD_sub : Γ ⊢[PRAAx] matEq (matMul Z D m m m)
        (matSub (scaleMat c (matMul Eavg D m m m) m m) D m m) m m :=
      matEq_trans p1 (matSub_congr_matEq p2 hPambD)
    have hTr1 : Γ ⊢[PRAAx] rDZ ≐ subtract (multiply c (matTrace (matMul Eavg D m m m) m)) (matTrace D m) :=
      (matTrace_congr_matEq hZD_sub).eqTrans
        ((matTrace_sub (scaleMat c (matMul Eavg D m m m) m m) D m).eqTrans
          (RationalDivision.subtract_congr (matTrace_scale c (matMul Eavg D m m m) m) (.eqRefl _)))
    have hTr2 : Γ ⊢[PRAAx] rationalEq rDZ (add (multiply c rE) (negative (natCode l))) :=
      rationalEq_trans (rationalEq_of_eq hTr1)
        (rationalEq_of_eq (subtract_rationalEq_congr
          (rationalEq_multiply_congr (rationalEq_refl c) (rationalEq_of_eq (matTrace_mul_cyclic Eavg D m m)))
          hTrD))
    have rRHS := represents_add (multiply c rE) (negative (natCode l)) _ _ _ _
      (represents_multiply c rE _ _ _ _ (nat_ratio_represents v s hs) (represents_self rE))
      (represents_negative (natCode l) _ _ (natCode_represents l))
    have hEq := ZT.toZ_eq (zt_eq_of_rationalEq_repr (represents_self rDZ) rRHS hTr2)
    refine zle_of_comb (0 : Groth (Q Γ)) ?_ nn_zero
    dsimp only [dZ, tDZ, dE, tE, d1, d2]
    zsimp
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
      Q.mk_add, Q.mk_mul, Q.mk_one, Q.mk_zero, map_add, map_mul, map_one, map_zero] at hEq ⊢
    linear_combination -Groth.ι (Q.mk Γ (denominatorOf rZ2)) * hEq
  have hE_upper : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 6)) * tE)
      (ZT.ofNat (pw b (num 6) * k_pick * dE + s * dE)) := by
    have hAvgBound : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
        rationalLE
          (matTrace (matMul (Syn.shift D) (inst2 (translateEnergyBody U) (var 0) (Syn.shift param))
            (Syn.shift m) (Syn.shift m) (Syn.shift m)) (Syn.shift m))
          (Syn.shift (divide (natCode (pw b (num 6) * k_pick + s)) (natCode (pw b (num 6)))))) := by
      refine .allI (.impI ?_)
      let g : PTm (n + 1) := var 0
      let G₁ := Syn.shift G
      let G0₁ := Syn.shift G0
      let Pamb₁ := Syn.shift Pamb
      let V0₁ := Syn.shift V0
      let P0₁ := Syn.shift P0
      let N₁ := Syn.shift N
      let m₁ := Syn.shift m
      let r0₁ := Syn.shift r0
      let s₁ := Syn.shift s
      let b₁ := Syn.shift b
      let y₁ := Syn.shift y
      let Δ := lt g N₁ :: Γ.map Fm.shift
      let liftΔ {φ : Fm PTm (n + 1)} (h : (Γ.map Fm.shift) ⊢[PRAAx] φ) : Δ ⊢[PRAAx] φ := h.wk
      have hg : Δ ⊢[PRAAx] lt g N₁ := Prf.hyp0
      have hGsym1 : Δ ⊢[PRAAx] symmetric G₁ m₁ := liftΔ (shift_symmetric hGsym)
      have hGpos1 : Δ ⊢[PRAAx] positivePivots G₁ m₁ := liftΔ (shift_positivePivots hGpos)
      have hG0sym1 : Δ ⊢[PRAAx] symmetric G0₁ s₁ := liftΔ (shift_symmetric hG0sym)
      have hG0pos1 : Δ ⊢[PRAAx] positivePivots G0₁ s₁ := liftΔ (shift_positivePivots hG0pos)
      have hPos01 : Δ ⊢[PRAAx] positivePivots (metricGram G₁ V0₁ m₁ r0₁) r0₁ := liftΔ (by
        simpa only [G₁, V0₁, m₁, r0₁, Fm.shift, subst_positivePivots, subst_metricGram,
          subst_shift_fn] using hPos0.shift)
      have hPamb1 : Δ ⊢[PRAAx] orthProjector G₁ Pamb₁ m₁ := liftΔ (shift_orthProjector hPamb)
      have hPambV01 : Δ ⊢[PRAAx] matEq (matMul Pamb₁ V0₁ m₁ m₁ r0₁) V0₁ m₁ r0₁ := liftΔ (by
        simpa only [Pamb₁, V0₁, m₁, r0₁, Fm.shift, subst_matEq, subst_matMul,
          subst_shift_fn] using hPambV0.shift)
      have hIsoI := (liftΔ (by
        simpa only [G₁, N₁, y₁, m₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
          subst_isMetricIsometry, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
          Syn.up_zero] using hIsoU.shift)).allE g
      simp only [Fm.subst_imp, subst_lt, subst_isMetricIsometry, subst_inst2, Syn.subst_var,
        Syn.inst_zero, subst_inst_shift] at hIsoI
      have hUgIso := hIsoI.impE hg
      have hInI := (liftΔ (by
        simpa only [Pamb₁, N₁, y₁, P0₁, m₁, s₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
          subst_matEq, subst_matMul, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
          Syn.up_zero] using hInPambU.shift)).allE g
      simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_inst2, Syn.subst_var,
        Syn.inst_zero, subst_inst_shift] at hInI
      have hPambWg := hInI.impE hg
      let Wg := matMul (inst2 U g y₁) P0₁ m₁ m₁ s₁
      have hSrc1 := source_kernel_complement_projector G₁ G0₁ Pamb₁ V0₁ Wg m₁ r0₁ s₁
        hGsym1 hGpos1 hG0sym1 hG0pos1 hPos01 hPamb1 hPambV01 hPambWg
      let Kcg := kernelCompBasis G₁ V0₁ Wg m₁ r0₁ s₁
      let gaing := absorbGain G₁ V0₁ Wg m₁ r0₁ s₁
      let Tg := matMul (rectMetricAdjoint G₁ G0₁ Wg m₁ s₁) Kcg s₁ m₁ gaing
      let Ckg := blockProj G0₁ Tg s₁ gaing
      let k_src := absorbGain G0₁ (zeroMat s₁ zero) Tg s₁ zero gaing
      have hCkg_orth : Δ ⊢[PRAAx] orthProjector G0₁ Ckg s₁ := hSrc1.andE₁
      have hTrCkg : Δ ⊢[PRAAx] rationalLE (matTrace Ckg s₁) (natCode k_src) :=
        eq_le (rationalEq_of_eq hSrc1.andE₂.andE₁)
      have hk_gain : Δ ⊢[PRAAx] le k_src gaing := hSrc1.andE₂.andE₂.andE₁
      have hk_s : Δ ⊢[PRAAx] le k_src s₁ := hSrc1.andE₂.andE₂.andE₂.andE₁
      have hTrLe := translate_energy_le_source_projector G₁ G0₁ Pamb₁ V0₁ (inst2 U g y₁) P0₁ m₁ r0₁ s₁
        hGsym1 hGpos1 hG0sym1 hG0pos1 hPos01 hPamb1 hPambV01 hUgIso hPambWg
      let Asrc1 := matMul (rectMetricAdjoint G₁ G0₁ P0₁ m₁ s₁) P0₁ s₁ m₁ s₁
      have hBound : Δ ⊢[PRAAx] energyBudget G0₁ Asrc1 s₁ b₁ := liftΔ (by
        simpa only [Asrc1, G₁, G0₁, P0₁, m₁, s₁, b₁, Fm.shift, subst_energyBudget,
          subst_matMul, subst_rectMetricAdjoint, subst_shift_fn] using hBudget.shift)
      have hb1Δ : Δ ⊢[PRAAx] le one b₁ := liftΔ (shift_le_one hb1)
      have hUp := energy_at hBound hk_s hCkg_orth hTrCkg
      have hCkg_band := transitive hTrLe (by
        have hP6 : Δ ⊢[PRAAx] nonzero (natCode (pw b₁ (num 6))) :=
          natCode_nonzero_of_one_le (pw_one_le hb1Δ (num 6))
        have hInvPos := le_of_lt (natCode_reciprocal_pos (pw_one_le hb1Δ (num 6)))
        have hM := multiply_monotone (reciprocal (natCode (pw b₁ (num 6)))) _ _ hInvPos hUp
        have hL : Δ ⊢[PRAAx] rationalEq
            (multiply (reciprocal (natCode (pw b₁ (num 6))))
              (multiply (natCode (pw b₁ (num 6))) (matTrace (matMul Ckg Asrc1 s₁ s₁ s₁) s₁)))
            (matTrace (matMul Ckg Asrc1 s₁ s₁ s₁) s₁) := by
          have e1 := (multiply_associative (Γ := Δ) (reciprocal (natCode (pw b₁ (num 6))))
            (natCode (pw b₁ (num 6))) (matTrace (matMul Ckg Asrc1 s₁ s₁ s₁) s₁)).eqSymm
          have e2 := rationalEq_multiply_congr
            (rationalEq_of_eq (multiply_reciprocal_left (natCode (pw b₁ (num 6))) hP6))
            (rationalEq_refl (matTrace (matMul Ckg Asrc1 s₁ s₁ s₁) s₁))
          have e3 := rationalEq_trans
            (rationalEq_of_eq (multiply_one_left (Γ := Δ) (matTrace (matMul Ckg Asrc1 s₁ s₁ s₁) s₁)))
            (rationalEq_recode _)
          exact rationalEq_trans (rationalEq_of_eq e1) (rationalEq_trans e2 e3)
        have hR : Δ ⊢[PRAAx] rationalEq
            (multiply (reciprocal (natCode (pw b₁ (num 6)))) (natCode (pw b₁ (num 6) * k_src + s₁)))
            (divide (natCode (pw b₁ (num 6) * k_src + s₁)) (natCode (pw b₁ (num 6)))) :=
          rationalEq_of_eq ((multiply_commutative _ _).eqTrans
            (divide_eq_multiply_reciprocal _ _))
        exact rationalLE_of_rationalEq hL hR hM)
      have hk_pick_max : Δ ⊢[PRAAx] le gaing (Syn.shift k_pick) := by
        have hMax := greedyPick_maximal_gain (translateBlockBody U) (Γ := Δ)
          (G := G₁) (V := V0₁) (r := r0₁) (N := N₁) (m := m₁) (k := s₁)
          (y := greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁) (g := g) hg
        have hBlockEq : Δ ⊢[PRAAx] inst2 (translateBlockBody U) g (greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁) ≐ Wg :=
          inst2_translateBlockBody U g G₁ G0₁ P0₁ m₁ s₁ y₁
        have hL : Δ ⊢[PRAAx] absorbGain G₁ V0₁ (inst2 (translateBlockBody U) g (greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁))
            m₁ r0₁ s₁ ≐ gaing :=
          absorbGain_congr (.eqRefl G₁) (.eqRefl V0₁) hBlockEq (.eqRefl m₁) (.eqRefl r0₁) (.eqRefl s₁)
        have hKShift : Syn.shift k_pick =
            absorbGain G₁ V0₁ (inst2 (translateBlockBody U)
              (greedyPick (translateBlockBody U) G₁ V0₁ r0₁ N₁ m₁ s₁ (greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁))
              (greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁)) m₁ r0₁ s₁ := by
          simp only [k_pick, g_pick, param, G₁, V0₁, r0₁, N₁, m₁, s₁, G0₁, P0₁, y₁, Syn.shift,
            subst_absorbGain, subst_inst2, subst_greedyPick, subst_greedyParam, subst_greedy199Param]
        rw [hKShift]
        exact le_congr hL (.eqRefl _) hMax
      have hk_le_pick : Δ ⊢[PRAAx] le (pw b₁ (num 6) * k_src + s₁) (pw b₁ (num 6) * Syn.shift k_pick + s₁) :=
        add_le_add_right s₁ (mul_le_mul_left (pw b₁ (num 6)) (le_trans hk_gain hk_pick_max))
      have hDivLe : Δ ⊢[PRAAx] rationalLE
          (divide (natCode (pw b₁ (num 6) * k_src + s₁)) (natCode (pw b₁ (num 6))))
          (divide (natCode (pw b₁ (num 6) * Syn.shift k_pick + s₁)) (natCode (pw b₁ (num 6)))) :=
        divide_monotone_num (pw b₁ (num 6)) _ _ (pw_one_le hb1Δ (num 6)) hk_le_pick
      have hBnd := transitive hCkg_band hDivLe
      have hDShift : Syn.shift D = matSub Pamb₁ (metricProjector G₁ V0₁ m₁ r0₁) m₁ m₁ := by
        simp only [D, Pamb₁, G₁, V0₁, m₁, r0₁, Syn.shift, subst_matSub, subst_metricProjector]
      have hPShift : Syn.shift param = greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁ := by
        simp only [param, G₁, G0₁, P0₁, m₁, s₁, y₁, Syn.shift, subst_greedy199Param]
      have hEv := inst2_translateEnergyBody (Γ := Δ) U g G₁ G0₁ P0₁ m₁ s₁ y₁
      have hTrEq : Δ ⊢[PRAAx] matTrace (matMul (Syn.shift D) (inst2 (translateEnergyBody U) g (Syn.shift param))
          m₁ m₁ m₁) m₁ ≐
          matTrace (matMul (matSub Pamb₁ (metricProjector G₁ V0₁ m₁ r0₁) m₁ m₁)
            (matMul Wg (rectMetricAdjoint G₁ G0₁ Wg m₁ s₁) m₁ s₁ m₁) m₁ m₁ m₁) m₁ := by
        rw [hDShift, hPShift]
        exact matTrace_congr_matEq (matMul_congr_right _ m₁ m₁ m₁ (matEq_of_eq hEv))
      have hDivShift : Syn.shift (divide (natCode (pw b (num 6) * k_pick + s)) (natCode (pw b (num 6)))) =
          divide (natCode (pw b₁ (num 6) * Syn.shift k_pick + s₁)) (natCode (pw b₁ (num 6))) := by
        simp only [b₁, s₁, Syn.shift, subst_divide, subst_natCode, PTm.subst_add, PTm.subst_mul,
          subst_ap2, PTm.subst_num]
      rw [hDivShift]
      exact rationalLE_of_rationalEq (rationalEq_of_eq hTrEq.eqSymm) (rationalEq_refl _) hBnd
    have hAvgLe := matTrace_mul_matAvg_le (translateEnergyBody U) D
      (divide (natCode (pw b (num 6) * k_pick + s)) (natCode (pw b (num 6)))) N param m hN hAvgBound
    have rR := nat_ratio_represents (pw b (num 6) * k_pick + s) (pw b (num 6)) (pw_one_le hb1 (num 6))
    have hZ := zle_of_rationalLE_repr (represents_self rE) rR hdE (pw_one_le hb1 (num 6)) hAvgLe
    refine zle_of_comb (zsl hZ) ?_ (nn_zsl hZ)
    dsimp only [tE, dE]; zsimp; ipra_simps; ring
  exact greedy_gain_199_200 v s a₀ b K l k_pick dZ dE tZ2 tDZ tE
    hb hv hs ha0_le hK hl hdZ hdE hZ2 hDZ hE_lower hE_upper
where
  divide_eq_multiply_reciprocal {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} (x y : PTm k₁) :
      Γ' ⊢[PRAAx] divide x y ≐ multiply x (reciprocal y) :=
    .eqRefl _
  divide_monotone_num {k₁ : ℕ} {Γ' : List (Fm PTm k₁)} (d a b : PTm k₁)
      (hd : Γ' ⊢[PRAAx] le one d) (hab : Γ' ⊢[PRAAx] le a b) :
      Γ' ⊢[PRAAx] rationalLE (divide (natCode a) (natCode d)) (divide (natCode b) (natCode d)) := by
    have hPos := le_of_lt (natCode_reciprocal_pos hd)
    have hMul := multiply_monotone (reciprocal (natCode d)) (natCode a) (natCode b) hPos
      (natCode_order a b hab)
    have eL : Γ' ⊢[PRAAx] rationalEq (multiply (reciprocal (natCode d)) (natCode a))
        (divide (natCode a) (natCode d)) :=
      rationalEq_of_eq ((multiply_commutative _ _).eqTrans (divide_eq_multiply_reciprocal _ _))
    have eR : Γ' ⊢[PRAAx] rationalEq (multiply (reciprocal (natCode d)) (natCode b))
        (divide (natCode b) (natCode d)) :=
      rationalEq_of_eq ((multiply_commutative _ _).eqTrans (divide_eq_multiply_reciprocal _ _))
    exact rationalLE_of_rationalEq eL eR hMul

private theorem inPamb_translateBlock (U : PTm 2) (G G0 Pamb P0 N m s y : PTm n)
    (hInPambU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0)
        (Syn.shift m) (Syn.shift m) (Syn.shift s)) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (Syn.shift m) (Syn.shift s))) :
    let param := greedy199Param G G0 P0 m s y
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (subMat (inst2 (translateBlockBody U) (var 0) (Syn.shift param))
        zero zero (Syn.shift m) (Syn.shift s)) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (subMat (inst2 (translateBlockBody U) (var 0) (Syn.shift param)) zero zero (Syn.shift m) (Syn.shift s))
        (Syn.shift m) (Syn.shift s)) := by
  intro param
  refine .allI (.impI ?_)
  let g : PTm (n + 1) := var 0
  let G₁ := Syn.shift G
  let G0₁ := Syn.shift G0
  let Pamb₁ := Syn.shift Pamb
  let P0₁ := Syn.shift P0
  let N₁ := Syn.shift N
  let m₁ := Syn.shift m
  let s₁ := Syn.shift s
  let y₁ := Syn.shift y
  let Δ := lt g N₁ :: Γ.map Fm.shift
  have hIn1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
      matEq (matMul (Syn.shift Pamb₁) (matMul (inst2 U (var 0) (Syn.shift y₁)) (Syn.shift P0₁)
        (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁)) (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁))
        (matMul (inst2 U (var 0) (Syn.shift y₁)) (Syn.shift P0₁) (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁))
        (Syn.shift m₁) (Syn.shift s₁)) := by
    simpa only [Pamb₁, N₁, y₁, P0₁, m₁, s₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
      subst_matEq, subst_matMul, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
      Syn.up_zero] using hInPambU.shift
  have hI := (hIn1.wk (ψ := lt g N₁)).allE g
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_inst2, Syn.subst_var,
    Syn.inst_zero, subst_inst_shift] at hI
  have hPambW := hI.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt g N₁)
  have hEv := inst2_translateBlockBody (Γ := Δ) U g G₁ G0₁ P0₁ m₁ s₁ y₁
  have hSub := subMat_full (Γ := Δ) (inst2 (translateBlockBody U) g (greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁)) m₁ s₁
  have hEq := matEq_trans hSub (matEq_of_eq hEv)
  have hL := matMul_congr_right Pamb₁ m₁ m₁ s₁ hEq
  have hRes := matEq_trans hL (matEq_trans hPambW (matEq_symm hEq))
  have hPShift : Syn.shift param = greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁ := by
    simp only [param, G₁, G0₁, P0₁, m₁, s₁, y₁, Syn.shift, subst_greedy199Param]
  rw [hPShift]
  exact hRes

/-- **Single-step `199/200` greedy gain for near-isometric translates (`fr:thm:greedy`)**:
combines `trace_Z_sq_bound`, `matrix_greedy_complement_lower`,
`source_kernel_complement_projector`, `translate_energy_le_source_projector`,
`matrix_greedy_energy_upper`, `greedyPick_maximal_gain`, and `greedy_gain_199_200`
to obtain `199 · (v ∸ r₀) · s ≤ 200 · v · gain` and `199 · (v ∸ r₀) · a₀ ≤ 200 · v · gain`. -/
theorem greedy_199_200_step_gain (U : PTm 2)
    (G G0 Pamb V0 P0 N m r0 s v a₀ b K y : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hG0sym : Γ ⊢[PRAAx] symmetric G0 s) (hG0pos : Γ ⊢[PRAAx] positivePivots G0 s)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V0 m r0) r0)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hPambV0 : Γ ⊢[PRAAx] matEq (matMul Pamb V0 m m r0) V0 m r0)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hIsoU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      isMetricIsometry (Syn.shift G) (inst2 U (var 0) (Syn.shift y)) (Syn.shift m)))
    (hInPambU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0)
        (Syn.shift m) (Syn.shift m) (Syn.shift s)) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (Syn.shift m) (Syn.shift s)))
    (hNearIso : let Asrc := matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s
      Γ ⊢[PRAAx] rationalLE
        (multiply (natCode (pw b (num 12)))
          (matTrace (matMul (matSub Asrc (identityMat s) s s)
                            (matSub Asrc (identityMat s) s s) s s s) s))
        (natCode s))
    (hb : Γ ⊢[PRAAx] le (num 1000) b)
    (hv : Γ ⊢[PRAAx] le one v)
    (hs : Γ ⊢[PRAAx] le one s)
    (ha0_le : Γ ⊢[PRAAx] le a₀ s)
    (h_a0 : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a₀))
    (hK : Γ ⊢[PRAAx] le K (pw b two))
    (hl : Γ ⊢[PRAAx] le v (K * monus v r0))
    (hE2 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (multiply (natCode (v * pw b (num 4))) (matTrace (matMul Eavg Eavg m m m) m))
        (natCode ((pw b (num 4) + num 9) * s * s)))
    (hE1 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (subtract (natCode (pw b (num 4) * a₀)) (natCode (num 5 * s)))
        (multiply (natCode (pw b (num 4))) (matTrace Eavg m))) :
    let param := greedy199Param G G0 P0 m s y
    let g_pick := greedyPick (translateBlockBody U) G V0 r0 N m s param
    let k_pick := absorbGain G V0 (inst2 (translateBlockBody U) g_pick param) m r0 s
    let l := monus v r0
    Γ ⊢[PRAAx] le (num 199 * l * s) (num 200 * v * k_pick) ⋏
      le (num 199 * l * a₀) (num 200 * v * k_pick) := by
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans (OrderTactics.one_le_num (by decide)) hb
  have sa := selfAdjoint_mul_adjoint_left G G0 P0 m s hGsym hG0sym
    (symmetric_positive_nonzero G0 s hG0sym hG0pos)
  have h := budget_of_near hG0sym hG0pos sa hb1 hNearIso
  exact greedy_199_200_step_gain_of_budget U G G0 Pamb V0 P0 N m r0 s v a₀ b K y
    hGsym hGpos hG0sym hG0pos hPos0 hPamb hPambV0 hTrPamb hN hIsoU hInPambU h
    hb hv hs ha0_le h_a0 hK hl hE2 hE1

/-- Iterate the one-sided estimate on source projectors. -/
theorem greedy_199_200_subspace_selection_of_budget (U : PTm 2)
    (G G0 Pamb P0 N m s v a₀ b K logB logDen y : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hG0sym : Γ ⊢[PRAAx] symmetric G0 s) (hG0pos : Γ ⊢[PRAAx] positivePivots G0 s)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hIsoU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      isMetricIsometry (Syn.shift G) (inst2 U (var 0) (Syn.shift y)) (Syn.shift m)))
    (hInPambU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0)
        (Syn.shift m) (Syn.shift m) (Syn.shift s)) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (Syn.shift m) (Syn.shift s)))
    (hBudget : Γ ⊢[PRAAx] energyBudget G0 (matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s) s b)
    (hb : Γ ⊢[PRAAx] le (num 1000) b)
    (hv : Γ ⊢[PRAAx] le one v)
    (hs : Γ ⊢[PRAAx] le one s)
    (ha₀ : Γ ⊢[PRAAx] le one a₀)
    (ha0_le : Γ ⊢[PRAAx] le a₀ s)
    (h_a0 : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a₀))
    (hK1 : Γ ⊢[PRAAx] le one K)
    (hK : Γ ⊢[PRAAx] le K (pw b two))
    (hD_log : Γ ⊢[PRAAx] le one logDen)
    (hRate : Γ ⊢[PRAAx] le (num 199 * a₀) (num 200 * v))
    (hLog : Γ ⊢[PRAAx] logEnough199 K logB logDen)
    (hE2 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (multiply (natCode (v * pw b (num 4))) (matTrace (matMul Eavg Eavg m m m) m))
        (natCode ((pw b (num 4) + num 9) * s * s)))
    (hE1 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (subtract (natCode (pw b (num 4) * a₀)) (natCode (num 5 * s)))
        (multiply (natCode (pw b (num 4))) (matTrace Eavg m))) :
    let param := greedy199Param G G0 P0 m s y
    let j := greedyStepCount199 v a₀ logB logDen
    Γ ⊢[PRAAx] le (monus K one * v) (K * greedyRank (translateBlockBody U) G N m s param j) ⋏
      le (num 199 * j * a₀ * logDen) (num 240 * v * logB) := by
  intro param j
  let W := translateBlockBody U
  let x := greedyParam G N m s param
  have hInPamb := inPamb_translateBlock U G G0 Pamb P0 N m s y hInPambU
  have hSeq := greedyBlocks_rankSequence W G Pamb N m s param v j
    hGsym hGpos hPamb hTrPamb hN hInPamb
  have hSpread : Γ ⊢[PRAAx] spreadGain (greedyRankBody W) (num 200 * v) (num 199 * a₀)
      (monus K one) K v j x := by
    unfold spreadGain
    refine .allI (.impI (.impI ?_))
    let t : PTm (n + 1) := var 0
    let G₁ := Syn.shift G
    let G0₁ := Syn.shift G0
    let Pamb₁ := Syn.shift Pamb
    let P0₁ := Syn.shift P0
    let N₁ := Syn.shift N
    let m₁ := Syn.shift m
    let s₁ := Syn.shift s
    let y₁ := Syn.shift y
    let v₁ := Syn.shift v
    let a₀₁ := Syn.shift a₀
    let b₁ := Syn.shift b
    let K₁ := Syn.shift K
    let j₁ := Syn.shift j
    let param₁ := greedy199Param G₁ G0₁ P0₁ m₁ s₁ y₁
    let Δ₁ := lt t j₁ :: Γ.map Fm.shift
    let Δ := lt (K₁ * inst2 (greedyRankBody W) t (Syn.shift x))
      (Syn.shift (monus K one) * Syn.shift v) :: Δ₁
    let liftΔ {φ : Fm PTm (n + 1)} (h : (Γ.map Fm.shift) ⊢[PRAAx] φ) : Δ ⊢[PRAAx] φ := h.wk.wk
    have hPShift : Syn.shift param = param₁ := by
      simp only [param, param₁, G₁, G0₁, P0₁, m₁, s₁, y₁, Syn.shift, subst_greedy199Param]
    have hXShift : Syn.shift x = greedyParam G₁ N₁ m₁ s₁ param₁ := by
      change Syn.shift (greedyParam G N m s param) = _
      simp only [G₁, N₁, m₁, s₁, Syn.shift, subst_greedyParam]
      exact congrArg (greedyParam _ _ _ _) hPShift
    have hMonusK : Syn.shift (monus K one) = monus K₁ one := by
      simp only [K₁, Syn.shift, PTm.subst_monus, one, PTm.subst_succ, PTm.subst_zero]
    let Vt := greedyBasis W G₁ N₁ m₁ s₁ param₁ t
    let rt := greedyRank W G₁ N₁ m₁ s₁ param₁ t
    let rt1 := greedyRank W G₁ N₁ m₁ s₁ param₁ (succ t)
    have hB0 : Δ ⊢[PRAAx] inst2 (greedyRankBody W) t (greedyParam G₁ N₁ m₁ s₁ param₁) ≐ rt :=
      inst2_greedyRankBody W G₁ N₁ m₁ s₁ param₁ t
    have hB1 : Δ ⊢[PRAAx] inst2 (greedyRankBody W) (succ t) (greedyParam G₁ N₁ m₁ s₁ param₁) ≐ rt1 :=
      inst2_greedyRankBody W G₁ N₁ m₁ s₁ param₁ (succ t)
    have hRankGap : Δ ⊢[PRAAx] lt (K₁ * rt) (monus K₁ one * v₁) := by
      have h0 : Δ ⊢[PRAAx] lt (K₁ * inst2 (greedyRankBody W) t (Syn.shift x))
          (Syn.shift (monus K one) * Syn.shift v) := Prf.hyp0
      rw [hXShift, hMonusK] at h0
      exact le_congr (congrSucc (congrMul (.eqRefl K₁) hB0)) (.eqRefl (monus K₁ one * v₁)) h0
    have hGsymΔ : Δ ⊢[PRAAx] symmetric G₁ m₁ := liftΔ (shift_symmetric hGsym)
    have hGposΔ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := liftΔ (shift_positivePivots hGpos)
    have hG0symΔ : Δ ⊢[PRAAx] symmetric G0₁ s₁ := liftΔ (shift_symmetric hG0sym)
    have hG0posΔ : Δ ⊢[PRAAx] positivePivots G0₁ s₁ := liftΔ (shift_positivePivots hG0pos)
    have hPambΔ : Δ ⊢[PRAAx] orthProjector G₁ Pamb₁ m₁ := liftΔ (shift_orthProjector hPamb)
    have hNΔ : Δ ⊢[PRAAx] le one N₁ := liftΔ (shift_le_one hN)
    have hInPambΔ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        matEq (matMul (Syn.shift Pamb₁) (subMat (inst2 W (var 0) (Syn.shift param₁)) zero zero
          (Syn.shift m₁) (Syn.shift s₁)) (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁))
          (subMat (inst2 W (var 0) (Syn.shift param₁)) zero zero (Syn.shift m₁) (Syn.shift s₁))
          (Syn.shift m₁) (Syn.shift s₁)) := by
      have h := liftΔ (shift_hInPamb W hInPamb)
      rw [hPShift] at h
      exact h
    have hTrPambΔ : Δ ⊢[PRAAx] rationalEq (matTrace Pamb₁ m₁) (natCode v₁) := liftΔ (by
      simpa only [Pamb₁, m₁, v₁, Fm.shift, subst_rationalEq, subst_matTrace, subst_natCode,
        subst_shift_fn] using hTrPamb.shift)
    have hInv := greedyBlocks_invariant W G₁ Pamb₁ N₁ m₁ s₁ param₁ t
      hGsymΔ hGposΔ hPambΔ hNΔ hInPambΔ
    have hPosT : Δ ⊢[PRAAx] positivePivots (metricGram G₁ Vt m₁ rt) rt := hInv.andE₁
    have hPambVt : Δ ⊢[PRAAx] matEq (matMul Pamb₁ Vt m₁ m₁ rt) Vt m₁ rt := hInv.andE₂.andE₁
    have hPVt_orth : Δ ⊢[PRAAx] orthProjector G₁ (metricProjector G₁ Vt m₁ rt) m₁ := hInv.andE₂.andE₂.andE₁
    have hPambPVt : Δ ⊢[PRAAx] matEq (matMul Pamb₁ (metricProjector G₁ Vt m₁ rt) m₁ m₁ m₁)
        (metricProjector G₁ Vt m₁ rt) m₁ m₁ := hInv.andE₂.andE₂.andE₂.andE₁
    have hTrPVt : Δ ⊢[PRAAx] rationalEq (matTrace (metricProjector G₁ Vt m₁ rt) m₁) (natCode rt) :=
      rationalEq_of_eq hInv.andE₂.andE₂.andE₂.andE₂.andE₂
    have hComp := projector_complement_rank G₁ Pamb₁ (metricProjector G₁ Vt m₁ rt) v₁ rt m₁
      hGsymΔ hGposΔ hPambΔ hPVt_orth hPambPVt hTrPambΔ hTrPVt
    have hrt_le_v : Δ ⊢[PRAAx] le rt v₁ := hComp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    let l := monus v₁ rt
    have hl_eq : Δ ⊢[PRAAx] rt + l ≐ v₁ := (eq_add_of_le hrt_le_v).eqSymm
    have hK1Δ : Δ ⊢[PRAAx] le one K₁ := liftΔ (shift_le_one hK1)
    have hl_bound : Δ ⊢[PRAAx] le v₁ (K₁ * l) := by
      have h1 := le_of_lt hRankGap
      have h2 : Δ ⊢[PRAAx] le (K₁ * rt + v₁) (monus K₁ one * v₁ + v₁) := add_le_add_right v₁ h1
      have hK_eq : Δ ⊢[PRAAx] monus K₁ one + one ≐ K₁ :=
        (add_comm (monus K₁ one) one).eqTrans (eq_add_of_le hK1Δ).eqSymm
      have eA : Δ ⊢[PRAAx] monus K₁ one * v₁ + v₁ ≐ (monus K₁ one + one) * v₁ := by ipra_ring
      have eB : Δ ⊢[PRAAx] (monus K₁ one + one) * v₁ ≐ K₁ * v₁ := congrMul hK_eq (.eqRefl v₁)
      have eC : Δ ⊢[PRAAx] K₁ * v₁ ≐ K₁ * (rt + l) := congrMul (.eqRefl K₁) hl_eq.eqSymm
      have eD : Δ ⊢[PRAAx] K₁ * (rt + l) ≐ K₁ * rt + K₁ * l := by ipra_ring
      exact ipra_le_of_add_le_add_left
        (le_congr (.eqRefl _) (((eA.eqTrans eB).eqTrans eC).eqTrans eD) h2)
    have hIsoΔ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        isMetricIsometry (Syn.shift G₁) (inst2 U (var 0) (Syn.shift y₁)) (Syn.shift m₁)) := liftΔ (by
      simpa only [G₁, N₁, y₁, m₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_isMetricIsometry, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
        Syn.up_zero] using hIsoU.shift)
    have hInPambUΔ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
        matEq (matMul (Syn.shift Pamb₁) (matMul (inst2 U (var 0) (Syn.shift y₁)) (Syn.shift P0₁)
          (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁)) (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁))
          (matMul (inst2 U (var 0) (Syn.shift y₁)) (Syn.shift P0₁) (Syn.shift m₁) (Syn.shift m₁) (Syn.shift s₁))
          (Syn.shift m₁) (Syn.shift s₁)) := liftΔ (by
      simpa only [Pamb₁, N₁, y₁, P0₁, m₁, s₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_matEq, subst_matMul, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
        Syn.up_zero] using hInPambU.shift)
    have hBound : Δ ⊢[PRAAx] energyBudget G0₁
        (matMul (rectMetricAdjoint G₁ G0₁ P0₁ m₁ s₁) P0₁ s₁ m₁ s₁) s₁ b₁ := liftΔ (by
      simpa only [G₁, G0₁, P0₁, m₁, s₁, b₁, Fm.shift, subst_energyBudget,
        subst_matMul, subst_rectMetricAdjoint, subst_shift_fn] using hBudget.shift)
    have hbΔ : Δ ⊢[PRAAx] le (num 1000) b₁ := liftΔ (by
      simpa only [b₁, Fm.shift, subst_le, PTm.subst_num, subst_shift_fn] using hb.shift)
    have hvΔ : Δ ⊢[PRAAx] le one v₁ := liftΔ (shift_le_one hv)
    have hsΔ : Δ ⊢[PRAAx] le one s₁ := liftΔ (shift_le_one hs)
    have ha0_leΔ : Δ ⊢[PRAAx] le a₀₁ s₁ := liftΔ (shift_le ha0_le)
    have h_a0Δ : Δ ⊢[PRAAx] le (monus (pw b₁ (num 8)) one * s₁) (pw b₁ (num 8) * a₀₁) := liftΔ (by
      simpa only [b₁, s₁, a₀₁, Fm.shift, subst_le, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        one, PTm.subst_succ, PTm.subst_zero, PTm.subst_num, subst_shift_fn] using h_a0.shift)
    have hKΔ : Δ ⊢[PRAAx] le K₁ (pw b₁ two) := liftΔ (by
      simpa only [K₁, b₁, Fm.shift, subst_le, subst_ap2, two, one, PTm.subst_succ, PTm.subst_zero,
        subst_shift_fn] using hK.shift)
    have hE2Δ : Δ ⊢[PRAAx] rationalLE
        (multiply (natCode (v₁ * pw b₁ (num 4)))
          (matTrace (matMul (matAvg (translateEnergyBody U) N₁ param₁ m₁)
            (matAvg (translateEnergyBody U) N₁ param₁ m₁) m₁ m₁ m₁) m₁))
        (natCode ((pw b₁ (num 4) + num 9) * s₁ * s₁)) := liftΔ (by
      simpa only [param₁, G₁, G0₁, P0₁, N₁, m₁, s₁, y₁, v₁, b₁, Fm.shift, subst_rationalLE,
        subst_multiply, subst_natCode, PTm.subst_mul, PTm.subst_add, subst_ap2, subst_matTrace,
        subst_matMul, subst_matAvg, subst_greedy199Param, PTm.subst_num, subst_shift_fn] using
        hE2.shift)
    have hE1Δ : Δ ⊢[PRAAx] rationalLE
        (subtract (natCode (pw b₁ (num 4) * a₀₁)) (natCode (num 5 * s₁)))
        (multiply (natCode (pw b₁ (num 4))) (matTrace (matAvg (translateEnergyBody U) N₁ param₁ m₁) m₁)) := liftΔ (by
      simpa only [param₁, G₁, G0₁, P0₁, N₁, m₁, s₁, y₁, a₀₁, b₁, Fm.shift, subst_rationalLE,
        subst_subtract, subst_natCode, PTm.subst_mul, subst_ap2, subst_multiply, subst_matTrace,
        subst_matAvg, subst_greedy199Param, PTm.subst_num, subst_shift_fn] using hE1.shift)
    have hStepGain := greedy_199_200_step_gain_of_budget U G₁ G0₁ Pamb₁ Vt P0₁ N₁ m₁ rt s₁ v₁ a₀₁ b₁ K₁ y₁
      hGsymΔ hGposΔ hG0symΔ hG0posΔ hPosT hPambΔ hPambVt hTrPambΔ hNΔ hIsoΔ hInPambUΔ hBound
      hbΔ hvΔ hsΔ ha0_leΔ h_a0Δ hKΔ hl_bound hE2Δ hE1Δ
    have hAbsPick := absorbCols_kernel_complement G₁ Vt
      (inst2 W (greedyPick W G₁ Vt rt N₁ m₁ s₁ param₁) param₁) m₁ rt s₁
      hGsymΔ hGposΔ hPosT
    have hr1_eq : Δ ⊢[PRAAx] rt1 ≐ rt + absorbGain G₁ Vt
        (inst2 W (greedyPick W G₁ Vt rt N₁ m₁ s₁ param₁) param₁) m₁ rt s₁ :=
      (greedyRank_succ (Γ := Δ) W G₁ N₁ m₁ s₁ param₁ t).eqTrans hAbsPick.andE₂.andE₂.andE₁
    let k_step := absorbGain G₁ Vt (inst2 W (greedyPick W G₁ Vt rt N₁ m₁ s₁ param₁) param₁) m₁ rt s₁
    let c200 := num 200 * v₁
    let c199 := num 199 * a₀₁
    have hGain : Δ ⊢[PRAAx] le (num 199 * l * a₀₁) (c200 * k_step) := hStepGain.andE₂
    have hAdd : Δ ⊢[PRAAx] le (c200 * rt + c199 * rt + num 199 * l * a₀₁)
        (c200 * rt + c199 * rt + c200 * k_step) :=
      add_le_add_left (c200 * rt + c199 * rt) hGain
    have eL1 : Δ ⊢[PRAAx] num 199 * l * a₀₁ ≐ c199 * l :=
      (mul_assoc (num 199) l a₀₁).eqTrans
        ((congrMul (.eqRefl (num 199)) (mul_comm l a₀₁)).eqTrans (mul_assoc (num 199) a₀₁ l).eqSymm)
    have eL2 : Δ ⊢[PRAAx] c199 * rt + c199 * l ≐ c199 * v₁ :=
      (mul_add c199 rt l).eqSymm.eqTrans (congrMul (.eqRefl c199) hl_eq)
    have eL : Δ ⊢[PRAAx] c200 * rt + c199 * rt + num 199 * l * a₀₁ ≐ c200 * rt + c199 * v₁ :=
      (add_assoc (c200 * rt) (c199 * rt) (num 199 * l * a₀₁)).eqTrans
        (congrAdd (.eqRefl (c200 * rt)) ((congrAdd (.eqRefl (c199 * rt)) eL1).eqTrans eL2))
    have eR1 : Δ ⊢[PRAAx] c200 * rt + c200 * k_step ≐ c200 * rt1 :=
      (mul_add c200 rt k_step).eqSymm.eqTrans (congrMul (.eqRefl c200) hr1_eq.eqSymm)
    have eR : Δ ⊢[PRAAx] c200 * rt + c199 * rt + c200 * k_step ≐ c200 * rt1 + c199 * rt :=
      ((add_assoc (c200 * rt) (c199 * rt) (c200 * k_step)).eqTrans
        ((congrAdd (.eqRefl (c200 * rt)) (add_comm (c199 * rt) (c200 * k_step))).eqTrans
          (add_assoc (c200 * rt) (c200 * k_step) (c199 * rt)).eqSymm)).eqTrans
        (congrAdd eR1 (.eqRefl (c199 * rt)))
    have hFinal : Δ ⊢[PRAAx] le (c200 * rt + c199 * v₁) (c200 * rt1 + c199 * rt) :=
      le_congr eL eR hAdd
    have hC1 : Syn.shift (num 200 * v) = num 200 * v₁ := by
      simp only [v₁, Syn.shift, PTm.subst_mul, PTm.subst_num]
    have hC2 : Syn.shift (num 199 * a₀) = num 199 * a₀₁ := by
      simp only [a₀₁, Syn.shift, PTm.subst_mul, PTm.subst_num]
    have hOut : Δ ⊢[PRAAx] le (Syn.shift (num 200 * v) * inst2 (greedyRankBody W) t (Syn.shift x) +
        Syn.shift (num 199 * a₀) * Syn.shift v)
        (Syn.shift (num 200 * v) * inst2 (greedyRankBody W) (succ t) (Syn.shift x) +
          Syn.shift (num 199 * a₀) * inst2 (greedyRankBody W) t (Syn.shift x)) := by
      rw [hC1, hC2, hXShift]
      exact le_congr
        (congrAdd (congrMul (.eqRefl _) hB0.eqSymm) (.eqRefl _))
        (congrAdd (congrMul (.eqRefl _) hB1.eqSymm) (congrMul (.eqRefl _) hB0.eqSymm))
        hFinal
    exact hOut
  have hFrac := greedy_rank_fraction_199 (greedyRankBody W) K v a₀ logB logDen x
    hK1 hv ha₀ hD_log hRate hSeq hSpread hLog
  exact .andI
    (le_congr (.eqRefl _) (congrMul (.eqRefl K) (inst2_greedyRankBody W G N m s param j)) hFrac.andE₁)
    hFrac.andE₂

/-- **Full iterated `199/200` greedy selection (`fr:thm:greedy`)**:
at `j = greedyStepCount199 v a₀ logB logDen`, achieves both the rank fraction
`(K ∸ 1) · v ≤ K · greedyRank (translateBlockBody U) G N m s param j` and the explicit step
budget `199 · j · a₀ · logDen ≤ 240 · v · logB`. -/
theorem greedy_199_200_subspace_selection (U : PTm 2)
    (G G0 Pamb P0 N m s v a₀ b K logB logDen y : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hG0sym : Γ ⊢[PRAAx] symmetric G0 s) (hG0pos : Γ ⊢[PRAAx] positivePivots G0 s)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hIsoU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      isMetricIsometry (Syn.shift G) (inst2 U (var 0) (Syn.shift y)) (Syn.shift m)))
    (hInPambU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0)
        (Syn.shift m) (Syn.shift m) (Syn.shift s)) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (Syn.shift m) (Syn.shift s)))
    (hNearIso : let Asrc := matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s
      Γ ⊢[PRAAx] rationalLE
        (multiply (natCode (pw b (num 12)))
          (matTrace (matMul (matSub Asrc (identityMat s) s s)
                            (matSub Asrc (identityMat s) s s) s s s) s))
        (natCode s))
    (hb : Γ ⊢[PRAAx] le (num 1000) b)
    (hv : Γ ⊢[PRAAx] le one v)
    (hs : Γ ⊢[PRAAx] le one s)
    (ha₀ : Γ ⊢[PRAAx] le one a₀)
    (ha0_le : Γ ⊢[PRAAx] le a₀ s)
    (h_a0 : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a₀))
    (hK1 : Γ ⊢[PRAAx] le one K)
    (hK : Γ ⊢[PRAAx] le K (pw b two))
    (hD_log : Γ ⊢[PRAAx] le one logDen)
    (hRate : Γ ⊢[PRAAx] le (num 199 * a₀) (num 200 * v))
    (hLog : Γ ⊢[PRAAx] logEnough199 K logB logDen)
    (hE2 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (multiply (natCode (v * pw b (num 4))) (matTrace (matMul Eavg Eavg m m m) m))
        (natCode ((pw b (num 4) + num 9) * s * s)))
    (hE1 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (subtract (natCode (pw b (num 4) * a₀)) (natCode (num 5 * s)))
        (multiply (natCode (pw b (num 4))) (matTrace Eavg m))) :
    let param := greedy199Param G G0 P0 m s y
    let j := greedyStepCount199 v a₀ logB logDen
    Γ ⊢[PRAAx] le (monus K one * v) (K * greedyRank (translateBlockBody U) G N m s param j) ⋏
      le (num 199 * j * a₀ * logDen) (num 240 * v * logB) := by
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans (OrderTactics.one_le_num (by decide)) hb
  have sa := selfAdjoint_mul_adjoint_left G G0 P0 m s hGsym hG0sym
    (symmetric_positive_nonzero G0 s hG0sym hG0pos)
  have h := budget_of_near hG0sym hG0pos sa hb1 hNearIso
  exact greedy_199_200_subspace_selection_of_budget U G G0 Pamb P0 N m s v a₀ b K logB logDen y
    hGsym hGpos hG0sym hG0pos hPamb hTrPamb hN hIsoU hInPambU h
    hb hv hs ha₀ ha0_le h_a0 hK1 hK hD_log hRate hLog hE2 hE1

/-- **`199/200` greedy selection + two-cohort Gram log-determinant bound (`fr:thm:greedy`)**:
selects `V_j = greedyBasis (translateBlockBody U) G N m s param j` at
`j = greedyStepCount199 v a₀ logB logDen`, completes `B = completeBasis G V_j m r_j`,
and certifies `det B ≠ 0`, `Q ≠ 0`, and `D · log|Q| ≤ γ` along with the `240/199` step bound. -/
theorem greedy_199_200_completeBasis_gram_log_under (U : PTm 2)
    (G G0 Pamb P0 N m s v a₀ b K logB logDen y a_blk d_blk a_amb d_amb D : PTm n)
    (α₁ α₂ γ : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hG0sym : Γ ⊢[PRAAx] symmetric G0 s) (hG0pos : Γ ⊢[PRAAx] positivePivots G0 s)
    (hPamb : Γ ⊢[PRAAx] orthProjector G Pamb m)
    (hTrPamb : Γ ⊢[PRAAx] rationalEq (matTrace Pamb m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N)
    (hIsoU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      isMetricIsometry (Syn.shift G) (inst2 U (var 0) (Syn.shift y)) (Syn.shift m)))
    (hInPambU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (Syn.shift Pamb) (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0)
        (Syn.shift m) (Syn.shift m) (Syn.shift s)) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P0) (Syn.shift m) (Syn.shift m) (Syn.shift s))
        (Syn.shift m) (Syn.shift s)))
    (hP0Cap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift s) ⟶
      rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift P0) (Syn.shift m) (var 0)) (Syn.shift m))
        (Syn.shift (ratio a_blk d_blk))))
    (hGCap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (cell (Syn.shift G) (var 0) (var 0)) (Syn.shift (ratio a_amb d_amb))))
    (hNearIso : let Asrc := matMul (rectMetricAdjoint G G0 P0 m s) P0 s m s
      Γ ⊢[PRAAx] rationalLE
        (multiply (natCode (pw b (num 12)))
          (matTrace (matMul (matSub Asrc (identityMat s) s s)
                            (matSub Asrc (identityMat s) s s) s s s) s))
        (natCode s))
    (hb : Γ ⊢[PRAAx] le (num 1000) b)
    (hv : Γ ⊢[PRAAx] le one v)
    (hs : Γ ⊢[PRAAx] le one s)
    (ha₀ : Γ ⊢[PRAAx] le one a₀)
    (ha0_le : Γ ⊢[PRAAx] le a₀ s)
    (h_a0 : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a₀))
    (hK1 : Γ ⊢[PRAAx] le one K)
    (hK : Γ ⊢[PRAAx] le K (pw b two))
    (hD_log : Γ ⊢[PRAAx] le one logDen)
    (hRate : Γ ⊢[PRAAx] le (num 199 * a₀) (num 200 * v))
    (hLog : Γ ⊢[PRAAx] logEnough199 K logB logDen)
    (hE2 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (multiply (natCode (v * pw b (num 4))) (matTrace (matMul Eavg Eavg m m m) m))
        (natCode ((pw b (num 4) + num 9) * s * s)))
    (hE1 : let Eavg := matAvg (translateEnergyBody U) N (greedy199Param G G0 P0 m s y) m
      Γ ⊢[PRAAx] rationalLE
        (subtract (natCode (pw b (num 4) * a₀)) (natCode (num 5 * s)))
        (multiply (natCode (pw b (num 4))) (matTrace Eavg m)))
    (hRate1 : Γ ⊢[PRAAx] under a_blk d_blk D α₁)
    (hRate2 : Γ ⊢[PRAAx] under a_amb d_amb D α₂)
    (hMono : Γ ⊢[PRAAx] zle α₁ α₂)
    (hγ : Γ ⊢[PRAAx] zle
      (ZT.ofNat (monus K one * v) * α₁ + ZT.ofNat (monus (K * m) (monus K one * v)) * α₂)
      (ZT.ofNat K * γ)) :
    let param := greedy199Param G G0 P0 m s y
    let j := greedyStepCount199 v a₀ logB logDen
    let Vj := greedyBasis (translateBlockBody U) G N m s param j
    let rj := greedyRank (translateBlockBody U) G N m s param j
    let B := completeBasis G Vj m rj
    let Q := determinant (gramMatrix G B m) m
    Γ ⊢[PRAAx] nonzero (determinant B m) ⋏ nonzero Q ⋏
      under (zabs (numeratorOf Q)) (denominatorOf Q) D γ ⋏
      le (num 199 * j * a₀ * logDen) (num 240 * v * logB) := by
  intro param j Vj rj B Q
  let W := translateBlockBody U
  have hSel := greedy_199_200_subspace_selection U G G0 Pamb P0 N m s v a₀ b K logB logDen y
    hGsym hGpos hG0sym hG0pos hPamb hTrPamb hN hIsoU hInPambU hNearIso hb hv hs ha₀ ha0_le
    h_a0 hK1 hK hD_log hRate hLog hE2 hE1
  have hInPamb := inPamb_translateBlock U G G0 Pamb P0 N m s y hInPambU
  have hInv := greedyBlocks_invariant W G Pamb N m s param j hGsym hGpos hPamb hN hInPamb
  have hPosJ := hInv.andE₁
  have hPJ_orth := hInv.andE₂.andE₂.andE₁
  have hTrPJ := hInv.andE₂.andE₂.andE₂.andE₂.andE₂
  have hComp := projector_complement_rank G (identityMat m) (metricProjector G Vj m rj) m rj m
    hGsym hGpos (orthProjector_id G m) hPJ_orth (matMul_id_left _ m m)
    (rationalEq_of_eq (matTrace_id m)) (rationalEq_of_eq hTrPJ)
  have hrj_le_m := hComp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hShortW : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift s)) ⟶
        rationalLE (quadForm (Syn.shift (Syn.shift G))
          (colVec (inst2 W (var 1) (Syn.shift (Syn.shift param))) (Syn.shift (Syn.shift m)) (var 0))
          (Syn.shift (Syn.shift m)))
          (Syn.shift (Syn.shift (ratio a_blk d_blk))))) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let g : PTm (n + 2) := var 1
    let c : PTm (n + 2) := var 0
    let G₂ := Syn.shift (Syn.shift G)
    let G0₂ := Syn.shift (Syn.shift G0)
    let P0₂ := Syn.shift (Syn.shift P0)
    let N₂ := Syn.shift (Syn.shift N)
    let m₂ := Syn.shift (Syn.shift m)
    let s₂ := Syn.shift (Syn.shift s)
    let y₂ := Syn.shift (Syn.shift y)
    let Δ₁ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let Δ₂ := lt c s₂ :: Δ₁.map Fm.shift
    have hIso1 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        isMetricIsometry (Syn.shift (Syn.shift G)) (inst2 U (var 0) (Syn.shift (Syn.shift y)))
          (Syn.shift (Syn.shift m))) := by
      simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_isMetricIsometry,
        subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero] using hIsoU.shift
    have hIso2 : (Δ₁.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₂) ⟶
        isMetricIsometry (Syn.shift G₂) (inst2 U (var 0) (Syn.shift y₂)) (Syn.shift m₂)) := by
      simpa only [G₂, N₂, y₂, m₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_isMetricIsometry, subst_inst2, subst_up_shift, subst_shift_fn, Syn.subst_var,
        Syn.up_zero] using (hIso1.wk (ψ := lt (var 0) (Syn.shift N))).shift
    have hgLt : Δ₂ ⊢[PRAAx] lt g N₂ := by
      have h0 : Δ₂ ⊢[PRAAx] lt (var (Fin.succ (0 : Fin (n + 1)))) N₂ := by
        simpa only [N₂, Fm.shift, subst_lt, subst_shift_fn, Syn.subst_var] using
          (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt (var 0) (Syn.shift N)).shift.wk
      exact h0
    have hcLt : Δ₂ ⊢[PRAAx] lt c s₂ := Prf.hyp0
    have hIsoI := (hIso2.wk (ψ := lt c s₂)).allE g
    simp only [Fm.subst_imp, subst_lt, subst_isMetricIsometry, subst_inst2, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] at hIsoI
    have hUgIso := hIsoI.impE hgLt
    have hP01 : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift s)) ⟶
        rationalLE (quadForm (Syn.shift (Syn.shift G)) (colVec (Syn.shift (Syn.shift P0))
          (Syn.shift (Syn.shift m)) (var 0)) (Syn.shift (Syn.shift m)))
          (Syn.shift (Syn.shift (ratio a_blk d_blk)))) := by
      simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_rationalLE, subst_quadForm,
        subst_colVec, subst_up_shift, subst_shift_fn, Syn.subst_var, Syn.up_zero] using hP0Cap.shift
    have hP02 : (Δ₁.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift s₂) ⟶
        rationalLE (quadForm (Syn.shift G₂) (colVec (Syn.shift P0₂) (Syn.shift m₂) (var 0))
          (Syn.shift m₂)) (Syn.shift (Syn.shift (Syn.shift (ratio a_blk d_blk))))) := by
      simpa only [G₂, P0₂, m₂, s₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_rationalLE, subst_quadForm, subst_colVec, subst_up_shift, subst_shift_fn,
        Syn.subst_var, Syn.up_zero] using (hP01.wk (ψ := lt (var 0) (Syn.shift N))).shift
    have hP0I := (hP02.wk (ψ := lt c s₂)).allE c
    simp only [Fm.subst_imp, subst_lt, subst_rationalLE, subst_quadForm, subst_colVec,
      Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hP0I
    have hCapP0 := hP0I.impE hcLt
    have hPShift : Syn.shift (Syn.shift param) = greedy199Param G₂ G0₂ P0₂ m₂ s₂ y₂ := by
      simp only [param, G₂, G0₂, P0₂, m₂, s₂, y₂, Syn.shift, subst_greedy199Param]
    have hEv := inst2_translateBlockBody (Γ := Δ₂) U g G₂ G0₂ P0₂ m₂ s₂ y₂
    have hCol1 := colVec_congr_matEq (matEq_of_eq (M := m₂) hEv) hcLt
    have hCol2 := matMul_colVec (Γ := Δ₂) (inst2 U g y₂) P0₂ m₂ m₂ s₂ hcLt
    have hIsoEq := quadForm_isometry (v := colVec P0₂ m₂ c) hUgIso
    have hQF := rationalEq_trans (quadForm_congr_vec (matEq_trans hCol1 hCol2)) hIsoEq
    rw [hPShift]
    exact rationalLE_of_rationalEq_left (rationalEq_symm hQF) hCapP0
  have hCols := greedyBlocks_short_cols W G N m s param a_blk d_blk j hGsym hGpos hN hShortW
  have hγ_eff := cohort_gamma_of_rank_fraction (monus K one) K v rj m α₁ α₂ γ
    hK1 hSel.andE₁ hrj_le_m hMono hγ
  have hGram := completeBasis_gram_log_under G Vj m rj a_blk d_blk a_amb d_amb D α₁ α₂ γ
    hD hGsym hGpos hPosJ hCols hGCap hRate1 hRate2 hγ_eff
  exact .andI hGram.andE₁ (.andI hGram.andE₂.andE₁ (.andI hGram.andE₂.andE₂ hSel.andE₂))

end LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
