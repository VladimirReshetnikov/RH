import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RootFreeGreedyRank

/-!
# Rectangular Metric Adjoints, Hilbert–Schmidt Contraction, Trace Cauchy–Schwarz, and Matrix Greedy Rank Steps

General rational linear algebra module (outside `GRH/`) bridging
`RationalMatrixTraceAndProjectors` and `RootFreeGreedyRank`:

1. **Rectangular metric adjoint & Hilbert–Schmidt norm**:
   defines `rectMetricAdjoint G₁ G₂ A M N := G₂⁻¹ Aᵀ G₁`, inner product
   `hsInner G₁ G₂ A B M N := tr(A* B)`, and squared norm `hsNormSq G₁ G₂ A M N`, proving
   linearity, involution `(A*)* = A`, anti-multiplicativity `(A B)* = B* A*`, symmetry,
   root-free nonnegativity `0 ≤ hsNormSq G₁ G₂ A M N` (`hsNormSq_nonneg`), isometry invariance
   (`hsNormSq_unitary_left`), and left/right projector Pythagoras & energy contraction
   (`hsNormSq_left_projector_le`, `hsNormSq_right_projector_le`).
2. **Self-adjoint algebra, trace Cauchy–Schwarz, compression & polynomial majorants**:
   proves `selfAdjoint` closure, `matTrace_selfAdjoint_sq_eq_hsNormSq`, bilinear trace
   expansion `matTrace_linear_comb_sq`, root-free self-adjoint trace Cauchy–Schwarz
   `trace_self_adjoint_cauchy_schwarz`, compression monotonicity `trace_sq_compression_le`,
   and quadratic projector majorant `trace_quad_le_projector` (`tr(Q₀ (2 D - D²)) ≤ tr(Q₀ Π)`).
3. **Matrix-level two-scalar orbit step (`lm:th:rank`)**:
   proves `trace_centered_sq_eq`, `matrix_orbit_cauchy_schwarz`, and `matrix_orbit_step_gain`.
4. **Matrix-level root-free `199/200` greedy rank step (`fr:thm:greedy`)**:
   proves `matrix_greedy_complement_lower`, `matrix_greedy_energy_contraction`,
   `matrix_greedy_energy_upper`, and `matrix_greedy_step_199_200`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_nonnegative
  add_monotone)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative add_associative
  multiply_commutative multiply_associative multiply_add multiply_negative negative_involution
  positive_product)
open RationalArgmin (rationalLE rationalEq subst_rationalLE subst_rationalEq
  denominator_positive reflexive antisymm transitive eq_le to_zle of_zle
  rationalLE_congr rationalEq_congr)
open RationalArithmetic (add multiply negative recode represents add_value multiply_value
  negative_value order_of_representations multiply_monotone add_guard multiply_guard
  negative_guard recode_guard recode_value product_denominator_positive subst_add subst_multiply
  subst_negative)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalBlockTriangular (zeroMat subst_zeroMat matNeg subst_matNeg matNeg_congr_matEq
  matAdd subst_matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
  matAdd_neg_cancel matAdd_comm matAdd_assoc matMul_zero_left matMul_zero_right
  transpose_zeroMat transpose_identityMat)
open RationalDivision (divide subtract reciprocal positive
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  recode_eq_of_rationalEq rationalEq_add_congr rationalEq_multiply_congr
  rationalEq_negative_congr subtract_congr
  add_zero_left add_zero_right add_subtract_cancel add_subtract_cancel_left
  subtract_self subtract_zero_right multiply_zero_left multiply_zero_right
  multiply_one_left multiply_one_right multiply_reciprocal_right multiply_reciprocal_left
  divide_self divide_zero_left multiply_divide_cancel divide_multiply_right
  reciprocal_represents reciprocal_nonzero positive_nonzero positive_represents
  subst_divide subst_subtract subst_reciprocal subst_positive)
open RationalFiniteSum (sum subst_sum term canonical_equal)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalGramDiagonal (metric weightList weight_read subst_metric subst_weightList)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalLocalExceptional (matMul_add_right matMul_add_left matNeg_eq_scaleMat
  matMul_neg_left matMul_neg_right scaleMat_add scaleMat_neg)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one
  diagInvVec diagInvVec_at diagInvMat subst_diagInvMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalMatrixAlgebra (identityMat subst_identityMat matMul_diag_left
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
  matMul subst_matMul matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right)
open RationalNonnegativeFiniteSums (sum_nonnegative product_nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right ratInv_mul_left
  ratInv_nonzero_det ratInv_congr_matEq ratInv_transpose ratInv_symmetric ratInv_matMul
  pd_inv_factor_matEq metric_eq_diagMat symmetric_to_matEq_transpose
  sq_nonneg positive_nonneg positive_reciprocal positive_mul
  rationalLE_of_rationalEq rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right
  quadForm quadForm_nonneg stdBasisVec bilinearForm_stdBasisVec)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_zero_right
  matSub_zero_left matSub_self matAdd_sub_cancel matMul_sub_left matMul_sub_right
  transpose_matAdd transpose_matNeg transpose_matSub transpose_scaleMat
  diagSumBody inst2_diagSumBody matTrace subst_matTrace matTrace_congr matTrace_well_formed
  matTrace_congr_matEq matTrace_zero matTrace_id matTrace_add matTrace_scale matTrace_neg
  matTrace_sub matTrace_transpose matTrace_mul_cyclic
  metricGram subst_metricGram metricProjector metricComplementProjector
  metricProjector_idempotent metricProjector_self_adjoint metricComplement_idempotent
  metricComplement_self_adjoint metricAdjoint subst_metricAdjoint
  metricAdjoint_eq_of_self_adjoint matTrace_self_adjoint_sq_nonneg)
open RationalPrimeValuation (nonzero value_of_representation)
open RationalPrimeValuationOrder (nonzero_of_rationalEq not_nonzero_of_rationalEq_zero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots scaledFactor pivotWeight
  positive_pivots_weights symmetric_positive_nonzero)
open RootFreeGreedyRank (orbit_step_gain trace_Z_sq_bound trace_complement_lower
  energy_upper_of_near_isometry greedy_gain_199_200)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Basic Helpers and Rational/ZT Bridges -/

private theorem subst_one' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_two' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (two : PTm n) = two := by
  simp only [two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_up_shift' {l : ℕ} (σ : Fin n → PTm l) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift, Syn.shift_subst]; simp

private theorem zero_lt_one : Γ ⊢[PRAAx] lt zero one := le_refl one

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

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem product_nonneg' {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hb : Γ ⊢[PRAAx] rationalLE scalarZero b) :
    Γ ⊢[PRAAx] rationalLE scalarZero (multiply a b) :=
  product_nonnegative a b ha hb

private theorem positive_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b)
    (ha : Γ ⊢[PRAAx] positive a) : Γ ⊢[PRAAx] positive b := by
  ipra_eqSubsts (positive (var 0) : Fm PTm 1) with [h] from ha
    using [RationalDivision.subst_positive]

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

private theorem scalar_one_positive : Γ ⊢[PRAAx] positive (scalarOne : PTm n) := by
  have hr : Γ ⊢[PRAAx] represents (scalarOne : PTm n) (ZT.ofNat one) one :=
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

private theorem positive_natCode_of_pos (k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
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

private theorem scalar_two_positive : Γ ⊢[PRAAx] positive (natCode (two : PTm n)) :=
  positive_natCode_of_pos two (le_succ_self one)

private theorem zero_or_nonzero (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq a scalarZero ⋎ nonzero a :=
  .orE (zero_or_succ (zabs (numeratorOf a)))
    (.orI₁ (RationalDivision.rationalEq_zero_of_zabs_eq_zero Prf.hyp0))
    (.orI₂ (Order.zero_lt_of_eq_succ Prf.hyp0))

private theorem add_self_eq_mul_two (a : PTm n) :
    Γ ⊢[PRAAx] add a a ≐ multiply (natCode (two : PTm n)) a := by
  have r1 : Γ ⊢[PRAAx] _ := represents_add a a _ _ _ _ (represents_self a) (represents_self a)
  have r2 : Γ ⊢[PRAAx] _ := represents_multiply (natCode two) a _ _ _ _
    (natCode_represents two) (represents_self a)
  refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (multiply_guard _ _) r1 r2
    (positive_product (denominator_positive a) (denominator_positive a))
    (positive_product (le_refl one) (denominator_positive a)) ?_
  apply ZT.derive
  simp only [two, one, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul,
    Q.mk_succ, Q.mk_zero, Q.mk_one, map_add, map_one, map_zero]
  ring

private theorem cancel_positive_rationalLE {k x y : PTm n}
    (hk : Γ ⊢[PRAAx] positive k)
    (h : Γ ⊢[PRAAx] rationalLE (multiply k x) (multiply k y)) :
    Γ ⊢[PRAAx] rationalLE x y := by
  have hkNZ := positive_nonzero hk
  have hkR := positive_reciprocal hk
  have hMul := multiply_monotone (reciprocal k) (multiply k x) (multiply k y)
    (le_of_lt hkR) h
  have hL : Γ ⊢[PRAAx] multiply (reciprocal k) (multiply k x) ≐ recode x :=
    (multiply_associative (reciprocal k) k x).eqSymm.eqTrans
      ((multiply_congr (multiply_reciprocal_left k hkNZ) (.eqRefl x)).eqTrans (multiply_one_left x))
  have hR : Γ ⊢[PRAAx] multiply (reciprocal k) (multiply k y) ≐ recode y :=
    (multiply_associative (reciprocal k) k y).eqSymm.eqTrans
      ((multiply_congr (multiply_reciprocal_left k hkNZ) (.eqRefl y)).eqTrans (multiply_one_left y))
  exact rationalLE_of_rationalEq
    (rationalEq_trans (rationalEq_of_eq hL) (rationalEq_recode x))
    (rationalEq_trans (rationalEq_of_eq hR) (rationalEq_recode y)) hMul

private theorem add_neg_add_left (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (negative (add a b)) a) (negative b) := by
  have r1 : Γ ⊢[PRAAx] _ := represents_add (negative (add a b)) a _ _ _ _
    (represents_negative (add a b) _ _ (represents_add a b _ _ _ _ (represents_self a) (represents_self b)))
    (represents_self a)
  have r2 : Γ ⊢[PRAAx] _ := represents_negative b _ _ (represents_self b)
  refine rationalEq_of_eq (canonical_equal _ _ _ _ _ _ (add_guard _ _) (negative_guard b) r1 r2
    (positive_product (positive_product (denominator_positive a) (denominator_positive b))
      (denominator_positive a))
    (denominator_positive b) ?_)
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  ring

private theorem mul_sq_two_assoc_eq (s A : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply s s) A ≐ multiply s (multiply s A) :=
  multiply_associative s s A

private theorem rationalLE_of_repr_nonneg {q : PTm n} {u : ZT n} {D : PTm n}
    (hr : Γ ⊢[PRAAx] represents q u D)
    (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] zle (ZT.ofNat zero) u) :
    Γ ⊢[PRAAx] rationalLE scalarZero q := by
  refine order_of_representations scalarZero q (ZT.ofNat zero) u one D
    (natCode_represents zero) hr (le_refl one) hD ?_
  refine zle_of_comb (zsl hu) ?_ (nn_zsl hu)
  rw [zsl_def]
  zsimp
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, Q.mk_one, map_zero, map_one]
  ring

private theorem repr_nonneg_of_rationalLE {q : PTm n} {u : ZT n} {D : PTm n}
    (hr : Γ ⊢[PRAAx] represents q u D)
    (_hD : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] rationalLE scalarZero q) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) u := by
  have h1 := to_zle scalarZero q hq
  have hr0 : Γ ⊢[PRAAx] represents (scalarZero : PTm n) (ZT.ofNat zero) one := natCode_represents zero
  have e0 := ZT.toZ_eq hr0
  have eq := ZT.toZ_eq hr
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, Q.mk_one, map_zero, map_one] at e0 eq
  have hscaled : Γ ⊢[PRAAx] zle (ZT.ofNat (denominatorOf q * denominatorOf scalarZero) * ZT.ofNat zero)
      (ZT.ofNat (denominatorOf q * denominatorOf scalarZero) * u) := by
    refine zle_of_comb (Groth.ι (Q.mk Γ D) * zsl h1) ?_
      (nn_mul (nn_term D) (nn_zsl h1))
    rw [zsl_def]
    zsimp
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, Q.mk_mul, map_zero, map_mul] at eq e0 ⊢
    linear_combination -Groth.ι (Q.mk Γ D) * (Groth.ι (Q.mk Γ (denominatorOf q)) * e0) +
      Groth.ι (Q.mk Γ (denominatorOf scalarZero)) * eq
  have hPos : Γ ⊢[PRAAx] le one (denominatorOf q * denominatorOf scalarZero) :=
    positive_product (denominator_positive q) (denominator_positive scalarZero)
  exact zt_mul_cancel_left_le hPos hscaled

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

private theorem mul_natCode_natCode (a b : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode a) (natCode b) ≐ natCode (a * b) := by
  have r1 : Γ ⊢[PRAAx] _ := represents_multiply (natCode a) (natCode b) _ _ _ _
    (natCode_represents a) (natCode_represents b)
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    r1 (natCode_represents (a * b))
    (positive_product (le_refl one) (le_refl one))
    (le_refl one) ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one, Q.mk_mul, map_mul]
  ring

private theorem nat_ratio_mul_cancel (p q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode q) (divide (natCode p) (natCode q))) (natCode p) := by
  have hqNZ := positive_nonzero (positive_natCode_of_pos q hq)
  have e1 : Γ ⊢[PRAAx] multiply (natCode q) (divide (natCode p) (natCode q)) ≐ recode (natCode p) :=
    (multiply_commutative _ _).eqTrans (multiply_divide_cancel (natCode p) (natCode q) hqNZ)
  exact rationalEq_trans (rationalEq_of_eq e1) (rationalEq_recode (natCode p))

private theorem nat_ratio_represents (p q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] represents (divide (natCode p) (natCode q)) (ZT.ofNat p) q := by
  have hEq := nat_ratio_mul_cancel p q hq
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

private theorem natCode_nonneg_rat (k : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (natCode k) := by
  refine order_of_representations scalarZero (natCode k) (ZT.ofNat zero) (ZT.ofNat k) one one
    (natCode_represents zero) (natCode_represents k) (le_refl one) (le_refl one) ?_
  refine zle_of_comb (Groth.ι (Q.mk Γ k)) ?_ (nn_term k)
  zsimp; simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_zero, Q.mk_one, map_zero, map_one]; ring

private theorem regroup_quad_sum (a b c : PTm n) :
    Γ ⊢[PRAAx] add (add a b) (add b c) ≐ add a (add (multiply (natCode two) b) c) := by
  have r1 : Γ ⊢[PRAAx] _ :=
    represents_add _ _ _ _ _ _
      (represents_add _ _ _ _ _ _ (represents_self a) (represents_self b))
      (represents_add _ _ _ _ _ _ (represents_self b) (represents_self c))
  have r2 : Γ ⊢[PRAAx] _ :=
    represents_add _ _ _ _ _ _
      (represents_self a)
      (represents_add _ _ _ _ _ _
        (represents_multiply (natCode two) b _ _ _ _ (natCode_represents two) (represents_self b))
        (represents_self c))
  refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (add_guard _ _) r1 r2
    (by ipra_pos with [denominator_positive a, denominator_positive b, denominator_positive c])
    (by ipra_pos with [denominator_positive a, denominator_positive b, denominator_positive c,
      le_refl (one : PTm n)]) ?_
  apply ZT.derive
  simp only [two, one, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul,
    Q.mk_succ, Q.mk_zero, Q.mk_one, map_add, map_one, map_zero]
  ring

private theorem mul_two_s_one_p (s p : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply (natCode two) (multiply s scalarOne)) p ≐
      multiply s (multiply (natCode two) p) := by
  have r1 : Γ ⊢[PRAAx] _ :=
    represents_multiply (multiply (natCode two) (multiply s scalarOne)) p _ _ _ _
      (represents_multiply (natCode two) (multiply s scalarOne) _ _ _ _
        (natCode_represents two) (represents_multiply s scalarOne _ _ _ _
          (represents_self s) (normalize_preserves_value (ZT.ofNat one) one (le_refl one))))
      (represents_self p)
  have r2 : Γ ⊢[PRAAx] _ :=
    represents_multiply s (multiply (natCode two) p) _ _ _ _ (represents_self s)
      (represents_multiply (natCode two) p _ _ _ _ (natCode_represents two) (represents_self p))
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _) r1 r2
    (by ipra_pos with [denominator_positive s, denominator_positive p, le_refl (one : PTm n)])
    (by ipra_pos with [denominator_positive s, denominator_positive p, le_refl (one : PTm n)]) ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, Q.mk_one, map_one]
  ring

private theorem congr_natCode {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] natCode a ≐ natCode b := by
  refine canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (natCode_represents a) (natCode_represents b) (le_refl one) (le_refl one) ?_
  apply ZT.derive
  simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_one, map_one, natEq h]

/-! ## Section 1: Rectangular Metric Adjoint & Hilbert–Schmidt Norm -/

/-- Rectangular `G₁, G₂`-metric adjoint `A* := G₂⁻¹ Aᵀ G₁ : N × M` for `A : M × N`. -/
def rectMetricAdjoint (G₁ G₂ A M N : PTm n) : PTm n :=
  matMul (matMul (ratInv G₂ N) (transpose A M N) N N M) G₁ N M M

/-- Metric Hilbert–Schmidt inner product `⟨A, B⟩_{G₁,G₂} := tr(A* B)` for `M × N` matrices. -/
def hsInner (G₁ G₂ A B M N : PTm n) : PTm n :=
  matTrace (matMul (rectMetricAdjoint G₁ G₂ A M N) B N M N) N

/-- Metric Hilbert–Schmidt squared norm `‖A‖²_{G₁,G₂} := ⟨A, A⟩_{G₁,G₂}`. -/
def hsNormSq (G₁ G₂ A M N : PTm n) : PTm n := hsInner G₁ G₂ A A M N

/-- Predicate that square `m × m` matrix `U` preserves metric `G`: `Uᵀ G U = G`. -/
def isMetricIsometry (G U m : PTm n) : Fm PTm n :=
  matEq (matMul (matMul (transpose U m m) G m m m) U m m m) G m m

/-- Predicate that square `m × m` matrix `A` is `G`-self-adjoint: `G A = Aᵀ G`. -/
def selfAdjoint (G A m : PTm n) : Fm PTm n :=
  matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m

/-- Predicate that square `m × m` matrix `P` is a `G`-orthogonal projector: `P² = P ∧ G P = Pᵀ G`. -/
def orthProjector (G P m : PTm n) : Fm PTm n :=
  matEq (matMul P P m m m) P m m ⋏ selfAdjoint G P m

ipra_subst rectMetricAdjoint [subst_matMul, subst_ratInv, subst_transpose]
ipra_subst hsInner [subst_matTrace, subst_matMul, subst_rectMetricAdjoint]
ipra_subst hsNormSq [subst_hsInner]
ipra_subst isMetricIsometry [subst_matEq, subst_matMul, subst_transpose]
ipra_subst selfAdjoint [subst_matEq, subst_matMul, subst_transpose]
ipra_subst orthProjector [Fm.subst_and, subst_matEq, subst_matMul, subst_selfAdjoint]

theorem rectMetricAdjoint_eq_metricAdjoint (G A m : PTm n) :
    rectMetricAdjoint G G A m m = metricAdjoint G A m := rfl

theorem rectMetricAdjoint_congr_matEq {G₁ G₂ A A' M N : PTm n}
    (h : Γ ⊢[PRAAx] matEq A A' M N) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ A M N) (rectMetricAdjoint G₁ G₂ A' M N) N M :=
  matMul_congr_left G₁ N M M
    (matMul_congr_right (ratInv G₂ N) N N M (transpose_congr_matEq h))

theorem rectMetricAdjoint_add (G₁ G₂ A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ (matAdd A B M N) M N)
      (matAdd (rectMetricAdjoint G₁ G₂ A M N) (rectMetricAdjoint G₁ G₂ B M N) N M) N M := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_congr_left G₁ N M M
    (matEq_trans (matMul_congr_right (ratInv G₂ N) N N M (transpose_matAdd A B M N))
      (matMul_add_right (ratInv G₂ N) (transpose A M N) (transpose B M N) N N M))
  exact matEq_trans h1 (matMul_add_left _ _ G₁ N M M)

theorem rectMetricAdjoint_neg (G₁ G₂ A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ (matNeg A M N) M N)
      (matNeg (rectMetricAdjoint G₁ G₂ A M N) N M) N M := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_congr_left G₁ N M M
    (matEq_trans (matMul_congr_right (ratInv G₂ N) N N M (transpose_matNeg A M N))
      (matMul_neg_right (ratInv G₂ N) (transpose A M N) N N M))
  exact matEq_trans h1 (matMul_neg_left _ G₁ N M M)

theorem rectMetricAdjoint_sub (G₁ G₂ A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ (matSub A B M N) M N)
      (matSub (rectMetricAdjoint G₁ G₂ A M N) (rectMetricAdjoint G₁ G₂ B M N) N M) N M :=
  matEq_trans (rectMetricAdjoint_add G₁ G₂ A (matNeg B M N) M N)
    (matAdd_congr_matEq (matEq_refl _ N M) (rectMetricAdjoint_neg G₁ G₂ B M N))

theorem rectMetricAdjoint_scale (G₁ G₂ s A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ (scaleMat s A M N) M N)
      (scaleMat s (rectMetricAdjoint G₁ G₂ A M N) N M) N M := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_congr_left G₁ N M M
    (matEq_trans (matMul_congr_right (ratInv G₂ N) N N M (transpose_scaleMat s A M N))
      (scaleMat_mul_left s (ratInv G₂ N) (transpose A M N) N N M))
  exact matEq_trans h1 (scaleMat_mul_right s _ G₁ N M M)

theorem rectMetricAdjoint_invol (G₁ G₂ A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁nz : Γ ⊢[PRAAx] nonzero (determinant G₁ M))
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₂ G₁ (rectMetricAdjoint G₁ G₂ A M N) N M) A M N := by
  have hG₁T : Γ ⊢[PRAAx] matEq (transpose G₁ M M) G₁ M M := symmetric_to_matEq_transpose hG₁sym
  have hG₂invSym : Γ ⊢[PRAAx] matEq (transpose (ratInv G₂ N) N N) (ratInv G₂ N) N N :=
    symmetric_to_matEq_transpose (ratInv_symmetric G₂ N hG₂sym hG₂nz)
  have hT1 : Γ ⊢[PRAAx] matEq (transpose (rectMetricAdjoint G₁ G₂ A M N) N M)
      (matMul G₁ (matMul A (ratInv G₂ N) M N N) M M N) M N := by
    have p1 : Γ ⊢[PRAAx] _ :=
      transpose_matMul (matMul (ratInv G₂ N) (transpose A M N) N N M) G₁ N M M
    have p2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul (ratInv G₂ N) (transpose A M N) N N M)
      (matMul_congr_matEq (transpose_transpose A M N) hG₂invSym)
    exact matEq_trans p1 (matMul_congr_matEq hG₁T p2)
  have h1 : Γ ⊢[PRAAx] _ :=
    matMul_congr_left G₂ M N N (matMul_congr_right (ratInv G₁ M) M M N hT1)
  have h2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (ratInv G₁ M) (matMul G₁ (matMul A (ratInv G₂ N) M N N) M M N) M M N) G₂ M N N)
      (matMul (matMul A (ratInv G₂ N) M N N) G₂ M N N) M N :=
    matMul_congr_left G₂ M N N
      (matEq_trans (matEq_symm (matMul_assoc (ratInv G₁ M) G₁ (matMul A (ratInv G₂ N) M N N) M M M N))
        (matEq_trans (matMul_congr_left _ M M N (ratInv_mul_left G₁ M hG₁nz)) (matMul_id_left _ M N)))
  have h3 : Γ ⊢[PRAAx] matEq (matMul (matMul A (ratInv G₂ N) M N N) G₂ M N N) A M N :=
    matEq_trans (matMul_assoc A (ratInv G₂ N) G₂ M N N N)
      (matEq_trans (matMul_congr_right A M N N (ratInv_mul_left G₂ N hG₂nz)) (matMul_id_right A M N))
  exact matEq_trans h1 (matEq_trans h2 h3)

theorem rectMetricAdjoint_mul (G₁ G₂ G₃ A B M K N : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ K)) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₃ (matMul A B M K N) M N)
      (matMul (rectMetricAdjoint G₂ G₃ B K N) (rectMetricAdjoint G₁ G₂ A M K) N K M) N M := by
  let G₃inv := ratInv G₃ N
  let G₂inv := ratInv G₂ K
  have hL : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₃ (matMul A B M K N) M N)
      (matMul (matMul G₃inv (matMul (transpose B K N) (transpose A M K) N K M) N N M) G₁ N M M) N M :=
    matMul_congr_left G₁ N M M (matMul_congr_right G₃inv N N M (transpose_matMul A B M K N))
  have hMid : Γ ⊢[PRAAx] matEq
      (matMul (matMul G₃inv (matMul (transpose B K N) (transpose A M K) N K M) N N M) G₁ N M M)
      (matMul (matMul (matMul G₃inv (transpose B K N) N N K) (matMul G₂ G₂inv K K K) N K K)
        (matMul (transpose A M K) G₁ K M M) N K M) N M := by
    have a1 : Γ ⊢[PRAAx] _ :=
      matMul_congr_left G₁ N M M (matEq_symm (matMul_assoc G₃inv (transpose B K N) (transpose A M K) N N K M))
    have a2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul G₃inv (transpose B K N) N N K) (transpose A M K) G₁ N K M M
    have a3 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul (transpose A M K) G₁ K M M) N K M
      (matEq_symm (matMul_id_right (matMul G₃inv (transpose B K N) N N K) N K))
    have a4 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul (transpose A M K) G₁ K M M) N K M
      (matMul_congr_right (matMul G₃inv (transpose B K N) N N K) N K K
        (matEq_symm (ratInv_mul_right G₂ K hG₂nz)))
    exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 a4))
  have hR : Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul G₃inv (transpose B K N) N N K) (matMul G₂ G₂inv K K K) N K K)
        (matMul (transpose A M K) G₁ K M M) N K M)
      (matMul (rectMetricAdjoint G₂ G₃ B K N) (rectMetricAdjoint G₁ G₂ A M K) N K M) N M := by
    have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul (transpose A M K) G₁ K M M) N K M
      (matEq_symm (matMul_assoc (matMul G₃inv (transpose B K N) N N K) G₂ G₂inv N K K K))
    have s2 : Γ ⊢[PRAAx] _ := matMul_assoc (rectMetricAdjoint G₂ G₃ B K N) G₂inv (matMul (transpose A M K) G₁ K M M) N K K M
    have s3 : Γ ⊢[PRAAx] _ := matMul_congr_right (rectMetricAdjoint G₂ G₃ B K N) N K M
      (matEq_symm (matMul_assoc G₂inv (transpose A M K) G₁ K K M M))
    exact matEq_trans s1 (matEq_trans s2 s3)
  exact matEq_trans hL (matEq_trans hMid hR)

theorem hsInner_congr_matEq {G₁ G₂ A A' B B' M N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M N) (hB : Γ ⊢[PRAAx] matEq B B' M N) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ A B M N ≐ hsInner G₁ G₂ A' B' M N :=
  matTrace_congr_matEq (matMul_congr_matEq (rectMetricAdjoint_congr_matEq hA) hB)

theorem hsInner_add_left (G₁ G₂ A₁ A₂ B M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ (matAdd A₁ A₂ M N) B M N ≐
      add (hsInner G₁ G₂ A₁ B M N) (hsInner G₁ G₂ A₂ B M N) := by
  have h1 : Γ ⊢[PRAAx] _ := matTrace_congr_matEq
    (matEq_trans (matMul_congr_left B N M N (rectMetricAdjoint_add G₁ G₂ A₁ A₂ M N))
      (matMul_add_left (rectMetricAdjoint G₁ G₂ A₁ M N) (rectMetricAdjoint G₁ G₂ A₂ M N) B N M N))
  exact h1.eqTrans (matTrace_add _ _ N)

theorem hsInner_add_right (G₁ G₂ A B₁ B₂ M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ A (matAdd B₁ B₂ M N) M N ≐
      add (hsInner G₁ G₂ A B₁ M N) (hsInner G₁ G₂ A B₂ M N) := by
  have h1 : Γ ⊢[PRAAx] _ := matTrace_congr_matEq
    (matMul_add_right (rectMetricAdjoint G₁ G₂ A M N) B₁ B₂ N M N)
  exact h1.eqTrans (matTrace_add _ _ N)

theorem hsInner_scale_left (G₁ G₂ s A B M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ (scaleMat s A M N) B M N ≐
      multiply s (hsInner G₁ G₂ A B M N) := by
  have h1 : Γ ⊢[PRAAx] _ := matTrace_congr_matEq
    (matEq_trans (matMul_congr_left B N M N (rectMetricAdjoint_scale G₁ G₂ s A M N))
      (scaleMat_mul_right s (rectMetricAdjoint G₁ G₂ A M N) B N M N))
  exact h1.eqTrans (matTrace_scale s _ N)

theorem hsInner_scale_right (G₁ G₂ s A B M N : PTm n) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ A (scaleMat s B M N) M N ≐
      multiply s (hsInner G₁ G₂ A B M N) := by
  have h1 : Γ ⊢[PRAAx] _ := matTrace_congr_matEq
    (scaleMat_mul_left s (rectMetricAdjoint G₁ G₂ A M N) B N M N)
  exact h1.eqTrans (matTrace_scale s _ N)

theorem hsInner_symm (G₁ G₂ A B M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ A B M N ≐ hsInner G₁ G₂ B A M N := by
  have hG₁T : Γ ⊢[PRAAx] matEq (transpose G₁ M M) G₁ M M := symmetric_to_matEq_transpose hG₁sym
  have hG₂invSym : Γ ⊢[PRAAx] matEq (transpose (ratInv G₂ N) N N) (ratInv G₂ N) N N :=
    symmetric_to_matEq_transpose (ratInv_symmetric G₂ N hG₂sym hG₂nz)
  let G₂inv := ratInv G₂ N
  have hT : Γ ⊢[PRAAx] matEq (transpose (matMul (rectMetricAdjoint G₁ G₂ A M N) B N M N) N N)
      (matMul (matMul (matMul (transpose B M N) G₁ N M M) A N M N) G₂inv N N N) N N := by
    have p1 : Γ ⊢[PRAAx] _ := transpose_matMul (rectMetricAdjoint G₁ G₂ A M N) B N M N
    have p2 : Γ ⊢[PRAAx] _ := transpose_matMul (matMul G₂inv (transpose A M N) N N M) G₁ N M M
    have p3 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul G₂inv (transpose A M N) N N M)
      (matMul_congr_matEq (transpose_transpose A M N) hG₂invSym)
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose B M N) N M N
      (matEq_trans p2 (matMul_congr_matEq hG₁T p3))
    have p4_assoc : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose B M N) N M N
      (matEq_symm (matMul_assoc G₁ A G₂inv M M N N))
    have p5 : Γ ⊢[PRAAx] _ := matEq_symm
      (matMul_assoc (transpose B M N) (matMul G₁ A M M N) G₂inv N M N N)
    have p6 : Γ ⊢[PRAAx] _ := matMul_congr_left G₂inv N N N
      (matEq_symm (matMul_assoc (transpose B M N) G₁ A N M M N))
    exact matEq_trans p1 (matEq_trans p4 (matEq_trans p4_assoc (matEq_trans p5 p6)))
  have hCyc : Γ ⊢[PRAAx] matTrace
      (matMul (matMul (matMul (transpose B M N) G₁ N M M) A N M N) G₂inv N N N) N ≐
      matTrace (matMul G₂inv (matMul (matMul (transpose B M N) G₁ N M M) A N M N) N N N) N :=
    matTrace_mul_cyclic _ G₂inv N N
  have hR : Γ ⊢[PRAAx] matEq
      (matMul G₂inv (matMul (matMul (transpose B M N) G₁ N M M) A N M N) N N N)
      (matMul (rectMetricAdjoint G₁ G₂ B M N) A N M N) N N := by
    have a1 : Γ ⊢[PRAAx] _ := matEq_symm
      (matMul_assoc G₂inv (matMul (transpose B M N) G₁ N M M) A N N M N)
    have a2 : Γ ⊢[PRAAx] _ := matMul_congr_left A N M N
      (matEq_symm (matMul_assoc G₂inv (transpose B M N) G₁ N N M M))
    exact matEq_trans a1 a2
  exact (matTrace_transpose _ N).eqSymm.eqTrans
    ((matTrace_congr_matEq hT).eqTrans (hCyc.eqTrans (matTrace_congr_matEq hR)))

theorem hsInner_adjoint (G₁ G₂ A B M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁nz : Γ ⊢[PRAAx] nonzero (determinant G₁ M))
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] hsInner G₁ G₂ A B M N ≐
      hsInner G₂ G₁ (rectMetricAdjoint G₁ G₂ A M N) (rectMetricAdjoint G₁ G₂ B M N) N M := by
  have hInv := rectMetricAdjoint_invol G₁ G₂ A M N hG₁sym hG₁nz hG₂sym hG₂nz
  have hSym := hsInner_symm G₁ G₂ A B M N hG₁sym hG₂sym hG₂nz
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul (rectMetricAdjoint G₁ G₂ B M N) A N M N) N ≐
      matTrace (matMul A (rectMetricAdjoint G₁ G₂ B M N) M N M) M :=
    matTrace_mul_cyclic (rectMetricAdjoint G₁ G₂ B M N) A N M
  have hAdj : Γ ⊢[PRAAx] matEq (matMul A (rectMetricAdjoint G₁ G₂ B M N) M N M)
      (matMul (rectMetricAdjoint G₂ G₁ (rectMetricAdjoint G₁ G₂ A M N) N M)
        (rectMetricAdjoint G₁ G₂ B M N) M N M) M M :=
    matMul_congr_left (rectMetricAdjoint G₁ G₂ B M N) M N M (matEq_symm hInv)
  exact hSym.eqTrans (hCyc.eqTrans (matTrace_congr_matEq hAdj))

theorem hsNormSq_congr_matEq {G₁ G₂ A A' M N : PTm n}
    (h : Γ ⊢[PRAAx] matEq A A' M N) :
    Γ ⊢[PRAAx] hsNormSq G₁ G₂ A M N ≐ hsNormSq G₁ G₂ A' M N :=
  hsInner_congr_matEq h h

private theorem weight_at_positive (H m k : PTm n) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] positive (entry (weightList pivotWeight m (pairT H m)) k) := by
  have hPW := positive_pivots_weights H m hPos
  have hkPW : Γ ⊢[PRAAx] le one (inst2 pivotWeight k (pairT H m)) := by
    have hallE : Γ ⊢[PRAAx] lt k m ⟶ le one (inst2 pivotWeight k (pairT H m)) := by
      simpa only [RationalGramDiagonal.positiveWeights, Fm.subst_imp, subst_lt, subst_le,
        subst_inst2, subst_one', subst_pairT, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hPW.allE k
    exact hallE.impE hk
  have hPosNC : Γ ⊢[PRAAx] positive (natCode (inst2 pivotWeight k (pairT H m))) :=
    positive_natCode_of_pos _ hkPW
  exact positive_congr (weight_read pivotWeight m (pairT H m) k hk).eqSymm hPosNC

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
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left A N M N
      (matMul_congr_left G₁ N M M (matMul_congr_left (transpose A M N) N N M hG₂inv))
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left A N M N
      (matMul_congr_left G₁ N M M
        (matMul_assoc (matMul L₂inv D₂inv N N N) (transpose L₂inv N N) (transpose A M N) N N N M))
    have hCT : Γ ⊢[PRAAx] matEq (transpose C M N)
        (matMul (transpose L₂inv N N) (transpose A M N) N N M) N M :=
      transpose_matMul A L₂inv M N N
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_left A N M N
      (matMul_congr_left G₁ N M M
        (matMul_congr_right (matMul L₂inv D₂inv N N N) N N M (matEq_symm hCT)))
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left A N M N
      (matEq_trans
        (matMul_assoc (matMul L₂inv D₂inv N N N) (transpose C M N) G₁ N N M M)
        (matMul_assoc L₂inv D₂inv (matMul (transpose C M N) G₁ N M M) N N N M))
    have p5 : Γ ⊢[PRAAx] _ :=
      matMul_assoc L₂inv (matMul D₂inv (matMul (transpose C M N) G₁ N M M) N N M) A N N M N
    have p6 : Γ ⊢[PRAAx] _ := matMul_congr_right L₂inv N N N
      (matMul_assoc D₂inv (matMul (transpose C M N) G₁ N M M) A N N M N)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 (matEq_trans p5 p6))))
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul L₂inv P₂ N N N) N ≐
      matTrace (matMul P₂ L₂inv N N N) N :=
    matTrace_mul_cyclic L₂inv P₂ N N
  have hRHS : Γ ⊢[PRAAx] matEq (matMul P₂ L₂inv N N N) (matMul D₂inv K N N N) N N := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_assoc D₂inv
      (matMul (matMul (transpose C M N) G₁ N M M) A N M N) L₂inv N N N N
    have a2 : Γ ⊢[PRAAx] _ := matMul_congr_right D₂inv N N N
      (matMul_assoc (matMul (transpose C M N) G₁ N M M) A L₂inv N M N N)
    exact matEq_trans a1 a2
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
    have hDiagK : Δ ⊢[PRAAx] rationalEq (quadForm Ks ej Ns) (cell Ks j j) :=
      bilinearForm_stdBasisVec Ks Ns j j hj hj
    have hQuadEq : Δ ⊢[PRAAx] rationalEq (quadForm G₁s vj Ms) (quadForm Ks ej Ns) := by
      have p1 : Δ ⊢[PRAAx] matEq (matMul (transpose vj Ms one) G₁s one Ms Ms)
          (matMul (transpose ej Ns one) (matMul (transpose Cs Ms Ns) G₁s Ns Ms Ms) one Ns Ms)
          one Ms := by
        have t1 : Δ ⊢[PRAAx] _ := matMul_congr_left G₁s one Ms Ms (transpose_matMul Cs ej Ms Ns one)
        exact matEq_trans t1 (matMul_assoc (transpose ej Ns one) (transpose Cs Ms Ns) G₁s one Ns Ms Ms)
      have p2 : Δ ⊢[PRAAx] matEq
          (matMul (matMul (transpose vj Ms one) G₁s one Ms Ms) vj one Ms one)
          (matMul (matMul (transpose ej Ns one) Ks one Ns Ns) ej one Ns one) one one := by
        have q1 : Δ ⊢[PRAAx] _ := matMul_congr_left vj one Ms one p1
        have q2 : Δ ⊢[PRAAx] _ := matMul_assoc
          (matMul (transpose ej Ns one) (matMul (transpose Cs Ms Ns) G₁s Ns Ms Ms) one Ns Ms)
          Cs ej one Ms Ns one
        have q3 : Δ ⊢[PRAAx] _ := matMul_congr_left ej one Ns one
          (matMul_assoc (transpose ej Ns one) (matMul (transpose Cs Ms Ns) G₁s Ns Ms Ms) Cs one Ns Ms Ns)
        exact matEq_trans q1 (matEq_trans (matEq_symm q2) q3)
      exact matEq_at p2 zero_lt_one zero_lt_one
    have hv : Δ ⊢[PRAAx] rationalLE scalarZero (quadForm G₁s vj Ms) := by
      have q : Δ ⊢[PRAAx] Fm.all (rationalLE scalarZero
          (quadForm (Syn.shift G₁s) (var 0) (Syn.shift Ms))) := by
        have up (t : PTm n) :
            Syn.subst (Syn.up (fun i : Fin n => (var i.succ : PTm (n+1)))) (Syn.shift t) =
              Syn.shift (Syn.shift t) := by
          change _ = Syn.shift (Syn.subst (fun i : Fin n => (var i.succ : PTm (n+1))) t)
          rw [Syn.subst_shift, Syn.shift_subst]
          simp
        simpa only [G₁s, Ms, Fm.shift, Fm.subst_all, subst_rationalLE, subst_scalarZero,
          RationalPositiveDefiniteInverse.subst_quadForm, Syn.subst_var, Syn.up_zero,
          up] using hQ.shift.wk
      simpa only [subst_rationalLE, subst_scalarZero, RationalPositiveDefiniteInverse.subst_quadForm,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using q.allE vj
    have hKjjNN : Δ ⊢[PRAAx] rationalLE scalarZero (cell Ks j j) :=
      rationalLE_of_rationalEq_right (rationalEq_trans hQuadEq hDiagK) hv
    have hCellNN : Δ ⊢[PRAAx] rationalLE scalarZero (cell (matMul D₂invs Ks Ns Ns Ns) j j) :=
      rationalLE_of_rationalEq_right (rationalEq_symm hDiagCell) (product_nonneg' hInvNN hKjjNN)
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

theorem hsNormSq_unitary_left (G₁ G₂ U A M N : PTm n)
    (hU : Γ ⊢[PRAAx] isMetricIsometry G₁ U M) :
    Γ ⊢[PRAAx] hsNormSq G₁ G₂ (matMul U A M M N) M N ≐ hsNormSq G₁ G₂ A M N := by
  let G₂inv := ratInv G₂ N
  have h1 : Γ ⊢[PRAAx] matEq
      (matMul (rectMetricAdjoint G₁ G₂ (matMul U A M M N) M N) (matMul U A M M N) N M N)
      (matMul (rectMetricAdjoint G₁ G₂ A M N) A N M N) N N := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul U A M M N) N M N
      (matMul_congr_left G₁ N M M (matMul_congr_right G₂inv N N M (transpose_matMul U A M M N)))
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul U A M M N) N M N
      (matMul_congr_left G₁ N M M (matEq_symm (matMul_assoc G₂inv (transpose A M N) (transpose U M M) N N M M)))
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul U A M M N) N M N
      (matMul_assoc (matMul G₂inv (transpose A M N) N N M) (transpose U M M) G₁ N M M M)
    have p4 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul G₂inv (transpose A M N) N N M)
      (matMul (transpose U M M) G₁ M M M) (matMul U A M M N) N M M N
    have p5 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul G₂inv (transpose A M N) N N M) N M N
      (matEq_symm (matMul_assoc (matMul (transpose U M M) G₁ M M M) U A M M M N))
    have p6 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul G₂inv (transpose A M N) N N M) N M N
      (matMul_congr_left A M M N hU)
    have p7 : Γ ⊢[PRAAx] _ :=
      matEq_symm (matMul_assoc (matMul G₂inv (transpose A M N) N N M) G₁ A N M M N)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 (matEq_trans p5 (matEq_trans p6 p7)))))
  exact matTrace_congr_matEq h1

private theorem zero_left_mul_sub_self_adjoint_idempotent (G P M : PTm n)
    (hP : Γ ⊢[PRAAx] orthProjector G P M) :
    let Q := matSub (identityMat M) P M M
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose P M M) G M M M) Q M M M) (zeroMat M M) M M := by
  intro Q
  have hP2 := hP.andE₁
  have hPSA := hP.andE₂
  have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left Q M M M (matEq_symm hPSA)
  have s2 : Γ ⊢[PRAAx] _ := matMul_assoc G P Q M M M M
  have s3 : Γ ⊢[PRAAx] matEq (matMul P Q M M M) (zeroMat M M) M M := by
    have d1 : Γ ⊢[PRAAx] _ := matMul_sub_right P (identityMat M) P M M M
    have d2 : Γ ⊢[PRAAx] _ := matSub_congr_matEq (matMul_id_right P M M) hP2
    exact matEq_trans d1 (matEq_trans d2 (matSub_self P M M))
  exact matEq_trans s1 (matEq_trans s2 (matEq_trans (matMul_congr_right G M M M s3) (matMul_zero_right M M M G)))

theorem hsNormSq_left_pythagoras (G₁ G₂ P A M N : PTm n)
    (hP : Γ ⊢[PRAAx] orthProjector G₁ P M) :
    let Q := matSub (identityMat M) P M M
    Γ ⊢[PRAAx] rationalEq (hsNormSq G₁ G₂ A M N)
      (add (hsNormSq G₁ G₂ (matMul P A M M N) M N)
        (hsNormSq G₁ G₂ (matMul Q A M M N) M N)) := by
  intro Q
  let PA := matMul P A M M N
  let QA := matMul Q A M M N
  let PQ := matAdd PA QA M N
  have hDecomp : Γ ⊢[PRAAx] matEq A PQ M N := by
    have c1 : Γ ⊢[PRAAx] matEq (matAdd P Q M M) (identityMat M) M M :=
      matEq_trans (matAdd_comm P Q M M) (matAdd_sub_cancel (identityMat M) P M M)
    exact matEq_trans (matEq_symm (matMul_id_left A M N))
      (matEq_trans (matMul_congr_left A M M N (matEq_symm c1)) (matMul_add_left P Q A M M N))
  have hSplit : Γ ⊢[PRAAx] hsNormSq G₁ G₂ A M N ≐
      add (add (hsInner G₁ G₂ PA PA M N) (hsInner G₁ G₂ PA QA M N))
        (add (hsInner G₁ G₂ QA PA M N) (hsInner G₁ G₂ QA QA M N)) := by
    have e0 := hsNormSq_congr_matEq (G₁ := G₁) (G₂ := G₂) hDecomp
    have e1 : Γ ⊢[PRAAx] _ := hsInner_add_left G₁ G₂ PA QA PQ M N
    have e2 : Γ ⊢[PRAAx] _ := add_congr (hsInner_add_right G₁ G₂ PA PA QA M N) (hsInner_add_right G₁ G₂ QA PA QA M N)
    exact e0.eqTrans (e1.eqTrans e2)
  have cross_zero : ∀ X Y : PTm n,
      (Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X M M) G₁ M M M) Y M M M) (zeroMat M M) M M) →
      (Γ ⊢[PRAAx] hsInner G₁ G₂ (matMul X A M M N) (matMul Y A M M N) M N ≐ scalarZero) := by
    intro X Y hXY
    let G₂inv := ratInv G₂ N
    have hM : Γ ⊢[PRAAx] matEq
        (matMul (rectMetricAdjoint G₁ G₂ (matMul X A M M N) M N) (matMul Y A M M N) N M N)
        (zeroMat N N) N N := by
      have t1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul Y A M M N) N M N
        (matMul_congr_left G₁ N M M (matMul_congr_right G₂inv N N M (transpose_matMul X A M M N)))
      have t2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul Y A M M N) N M N
        (matMul_congr_left G₁ N M M (matEq_symm (matMul_assoc G₂inv (transpose A M N) (transpose X M M) N N M M)))
      have t3 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul Y A M M N) N M N
        (matMul_assoc (matMul G₂inv (transpose A M N) N N M) (transpose X M M) G₁ N M M M)
      have t4 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul G₂inv (transpose A M N) N N M)
        (matMul (transpose X M M) G₁ M M M) (matMul Y A M M N) N M M N
      have t5 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul G₂inv (transpose A M N) N N M) N M N
        (matEq_symm (matMul_assoc (matMul (transpose X M M) G₁ M M M) Y A M M M N))
      have t6 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul G₂inv (transpose A M N) N N M) N M N
        (matEq_trans (matMul_congr_left A M M N hXY) (matMul_zero_left M M N A))
      have t7 : Γ ⊢[PRAAx] _ := matMul_zero_right N M N (matMul G₂inv (transpose A M N) N N M)
      exact matEq_trans t1 (matEq_trans t2 (matEq_trans t3 (matEq_trans t4 (matEq_trans t5 (matEq_trans t6 t7)))))
    exact (matTrace_congr_matEq hM).eqTrans (matTrace_zero N)
  have hPTGQ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose P M M) G₁ M M M) Q M M M) (zeroMat M M) M M :=
    zero_left_mul_sub_self_adjoint_idempotent G₁ P M hP
  have hQTGP : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Q M M) G₁ M M M) P M M M) (zeroMat M M) M M := by
    have hP2 := hP.andE₁
    have hPSA := hP.andE₂
    have hQSA : Γ ⊢[PRAAx] selfAdjoint G₁ Q M := by
      have dL : Γ ⊢[PRAAx] matEq (matMul G₁ Q M M M) (matSub G₁ (matMul G₁ P M M M) M M) M M :=
        matEq_trans (matMul_sub_right G₁ (identityMat M) P M M M)
          (matSub_congr_matEq (matMul_id_right G₁ M M) (matEq_refl _ M M))
      have dQT : Γ ⊢[PRAAx] matEq (transpose Q M M) (matSub (identityMat M) (transpose P M M) M M) M M :=
        matEq_trans (transpose_matSub (identityMat M) P M M)
          (matSub_congr_matEq (transpose_identityMat M) (matEq_refl _ M M))
      have dR : Γ ⊢[PRAAx] matEq (matMul (transpose Q M M) G₁ M M M)
          (matSub G₁ (matMul (transpose P M M) G₁ M M M) M M) M M :=
        matEq_trans (matMul_congr_left G₁ M M M dQT)
          (matEq_trans (matMul_sub_left (identityMat M) (transpose P M M) G₁ M M M)
            (matSub_congr_matEq (matMul_id_left G₁ M M) (matEq_refl _ M M)))
      exact matEq_trans dL (matEq_trans (matSub_congr_matEq (matEq_refl G₁ M M) hPSA) (matEq_symm dR))
    have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left P M M M (matEq_symm hQSA)
    have s2 : Γ ⊢[PRAAx] _ := matMul_assoc G₁ Q P M M M M
    have s3 : Γ ⊢[PRAAx] matEq (matMul Q P M M M) (zeroMat M M) M M :=
      matEq_trans (matMul_sub_left (identityMat M) P P M M M)
        (matEq_trans (matSub_congr_matEq (matMul_id_left P M M) hP2) (matSub_self P M M))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans (matMul_congr_right G₁ M M M s3) (matMul_zero_right M M M G₁)))
  have hPQ0 := cross_zero P Q hPTGQ
  have hQP0 := cross_zero Q P hQTGP
  have hL : Γ ⊢[PRAAx] rationalEq (add (hsInner G₁ G₂ PA PA M N) (hsInner G₁ G₂ PA QA M N))
      (hsNormSq G₁ G₂ PA M N) :=
    rationalEq_trans (rationalEq_of_eq ((add_congr (.eqRefl _) hPQ0).eqTrans (add_zero_right _)))
      (rationalEq_recode _)
  have hR : Γ ⊢[PRAAx] rationalEq (add (hsInner G₁ G₂ QA PA M N) (hsInner G₁ G₂ QA QA M N))
      (hsNormSq G₁ G₂ QA M N) :=
    rationalEq_trans (rationalEq_of_eq ((add_congr hQP0 (.eqRefl _)).eqTrans (add_zero_left _)))
      (rationalEq_recode _)
  exact rationalEq_trans (rationalEq_of_eq hSplit) (rationalEq_add_congr hL hR)

theorem hsNormSq_left_projector_le (G₁ G₂ P A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ N)
    (hP : Γ ⊢[PRAAx] orthProjector G₁ P M) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G₁ G₂ (matMul P A M M N) M N) (hsNormSq G₁ G₂ A M N) := by
  let Q := matSub (identityMat M) P M M
  have hQnn : Γ ⊢[PRAAx] rationalLE scalarZero (hsNormSq G₁ G₂ (matMul Q A M M N) M N) :=
    hsNormSq_nonneg G₁ G₂ (matMul Q A M M N) M N hG₁sym hG₁pos hG₂sym hG₂pos
  have hLe : Γ ⊢[PRAAx] rationalLE (add (hsNormSq G₁ G₂ (matMul P A M M N) M N) scalarZero)
      (add (hsNormSq G₁ G₂ (matMul P A M M N) M N) (hsNormSq G₁ G₂ (matMul Q A M M N) M N)) :=
    add_monotone _ _ scalarZero _ (reflexive _) hQnn
  have hP0 : Γ ⊢[PRAAx] rationalEq (add (hsNormSq G₁ G₂ (matMul P A M M N) M N) scalarZero)
      (hsNormSq G₁ G₂ (matMul P A M M N) M N) :=
    rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)
  exact rationalLE_of_rationalEq hP0
    (rationalEq_symm (hsNormSq_left_pythagoras G₁ G₂ P A M N hP)) hLe

theorem hsNormSq_right_pythagoras (G₁ G₂ R A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁nz : Γ ⊢[PRAAx] nonzero (determinant G₁ M))
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N))
    (hR : Γ ⊢[PRAAx] orthProjector G₂ R N) :
    let Q := matSub (identityMat N) R N N
    Γ ⊢[PRAAx] rationalEq (hsNormSq G₁ G₂ A M N)
      (add (hsNormSq G₁ G₂ (matMul A R M N N) M N)
        (hsNormSq G₁ G₂ (matMul A Q M N N) M N)) := by
  intro Q
  have hAdjA := hsInner_adjoint G₁ G₂ A A M N hG₁sym hG₁nz hG₂sym hG₂nz
  have hRSA : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₂ G₂ R N N) R N N :=
    matEq_trans (matEq_refl _ N N) (metricAdjoint_eq_of_self_adjoint G₂ R N hG₂nz hR.andE₂)
  have hQSA : Γ ⊢[PRAAx] selfAdjoint G₂ Q N := by
    have dL : Γ ⊢[PRAAx] _ := matEq_trans (matMul_sub_right G₂ (identityMat N) R N N N)
      (matSub_congr_matEq (matMul_id_right G₂ N N) (matEq_refl _ N N))
    have dQT : Γ ⊢[PRAAx] matEq (transpose Q N N) (matSub (identityMat N) (transpose R N N) N N) N N :=
      matEq_trans (transpose_matSub (identityMat N) R N N)
        (matSub_congr_matEq (transpose_identityMat N) (matEq_refl _ N N))
    have dR : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left G₂ N N N dQT)
      (matEq_trans (matMul_sub_left (identityMat N) (transpose R N N) G₂ N N N)
        (matSub_congr_matEq (matMul_id_left G₂ N N) (matEq_refl _ N N)))
    exact matEq_trans dL (matEq_trans (matSub_congr_matEq (matEq_refl G₂ N N) hR.andE₂) (matEq_symm dR))
  have hQAdj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₂ G₂ Q N N) Q N N :=
    metricAdjoint_eq_of_self_adjoint G₂ Q N hG₂nz hQSA
  have eAR : Γ ⊢[PRAAx] hsNormSq G₁ G₂ (matMul A R M N N) M N ≐
      hsNormSq G₂ G₁ (matMul R (rectMetricAdjoint G₁ G₂ A M N) N N M) N M := by
    have a0 := hsInner_adjoint G₁ G₂ (matMul A R M N N) (matMul A R M N N) M N hG₁sym hG₁nz hG₂sym hG₂nz
    have a1 : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ (matMul A R M N N) M N)
        (matMul R (rectMetricAdjoint G₁ G₂ A M N) N N M) N M :=
      matEq_trans (rectMetricAdjoint_mul G₁ G₂ G₂ A R M N N hG₂nz)
        (matMul_congr_left (rectMetricAdjoint G₁ G₂ A M N) N N M hRSA)
    exact a0.eqTrans (hsNormSq_congr_matEq a1)
  have eAQ : Γ ⊢[PRAAx] hsNormSq G₁ G₂ (matMul A Q M N N) M N ≐
      hsNormSq G₂ G₁ (matMul Q (rectMetricAdjoint G₁ G₂ A M N) N N M) N M := by
    have a0 := hsInner_adjoint G₁ G₂ (matMul A Q M N N) (matMul A Q M N N) M N hG₁sym hG₁nz hG₂sym hG₂nz
    have a1 : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ (matMul A Q M N N) M N)
        (matMul Q (rectMetricAdjoint G₁ G₂ A M N) N N M) N M :=
      matEq_trans (rectMetricAdjoint_mul G₁ G₂ G₂ A Q M N N hG₂nz)
        (matMul_congr_left (rectMetricAdjoint G₁ G₂ A M N) N N M hQAdj)
    exact a0.eqTrans (hsNormSq_congr_matEq a1)
  have hPyth := hsNormSq_left_pythagoras G₂ G₁ R (rectMetricAdjoint G₁ G₂ A M N) N M hR
  exact rationalEq_trans (rationalEq_of_eq hAdjA)
    (rationalEq_trans hPyth (rationalEq_of_eq (add_congr eAR.eqSymm eAQ.eqSymm)))

theorem hsNormSq_right_projector_le (G₁ G₂ R A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ N)
    (hR : Γ ⊢[PRAAx] orthProjector G₂ R N) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G₁ G₂ (matMul A R M N N) M N) (hsNormSq G₁ G₂ A M N) := by
  have hG₁nz := symmetric_positive_nonzero G₁ M hG₁sym hG₁pos
  have hG₂nz := symmetric_positive_nonzero G₂ N hG₂sym hG₂pos
  let Q := matSub (identityMat N) R N N
  have hQnn : Γ ⊢[PRAAx] rationalLE scalarZero (hsNormSq G₁ G₂ (matMul A Q M N N) M N) :=
    hsNormSq_nonneg G₁ G₂ (matMul A Q M N N) M N hG₁sym hG₁pos hG₂sym hG₂pos
  have hLe : Γ ⊢[PRAAx] rationalLE (add (hsNormSq G₁ G₂ (matMul A R M N N) M N) scalarZero)
      (add (hsNormSq G₁ G₂ (matMul A R M N N) M N) (hsNormSq G₁ G₂ (matMul A Q M N N) M N)) :=
    add_monotone _ _ scalarZero _ (reflexive _) hQnn
  have hP0 : Γ ⊢[PRAAx] rationalEq (add (hsNormSq G₁ G₂ (matMul A R M N N) M N) scalarZero)
      (hsNormSq G₁ G₂ (matMul A R M N N) M N) :=
    rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)
  exact rationalLE_of_rationalEq hP0
    (rationalEq_symm (hsNormSq_right_pythagoras G₁ G₂ R A M N hG₁sym hG₁nz hG₂sym hG₂nz hR)) hLe

/-! ## Section 2: `G`-Self-Adjoint Algebra, Trace Cauchy–Schwarz & Compression -/

theorem selfAdjoint_congr_matEq {G A A' m : PTm n}
    (h : Γ ⊢[PRAAx] matEq A A' m m) (hA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint G A' m :=
  matEq_trans (matMul_congr_right G m m m (matEq_symm h))
    (matEq_trans hA (matMul_congr_left G m m m (transpose_congr_matEq h)))

theorem selfAdjoint_zero (G m : PTm n) : Γ ⊢[PRAAx] selfAdjoint G (zeroMat m m) m :=
  matEq_trans (matMul_zero_right m m m G)
    (matEq_symm (matEq_trans (matMul_congr_left G m m m (transpose_zeroMat m m)) (matMul_zero_left m m m G)))

theorem selfAdjoint_id (G m : PTm n) : Γ ⊢[PRAAx] selfAdjoint G (identityMat m) m :=
  matEq_trans (matMul_id_right G m m)
    (matEq_symm (matEq_trans (matMul_congr_left G m m m (transpose_identityMat m)) (matMul_id_left G m m)))

theorem selfAdjoint_add {G A B m : PTm n}
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m) (hB : Γ ⊢[PRAAx] selfAdjoint G B m) :
    Γ ⊢[PRAAx] selfAdjoint G (matAdd A B m m) m := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_add_right G A B m m m
  have p2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq hA hB
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matEq_trans
    (matMul_congr_left G m m m (transpose_matAdd A B m m))
    (matMul_add_left (transpose A m m) (transpose B m m) G m m m))
  exact matEq_trans p1 (matEq_trans p2 p3)

theorem selfAdjoint_neg {G A m : PTm n} (hA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint G (matNeg A m m) m := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_neg_right G A m m m
  have p2 : Γ ⊢[PRAAx] _ := matNeg_congr_matEq hA
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matEq_trans
    (matMul_congr_left G m m m (transpose_matNeg A m m))
    (matMul_neg_left (transpose A m m) G m m m))
  exact matEq_trans p1 (matEq_trans p2 p3)

theorem selfAdjoint_sub {G A B m : PTm n}
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m) (hB : Γ ⊢[PRAAx] selfAdjoint G B m) :
    Γ ⊢[PRAAx] selfAdjoint G (matSub A B m m) m :=
  selfAdjoint_add hA (selfAdjoint_neg hB)

theorem selfAdjoint_scale {G s A m : PTm n} (hA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint G (scaleMat s A m m) m := by
  have p1 : Γ ⊢[PRAAx] _ := scaleMat_mul_left s G A m m m
  have p2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl s) hA
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matEq_trans
    (matMul_congr_left G m m m (transpose_scaleMat s A m m))
    (scaleMat_mul_right s (transpose A m m) G m m m))
  exact matEq_trans p1 (matEq_trans p2 p3)

theorem selfAdjoint_sq {G A m : PTm n} (hA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint G (matMul A A m m m) m := by
  have s1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc G A A m m m m)
  have s2 : Γ ⊢[PRAAx] _ := matMul_congr_left A m m m hA
  have s3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose A m m) G A m m m m
  have s4 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose A m m) m m m hA
  have s5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose A m m) (transpose A m m) G m m m m)
  have s6 : Γ ⊢[PRAAx] _ := matMul_congr_left G m m m (matEq_symm (transpose_matMul A A m m m))
  exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 (matEq_trans s5 s6))))

theorem selfAdjoint_sandwich {G A P m : PTm n}
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m) (hP : Γ ⊢[PRAAx] selfAdjoint G P m) :
    Γ ⊢[PRAAx] selfAdjoint G (matMul (matMul P A m m m) P m m m) m := by
  have s1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc G (matMul P A m m m) P m m m m)
  have s2 : Γ ⊢[PRAAx] _ := matMul_congr_left P m m m (matEq_symm (matMul_assoc G P A m m m m))
  have s3 : Γ ⊢[PRAAx] _ := matMul_congr_left P m m m (matMul_congr_left A m m m hP)
  have s4 : Γ ⊢[PRAAx] _ := matMul_congr_left P m m m (matMul_assoc (transpose P m m) G A m m m m)
  have s5 : Γ ⊢[PRAAx] _ := matMul_congr_left P m m m (matMul_congr_right (transpose P m m) m m m hA)
  have s6 : Γ ⊢[PRAAx] _ := matMul_congr_left P m m m (matEq_symm (matMul_assoc (transpose P m m) (transpose A m m) G m m m m))
  have s7 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul (transpose P m m) (transpose A m m) m m m) G P m m m m
  have s8 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul (transpose P m m) (transpose A m m) m m m) m m m hP
  have s9 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul (transpose P m m) (transpose A m m) m m m) (transpose P m m) G m m m m)
  have sT : Γ ⊢[PRAAx] matEq (transpose (matMul (matMul P A m m m) P m m m) m m)
      (matMul (transpose P m m) (matMul (transpose A m m) (transpose P m m) m m m) m m m) m m :=
    matEq_trans (transpose_matMul (matMul P A m m m) P m m m)
      (matMul_congr_right (transpose P m m) m m m (transpose_matMul P A m m m))
  have s10 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul (transpose P m m) (transpose A m m) m m m) (transpose P m m) m m m) G m m m)
      (matMul (transpose (matMul (matMul P A m m m) P m m m) m m) G m m m) m m :=
    matMul_congr_left G m m m
      (matEq_trans (matMul_assoc (transpose P m m) (transpose A m m) (transpose P m m) m m m m)
        (matEq_symm sT))
  exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
    (matEq_trans s5 (matEq_trans s6 (matEq_trans s7 (matEq_trans s8 (matEq_trans s9 s10))))))))

theorem selfAdjoint_mul_adjoint_left (G₁ G₂ A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] selfAdjoint G₂ (matMul (rectMetricAdjoint G₁ G₂ A M N) A N M N) N := by
  let G₂inv := ratInv G₂ N
  have hG₁T : Γ ⊢[PRAAx] matEq (transpose G₁ M M) G₁ M M := symmetric_to_matEq_transpose hG₁sym
  have hG₂invSym : Γ ⊢[PRAAx] matEq (transpose G₂inv N N) G₂inv N N :=
    symmetric_to_matEq_transpose (ratInv_symmetric G₂ N hG₂sym hG₂nz)
  have hG₂R := ratInv_mul_right G₂ N hG₂nz
  have hG₂L := ratInv_mul_left G₂ N hG₂nz
  have hL : Γ ⊢[PRAAx] matEq (matMul G₂ (matMul (rectMetricAdjoint G₁ G₂ A M N) A N M N) N N N)
      (matMul (matMul (transpose A M N) G₁ N M M) A N M N) N N := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc G₂ (rectMetricAdjoint G₁ G₂ A M N) A N N M N)
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left A N M N
      (matEq_symm (matMul_assoc G₂ (matMul G₂inv (transpose A M N) N N M) G₁ N N M M))
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_left A N M N
      (matMul_congr_left G₁ N M M
        (matEq_trans (matEq_symm (matMul_assoc G₂ G₂inv (transpose A M N) N N N M))
          (matEq_trans (matMul_congr_left (transpose A M N) N N M hG₂R) (matMul_id_left _ N M))))
    exact matEq_trans p1 (matEq_trans p2 p3)
  have hR : Γ ⊢[PRAAx] matEq
      (matMul (transpose (matMul (rectMetricAdjoint G₁ G₂ A M N) A N M N) N N) G₂ N N N)
      (matMul (matMul (transpose A M N) G₁ N M M) A N M N) N N := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_matMul (rectMetricAdjoint G₁ G₂ A M N) A N M N
    have t2 : Γ ⊢[PRAAx] _ := transpose_matMul (matMul G₂inv (transpose A M N) N N M) G₁ N M M
    have t3 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul G₂inv (transpose A M N) N N M)
      (matMul_congr_matEq (transpose_transpose A M N) hG₂invSym)
    have t4 : Γ ⊢[PRAAx] _ := matEq_trans t1
      (matMul_congr_right (transpose A M N) N M N (matEq_trans t2 (matMul_congr_matEq hG₁T t3)))
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left G₂ N N N t4
    have q2 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose A M N)
      (matMul G₁ (matMul A G₂inv M N N) M M N) G₂ N M N N
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose A M N) N M N
      (matEq_trans (matMul_assoc G₁ (matMul A G₂inv M N N) G₂ M M N N)
        (matMul_congr_right G₁ M M N
          (matEq_trans (matMul_assoc A G₂inv G₂ M N N N)
            (matEq_trans (matMul_congr_right A M N N hG₂L) (matMul_id_right A M N)))))
    have q4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose A M N) G₁ A N M M N)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
  exact matEq_trans hL (matEq_symm hR)

theorem orthProjector_complement {G P m : PTm n}
    (hP : Γ ⊢[PRAAx] orthProjector G P m) :
    Γ ⊢[PRAAx] orthProjector G (matSub (identityMat m) P m m) m := by
  let Q := matSub (identityMat m) P m m
  have hP2 := hP.andE₁
  have hPSA := hP.andE₂
  have hQP0 : Γ ⊢[PRAAx] matEq (matMul Q P m m m) (zeroMat m m) m m :=
    matEq_trans (matMul_sub_left (identityMat m) P P m m m)
      (matEq_trans (matSub_congr_matEq (matMul_id_left P m m) hP2) (matSub_self P m m))
  have hQ2 : Γ ⊢[PRAAx] matEq (matMul Q Q m m m) Q m m :=
    matEq_trans (matMul_sub_right Q (identityMat m) P m m m)
      (matEq_trans (matSub_congr_matEq (matMul_id_right Q m m) hQP0) (matSub_zero_right Q m m))
  have hQSA : Γ ⊢[PRAAx] selfAdjoint G Q m :=
    selfAdjoint_sub (selfAdjoint_id G m) hPSA
  exact .andI hQ2 hQSA

theorem orthProjector_metricProjector (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] orthProjector G (metricProjector G V m r) m :=
  .andI (metricProjector_idempotent G V m r hGramNZ)
    (metricProjector_self_adjoint G V m r hGsym hGramNZ)

theorem matTrace_selfAdjoint_sq_eq_hsNormSq (G A m : PTm n)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hSA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] matTrace (matMul A A m m m) m ≐ hsNormSq G G A m m := by
  have hAdj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G A m m) A m m :=
    matEq_trans (matEq_refl _ m m)
      (metricAdjoint_eq_of_self_adjoint G A m hGnz hSA)
  exact matTrace_congr_matEq (matMul_congr_left A m m m (matEq_symm hAdj))

theorem matTrace_linear_comb_sq (A B s t m : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul (matAdd (scaleMat s A m m) (scaleMat t B m m) m m)
                        (matAdd (scaleMat s A m m) (scaleMat t B m m) m m) m m m) m)
      (add (multiply (multiply s s) (matTrace (matMul A A m m m) m))
        (add (multiply (multiply (natCode two) (multiply s t)) (matTrace (matMul A B m m m) m))
          (multiply (multiply t t) (matTrace (matMul B B m m m) m)))) := by
  let S := scaleMat s A m m
  let T := scaleMat t B m m
  have hExpand : Γ ⊢[PRAAx] matTrace (matMul (matAdd S T m m) (matAdd S T m m) m m m) m ≐
      add (add (matTrace (matMul S S m m m) m) (matTrace (matMul S T m m m) m))
        (add (matTrace (matMul T S m m m) m) (matTrace (matMul T T m m m) m)) := by
    have m1 : Γ ⊢[PRAAx] matEq (matMul (matAdd S T m m) (matAdd S T m m) m m m)
        (matAdd (matAdd (matMul S S m m m) (matMul S T m m m) m m)
          (matAdd (matMul T S m m m) (matMul T T m m m) m m) m m) m m :=
      matEq_trans (matMul_add_left S T (matAdd S T m m) m m m)
        (matAdd_congr_matEq (matMul_add_right S S T m m m) (matMul_add_right T S T m m m))
    exact (matTrace_congr_matEq m1).eqTrans
      ((matTrace_add _ _ m).eqTrans (add_congr (matTrace_add _ _ m) (matTrace_add _ _ m)))
  have eSS : Γ ⊢[PRAAx] rationalEq (matTrace (matMul S S m m m) m)
      (multiply (multiply s s) (matTrace (matMul A A m m m) m)) := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_right s A S m m m)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) (scaleMat_mul_left s A A m m m))
        (scaleMat_scaleMat s s (matMul A A m m m) m m))
    exact rationalEq_of_eq ((matTrace_congr_matEq p1).eqTrans (matTrace_scale _ _ m))
  have eTT : Γ ⊢[PRAAx] rationalEq (matTrace (matMul T T m m m) m)
      (multiply (multiply t t) (matTrace (matMul B B m m m) m)) := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_right t B T m m m)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl t) (scaleMat_mul_left t B B m m m))
        (scaleMat_scaleMat t t (matMul B B m m m) m m))
    exact rationalEq_of_eq ((matTrace_congr_matEq p1).eqTrans (matTrace_scale _ _ m))
  have eST : Γ ⊢[PRAAx] rationalEq (matTrace (matMul S T m m m) m)
      (multiply (multiply s t) (matTrace (matMul A B m m m) m)) := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_right s A T m m m)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) (scaleMat_mul_left t A B m m m))
        (scaleMat_scaleMat s t (matMul A B m m m) m m))
    exact rationalEq_of_eq ((matTrace_congr_matEq p1).eqTrans (matTrace_scale _ _ m))
  have eTS : Γ ⊢[PRAAx] rationalEq (matTrace (matMul T S m m m) m)
      (multiply (multiply s t) (matTrace (matMul A B m m m) m)) := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_right t B S m m m)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl t) (scaleMat_mul_left s B A m m m))
        (scaleMat_scaleMat t s (matMul B A m m m) m m))
    have tr1 : Γ ⊢[PRAAx] matTrace (scaleMat (multiply t s) (matMul B A m m m) m m) m ≐
        multiply (multiply t s) (matTrace (matMul B A m m m) m) := matTrace_scale _ _ m
    have tr2 : Γ ⊢[PRAAx] multiply (multiply t s) (matTrace (matMul B A m m m) m) ≐
        multiply (multiply s t) (matTrace (matMul A B m m m) m) :=
      multiply_congr (multiply_commutative t s) (matTrace_mul_cyclic B A m m)
    exact rationalEq_of_eq (((matTrace_congr_matEq p1).eqTrans tr1).eqTrans tr2)
  have hRegroup : Γ ⊢[PRAAx] rationalEq
      (add (add (multiply (multiply s s) (matTrace (matMul A A m m m) m))
                (multiply (multiply s t) (matTrace (matMul A B m m m) m)))
           (add (multiply (multiply s t) (matTrace (matMul A B m m m) m))
                (multiply (multiply t t) (matTrace (matMul B B m m m) m))))
      (add (multiply (multiply s s) (matTrace (matMul A A m m m) m))
        (add (multiply (multiply (natCode two) (multiply s t)) (matTrace (matMul A B m m m) m))
          (multiply (multiply t t) (matTrace (matMul B B m m m) m)))) := by
    have r1 : Γ ⊢[PRAAx] _ := regroup_quad_sum
      (multiply (multiply s s) (matTrace (matMul A A m m m) m))
      (multiply (multiply s t) (matTrace (matMul A B m m m) m))
      (multiply (multiply t t) (matTrace (matMul B B m m m) m))
    have r2 : Γ ⊢[PRAAx] multiply (natCode two) (multiply (multiply s t) (matTrace (matMul A B m m m) m)) ≐
        multiply (multiply (natCode two) (multiply s t)) (matTrace (matMul A B m m m) m) :=
      (multiply_associative (natCode two) (multiply s t) (matTrace (matMul A B m m m) m)).eqSymm
    exact rationalEq_of_eq (r1.eqTrans (add_congr (.eqRefl _) (add_congr r2 (.eqRefl _))))
  exact rationalEq_trans (rationalEq_of_eq hExpand)
    (rationalEq_trans (rationalEq_add_congr (rationalEq_add_congr eSS eST) (rationalEq_add_congr eTS eTT))
      hRegroup)

theorem matTrace_linear_sub_sq (A B s t m : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul (matSub (scaleMat s A m m) (scaleMat t B m m) m m)
                        (matSub (scaleMat s A m m) (scaleMat t B m m) m m) m m m) m)
      (add (multiply (multiply s s) (matTrace (matMul A A m m m) m))
        (add (negative (multiply (multiply (natCode two) (multiply s t)) (matTrace (matMul A B m m m) m)))
          (multiply (multiply t t) (matTrace (matMul B B m m m) m)))) := by
  have hNegScale : Γ ⊢[PRAAx] matEq (matNeg (scaleMat t B m m) m m) (scaleMat (negative t) B m m) m m := by
    have p1 : Γ ⊢[PRAAx] _ := matNeg_eq_scaleMat (scaleMat t B m m) m m
    have p2 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat (negative scalarOne) t B m m
    have p3 : Γ ⊢[PRAAx] multiply (negative scalarOne) t ≐ negative (recode t) :=
      (multiply_commutative (negative scalarOne) t).eqTrans
        ((multiply_negative t scalarOne).eqTrans (negative_congr (multiply_one_right t)))
    have p4 : Γ ⊢[PRAAx] rationalEq (negative (recode t)) (negative t) :=
      rationalEq_negative_congr (rationalEq_recode t)
    exact matEq_trans p1 (matEq_trans p2
      (scaleMat_congr_matEq (rationalEq_trans (rationalEq_of_eq p3) p4) (matEq_refl B m m)))
  have hMat : Γ ⊢[PRAAx] matEq
      (matSub (scaleMat s A m m) (scaleMat t B m m) m m)
      (matAdd (scaleMat s A m m) (scaleMat (negative t) B m m) m m) m m :=
    matAdd_congr_matEq (matEq_refl _ m m) hNegScale
  have h1 : Γ ⊢[PRAAx] matTrace (matMul (matSub (scaleMat s A m m) (scaleMat t B m m) m m)
      (matSub (scaleMat s A m m) (scaleMat t B m m) m m) m m m) m ≐
      matTrace (matMul (matAdd (scaleMat s A m m) (scaleMat (negative t) B m m) m m)
        (matAdd (scaleMat s A m m) (scaleMat (negative t) B m m) m m) m m m) m :=
    matTrace_congr_matEq (matMul_congr_matEq hMat hMat)
  have h2 : Γ ⊢[PRAAx] _ := matTrace_linear_comb_sq A B s (negative t) m
  have hR : Γ ⊢[PRAAx] rationalEq
      (add (multiply (multiply s s) (matTrace (matMul A A m m m) m))
        (add (multiply (multiply (natCode two) (multiply s (negative t))) (matTrace (matMul A B m m m) m))
          (multiply (multiply (negative t) (negative t)) (matTrace (matMul B B m m m) m))))
      (add (multiply (multiply s s) (matTrace (matMul A A m m m) m))
        (add (negative (multiply (multiply (natCode two) (multiply s t)) (matTrace (matMul A B m m m) m)))
          (multiply (multiply t t) (matTrace (matMul B B m m m) m)))) := by
    have e1 : Γ ⊢[PRAAx] multiply (multiply (natCode two) (multiply s (negative t)))
        (matTrace (matMul A B m m m) m) ≐
        negative (multiply (multiply (natCode two) (multiply s t)) (matTrace (matMul A B m m m) m)) := by
      have r1 : Γ ⊢[PRAAx] _ := represents_multiply (multiply (natCode two) (multiply s (negative t)))
        (matTrace (matMul A B m m m) m) _ _ _ _
        (represents_multiply (natCode two) (multiply s (negative t)) _ _ _ _
          (natCode_represents two)
          (represents_multiply s (negative t) _ _ _ _ (represents_self s) (negative_value t)))
        (represents_self _)
      have r2 : Γ ⊢[PRAAx] _ := represents_negative _ _ _
        (represents_multiply (multiply (natCode two) (multiply s t)) (matTrace (matMul A B m m m) m)
          _ _ _ _ (represents_multiply (natCode two) (multiply s t) _ _ _ _
            (natCode_represents two) (represents_multiply s t _ _ _ _ (represents_self s) (represents_self t)))
          (represents_self _))
      refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (negative_guard _) r1 r2
        (by ipra_pos with [denominator_positive (natCode two), denominator_positive s,
          denominator_positive t, denominator_positive (matTrace (matMul A B m m m) m)])
        (by ipra_pos with [denominator_positive (natCode two), denominator_positive s,
          denominator_positive t, denominator_positive (matTrace (matMul A B m m m) m)]) ?_
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      ring
    have e2 : Γ ⊢[PRAAx] multiply (negative t) (negative t) ≐ multiply t t := by
      have r1 : Γ ⊢[PRAAx] _ := represents_multiply (negative t) (negative t) _ _ _ _
        (negative_value t) (negative_value t)
      have r2 : Γ ⊢[PRAAx] _ := represents_multiply t t _ _ _ _ (represents_self t) (represents_self t)
      refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _) r1 r2
        (positive_product (denominator_positive t) (denominator_positive t))
        (positive_product (denominator_positive t) (denominator_positive t)) ?_
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      ring
    exact rationalEq_of_eq (add_congr (.eqRefl _) (add_congr e1 (multiply_congr e2 (.eqRefl _))))
  exact rationalEq_trans (rationalEq_of_eq h1) (rationalEq_trans h2 hR)

private theorem rationalEq_zero_of_num_eq {a : PTm n}
    (h : Γ ⊢[PRAAx] (numeratorOf a).neg ≐ (numeratorOf a).pos) :
    Γ ⊢[PRAAx] rationalEq a scalarZero := by
  have hz : Γ ⊢[PRAAx] ZT.eq (numeratorOf a * ZT.ofNat one)
      (ZT.ofNat zero * ZT.ofNat (denominatorOf a)) := by
    apply ZT.derive
    have he := natEq h
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, Q.mk_one, map_zero, map_one]
    simp only [ZT.toZ]
    rw [he]
    ring
  have h1 := order_of_representations a scalarZero (numeratorOf a) (ZT.ofNat zero)
    (denominatorOf a) one (represents_self a) (natCode_represents zero)
    (denominator_positive a) (le_refl one) (zle_of_toZ zero (by
      have he := ZT.toZ_eq hz
      simpa only [Q.mk_zero, map_zero, _root_.add_zero] using he))
  have h2 := order_of_representations scalarZero a (ZT.ofNat zero) (numeratorOf a)
    one (denominatorOf a) (natCode_represents zero) (represents_self a)
    (le_refl one) (denominator_positive a) (zle_of_toZ zero (by
      have he := (ZT.toZ_eq hz).symm
      simpa only [Q.mk_zero, map_zero, _root_.add_zero] using he))
  exact antisymm h1 h2

private theorem cauchy_schwarz_eval_id (qA qB pAB : PTm n) :
    Γ ⊢[PRAAx]
      add (multiply (multiply (negative pAB) (negative pAB)) qA)
        (add (multiply (multiply (natCode two) (multiply (negative pAB) qA)) pAB)
          (multiply (multiply qA qA) qB)) ≐
      multiply qA (add (multiply qA qB) (negative (multiply pAB pAB))) := by
  have r1 : Γ ⊢[PRAAx] _ := represents_add _ _ _ _ _ _
    (represents_multiply (multiply (negative pAB) (negative pAB)) qA _ _ _ _
      (represents_multiply (negative pAB) (negative pAB) _ _ _ _ (negative_value pAB) (negative_value pAB))
      (represents_self qA))
    (represents_add _ _ _ _ _ _
      (represents_multiply (multiply (natCode two) (multiply (negative pAB) qA)) pAB _ _ _ _
        (represents_multiply (natCode two) (multiply (negative pAB) qA) _ _ _ _ (natCode_represents two)
          (represents_multiply (negative pAB) qA _ _ _ _ (negative_value pAB) (represents_self qA)))
        (represents_self pAB))
      (represents_multiply (multiply qA qA) qB _ _ _ _
        (represents_multiply qA qA _ _ _ _ (represents_self qA) (represents_self qA))
        (represents_self qB)))
  have r2 : Γ ⊢[PRAAx] _ := represents_multiply qA (add (multiply qA qB) (negative (multiply pAB pAB))) _ _ _ _
    (represents_self qA)
    (represents_add _ _ _ _ _ _
      (represents_multiply qA qB _ _ _ _ (represents_self qA) (represents_self qB))
      (represents_negative (multiply pAB pAB) _ _
        (represents_multiply pAB pAB _ _ _ _ (represents_self pAB) (represents_self pAB))))
  refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (multiply_guard _ _) r1 r2
    (by ipra_pos with [denominator_positive pAB, denominator_positive qA, denominator_positive qB,
      denominator_positive (natCode two)])
    (by ipra_pos with [denominator_positive pAB, denominator_positive qA, denominator_positive qB]) ?_
  apply ZT.derive
  simp only [two, one, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul,
    Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
  ring

/-- **Root-free self-adjoint trace Cauchy–Schwarz inequality**:
for any `symmetric G m`, `positivePivots G m`, and `G`-self-adjoint `A, B`,
`(tr(A B))² ≤ tr(A²) · tr(B²)`. -/
theorem trace_self_adjoint_cauchy_schwarz (G A B m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hASA : Γ ⊢[PRAAx] selfAdjoint G A m) (hBSA : Γ ⊢[PRAAx] selfAdjoint G B m) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (matTrace (matMul A B m m m) m) (matTrace (matMul A B m m m) m))
      (multiply (matTrace (matMul A A m m m) m) (matTrace (matMul B B m m m) m)) := by
  let qA := matTrace (matMul A A m m m) m
  let qB := matTrace (matMul B B m m m) m
  let pAB := matTrace (matMul A B m m m) m
  have hqAnn : Γ ⊢[PRAAx] rationalLE scalarZero qA :=
    matTrace_self_adjoint_sq_nonneg G A m hGsym hGpos hASA
  have hqBnn : Γ ⊢[PRAAx] rationalLE scalarZero qB :=
    matTrace_self_adjoint_sq_nonneg G B m hGsym hGpos hBSA
  have hqANum := nonneg_num_of_rationalLE_zero hqAnn
  refine .orE (lt_or_eq_of_le hqANum) ?_ ?_
  · let Δ₁ := positive qA :: Γ
    have hqAPos : Δ₁ ⊢[PRAAx] positive qA := Prf.hyp0
    let M := matAdd (scaleMat (negative pAB) A m m) (scaleMat qA B m m) m m
    have hMSA : Δ₁ ⊢[PRAAx] selfAdjoint G M m :=
      selfAdjoint_add (selfAdjoint_scale hASA.wk) (selfAdjoint_scale hBSA.wk)
    have hSqNN : Δ₁ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul M M m m m) m) :=
      matTrace_self_adjoint_sq_nonneg G M m hGsym.wk hGpos.wk hMSA
    have hExp := matTrace_linear_comb_sq (Γ := Δ₁) A B (negative pAB) qA m
    have hId := cauchy_schwarz_eval_id (Γ := Δ₁) qA qB pAB
    have hProdNN : Δ₁ ⊢[PRAAx] rationalLE (multiply qA scalarZero)
        (multiply qA (add (multiply qA qB) (negative (multiply pAB pAB)))) :=
        rationalLE_of_rationalEq (rationalEq_of_eq (multiply_zero_right qA).eqSymm)
          (rationalEq_trans hExp (rationalEq_of_eq hId)) hSqNN
    have hDiffNN : Δ₁ ⊢[PRAAx] rationalLE scalarZero (add (multiply qA qB) (negative (multiply pAB pAB))) :=
      cancel_positive_rationalLE hqAPos hProdNN
    have hAdd : Δ₁ ⊢[PRAAx] rationalLE (add (multiply pAB pAB) scalarZero)
        (add (multiply pAB pAB) (add (multiply qA qB) (negative (multiply pAB pAB)))) :=
      add_monotone _ _ scalarZero _ (reflexive _) hDiffNN
    have hL : Δ₁ ⊢[PRAAx] rationalEq (add (multiply pAB pAB) scalarZero) (multiply pAB pAB) :=
      rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)
    have hR : Δ₁ ⊢[PRAAx] rationalEq
        (add (multiply pAB pAB) (add (multiply qA qB) (negative (multiply pAB pAB))))
        (multiply qA qB) := by
      have c1 : Δ₁ ⊢[PRAAx]
          add (multiply pAB pAB) (add (multiply qA qB) (negative (multiply pAB pAB))) ≐
          add (multiply qA qB) (add (multiply pAB pAB) (negative (multiply pAB pAB))) := by
        let x := multiply pAB pAB
        let y := multiply qA qB
        let z := negative (multiply pAB pAB)
        have r1 : Δ₁ ⊢[PRAAx] _ := represents_add x (add y z) _ _ _ _ (represents_self x)
          (represents_add y z _ _ _ _ (represents_self y) (represents_self z))
        have r2 : Δ₁ ⊢[PRAAx] _ := represents_add y (add x z) _ _ _ _ (represents_self y)
          (represents_add x z _ _ _ _ (represents_self x) (represents_self z))
        refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (add_guard _ _) r1 r2
          (by ipra_pos with [denominator_positive x, denominator_positive y, denominator_positive z])
          (by ipra_pos with [denominator_positive x, denominator_positive y, denominator_positive z]) ?_
        apply ZT.derive
        simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
        ring
      have c2 : Δ₁ ⊢[PRAAx] add (multiply pAB pAB) (negative (multiply pAB pAB)) ≐ scalarZero :=
        subtract_self (multiply pAB pAB)
      exact rationalEq_trans (rationalEq_of_eq (c1.eqTrans (add_congr (.eqRefl _) c2) |>.eqTrans (add_zero_right _)))
        (rationalEq_recode _)
    exact rationalLE_of_rationalEq hL hR hAdd
  · let Δ₀ := ((numeratorOf qA).neg ≐ (numeratorOf qA).pos) :: Γ
    have hqA0 : Δ₀ ⊢[PRAAx] rationalEq qA scalarZero := rationalEq_zero_of_num_eq Prf.hyp0
    refine .orE (zero_or_nonzero (Γ := Δ₀) pAB) ?_ ?_
    · let Δ₀₀ := rationalEq pAB scalarZero :: Δ₀
      have hp0 : Δ₀₀ ⊢[PRAAx] rationalEq pAB scalarZero := Prf.hyp0
      have hL : Δ₀₀ ⊢[PRAAx] rationalEq (multiply pAB pAB) scalarZero :=
        rationalEq_trans (rationalEq_multiply_congr hp0 hp0) (rationalEq_of_eq (multiply_zero_left scalarZero))
      have hR : Δ₀₀ ⊢[PRAAx] rationalEq (multiply qA qB) scalarZero :=
        rationalEq_trans (rationalEq_multiply_congr hqA0.wk (rationalEq_refl qB))
          (rationalEq_of_eq (multiply_zero_left qB))
      exact rationalLE_of_rationalEq (rationalEq_symm hL) (rationalEq_symm hR) (reflexive scalarZero)
    · let Δ₀₁ := nonzero pAB :: Δ₀
      have hpNZ : Δ₀₁ ⊢[PRAAx] nonzero pAB := Prf.hyp0
      have hTwoNZ : Δ₀₁ ⊢[PRAAx] nonzero (multiply (natCode two) pAB) := by
        have h2nz : Δ₀₁ ⊢[PRAAx] nonzero (natCode two) := positive_nonzero scalar_two_positive
        exact (RationalLocalSmith.nonzero_multiply_iff (natCode two) pAB).iffMpr (.andI h2nz hpNZ)
      let den := multiply (natCode two) pAB
      let s := divide (negative (add qB scalarOne)) den
      let M := matAdd (scaleMat s A m m) (scaleMat scalarOne B m m) m m
      have hMSA : Δ₀₁ ⊢[PRAAx] selfAdjoint G M m :=
        selfAdjoint_add (selfAdjoint_scale hASA.wk.wk) (selfAdjoint_scale hBSA.wk.wk)
      have hSqNN : Δ₀₁ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul M M m m m) m) :=
        matTrace_self_adjoint_sq_nonneg G M m hGsym.wk.wk hGpos.wk.wk hMSA
      have hExp : Δ₀₁ ⊢[PRAAx] _ := matTrace_linear_comb_sq A B s scalarOne m
      have hT1 : Δ₀₁ ⊢[PRAAx] rationalEq (multiply (multiply s s) qA) scalarZero :=
        rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hqA0.wk)
          (rationalEq_of_eq (multiply_zero_right _))
      have hT2 : Δ₀₁ ⊢[PRAAx] rationalEq
          (multiply (multiply (natCode two) (multiply s scalarOne)) pAB)
          (negative (add qB scalarOne)) := by
        have p1 : Δ₀₁ ⊢[PRAAx] multiply (multiply (natCode two) (multiply s scalarOne)) pAB ≐
            multiply s den := mul_two_s_one_p s pAB
        have p2 : Δ₀₁ ⊢[PRAAx] multiply s den ≐ recode (negative (add qB scalarOne)) :=
          multiply_divide_cancel (negative (add qB scalarOne)) den hTwoNZ
        exact rationalEq_trans (rationalEq_of_eq (p1.eqTrans p2)) (rationalEq_recode _)
      have hOneSq : Δ₀₁ ⊢[PRAAx] rationalEq (multiply scalarOne scalarOne) scalarOne :=
        rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne)
      have hT3 : Δ₀₁ ⊢[PRAAx] rationalEq (multiply (multiply scalarOne scalarOne) qB) qB :=
        rationalEq_trans (rationalEq_multiply_congr hOneSq (rationalEq_refl qB))
          (rationalEq_trans (rationalEq_of_eq (multiply_one_left qB)) (rationalEq_recode qB))
      have hComb : Δ₀₁ ⊢[PRAAx] rationalEq (matTrace (matMul M M m m m) m)
          (add scalarZero (add (negative (add qB scalarOne)) qB)) :=
        rationalEq_trans hExp
          (rationalEq_add_congr hT1 (rationalEq_add_congr hT2 hT3))
      have hSimp : Δ₀₁ ⊢[PRAAx] rationalEq
          (add scalarZero (add (negative (add qB scalarOne)) qB)) (negative scalarOne) :=
        rationalEq_trans
          (rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _))
          (add_neg_add_left qB scalarOne)
      have hNegOneNN : Δ₀₁ ⊢[PRAAx] rationalLE scalarZero (negative scalarOne) :=
        rationalLE_of_rationalEq_right (rationalEq_trans hComb hSimp) hSqNN
      have hAddOne : Δ₀₁ ⊢[PRAAx] rationalLE (add scalarOne scalarZero) (add scalarOne (negative scalarOne)) :=
        add_monotone scalarOne scalarOne scalarZero (negative scalarOne) (reflexive scalarOne) hNegOneNN
      have hOneLeZero : Δ₀₁ ⊢[PRAAx] rationalLE scalarOne scalarZero :=
        rationalLE_of_rationalEq
          (rationalEq_trans (rationalEq_of_eq (add_zero_right scalarOne)) (rationalEq_recode scalarOne))
          (rationalEq_of_eq (subtract_self scalarOne)) hAddOne
      have hZeroLeOne : Δ₀₁ ⊢[PRAAx] rationalLE scalarZero scalarOne :=
        positive_nonneg scalar_one_positive
      have hOneEqZero : Δ₀₁ ⊢[PRAAx] rationalEq scalarOne scalarZero := antisymm hOneLeZero hZeroLeOne
      exact not_nonzero_of_rationalEq_zero hOneEqZero scalar_one_nonzero

/-! ## Section 2b: Compression Monotonicity & Quadratic Projector Majorants -/

theorem trace_sq_compression_le (G P A m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hA : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul (matMul (matMul P A m m m) P m m m)
                        (matMul (matMul P A m m m) P m m m) m m m) m)
      (matTrace (matMul A A m m m) m) := by
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hPAP_SA : Γ ⊢[PRAAx] selfAdjoint G (matMul (matMul P A m m m) P m m m) m :=
    selfAdjoint_sandwich hA hP.andE₂
  have eL : Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul (matMul (matMul P A m m m) P m m m)
                        (matMul (matMul P A m m m) P m m m) m m m) m)
      (hsNormSq G G (matMul P (matMul A P m m m) m m m) m m) :=
    rationalEq_of_eq
      ((matTrace_selfAdjoint_sq_eq_hsNormSq G (matMul (matMul P A m m m) P m m m) m hGnz hPAP_SA).eqTrans
        (hsNormSq_congr_matEq (matMul_assoc P A P m m m m)))
  have hLeft := hsNormSq_left_projector_le G G P (matMul A P m m m) m m hGsym hGpos hGsym hGpos hP
  have hRight := hsNormSq_right_projector_le G G P A m m hGsym hGpos hGsym hGpos hP
  have eR : Γ ⊢[PRAAx] rationalEq (hsNormSq G G A m m) (matTrace (matMul A A m m m) m) :=
    rationalEq_of_eq (matTrace_selfAdjoint_sq_eq_hsNormSq G A m hGnz hA).eqSymm
  exact rationalLE_of_rationalEq (rationalEq_symm eL) eR (transitive hLeft hRight)

theorem trace_adjoint_mul_sq_nonneg (G₁ G₂ R X M m : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hX : Γ ⊢[PRAAx] selfAdjoint G₂ X m) :
    Γ ⊢[PRAAx] rationalLE scalarZero
      (matTrace (matMul (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m)
                        (matMul X X m m m) m m m) m) := by
  have hG₂nz := symmetric_positive_nonzero G₂ m hG₂sym hG₂pos
  have hXadj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₂ G₂ X m m) X m m :=
    RationalMatrixTraceAndProjectors.metricAdjoint_eq_of_self_adjoint G₂ X m hG₂nz hX
  have hRXadj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ (matMul R X M m m) M m)
      (matMul X (rectMetricAdjoint G₁ G₂ R M m) m m M) m M :=
    matEq_trans (rectMetricAdjoint_mul G₁ G₂ G₂ R X M m m hG₂nz)
      (matMul_congr_left (rectMetricAdjoint G₁ G₂ R M m) m m M hXadj)
  have hNorm : Γ ⊢[PRAAx] hsNormSq G₁ G₂ (matMul R X M m m) M m ≐
      matTrace (matMul (matMul X (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) m m m) X m m m) m := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul R X M m m) m M m hRXadj
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc X (rectMetricAdjoint G₁ G₂ R M m) (matMul R X M m m) m m M m
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right X m m m
      (matEq_symm (matMul_assoc (rectMetricAdjoint G₁ G₂ R M m) R X m M m m))
    have p4 : Γ ⊢[PRAAx] _ := matEq_symm
      (matMul_assoc X (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) X m m m m)
    exact matTrace_congr_matEq (matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4)))
  have hEq : Γ ⊢[PRAAx] hsNormSq G₁ G₂ (matMul R X M m m) M m ≐
      matTrace (matMul (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) (matMul X X m m m) m m m) m := by
    have pCyc : Γ ⊢[PRAAx]
        matTrace (matMul (matMul X (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) m m m) X m m m) m ≐
        matTrace (matMul X (matMul (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) X m m m) m m m) m :=
      matTrace_congr_matEq (matMul_assoc X (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) X m m m m)
    have pCyc2 : Γ ⊢[PRAAx]
        matTrace (matMul X (matMul (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) X m m m) m m m) m ≐
        matTrace (matMul (matMul (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) X m m m) X m m m) m :=
      matTrace_mul_cyclic X (matMul (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) X m m m) m m
    have pA : Γ ⊢[PRAAx] matEq
        (matMul (matMul (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) X m m m) X m m m)
        (matMul (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) (matMul X X m m m) m m m) m m :=
      matMul_assoc (matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m) X X m m m m
    exact hNorm.eqTrans (pCyc.eqTrans (pCyc2.eqTrans (matTrace_congr_matEq pA)))
  exact rationalLE_of_rationalEq_right (rationalEq_of_eq hEq)
    (hsNormSq_nonneg G₁ G₂ (matMul R X M m m) M m hG₁sym hG₁pos hG₂sym hG₂pos)

theorem trace_selfAdjoint_sq_mul_sq_nonneg (G B X m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hB : Γ ⊢[PRAAx] selfAdjoint G B m) (hX : Γ ⊢[PRAAx] selfAdjoint G X m) :
    Γ ⊢[PRAAx] rationalLE scalarZero
      (matTrace (matMul (matMul B B m m m) (matMul X X m m m) m m m) m) := by
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hBadj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G B m m) B m m :=
    RationalMatrixTraceAndProjectors.metricAdjoint_eq_of_self_adjoint G B m hGnz hB
  have hEq : Γ ⊢[PRAAx]
      matTrace (matMul (matMul (rectMetricAdjoint G G B m m) B m m m) (matMul X X m m m) m m m) m ≐
      matTrace (matMul (matMul B B m m m) (matMul X X m m m) m m m) m :=
    matTrace_congr_matEq (matMul_congr_left (matMul X X m m m) m m m
      (matMul_congr_left B m m m hBadj))
  exact rationalLE_of_rationalEq_right (rationalEq_of_eq hEq)
    (trace_adjoint_mul_sq_nonneg G G B X m m hGsym hGpos hGsym hGpos hX)

private theorem selfAdjoint_right_mul_projector_of_left (G Pi D m : PTm n)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hPi : Γ ⊢[PRAAx] orthProjector G Pi m) (hD : Γ ⊢[PRAAx] selfAdjoint G D m)
    (hPiD : Γ ⊢[PRAAx] matEq (matMul Pi D m m m) D m m) :
    Γ ⊢[PRAAx] matEq (matMul D Pi m m m) D m m := by
  have hGD : Γ ⊢[PRAAx] matEq (matMul G (matMul D Pi m m m) m m m) (matMul G D m m m) m m := by
    have s1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc G D Pi m m m m)
    have s2 : Γ ⊢[PRAAx] _ := matMul_congr_left Pi m m m hD
    have s3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose D m m) G Pi m m m m
    have s4 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose D m m) m m m hPi.andE₂
    have s5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose D m m) (transpose Pi m m) G m m m m)
    have s6 : Γ ⊢[PRAAx] _ := matMul_congr_left G m m m
      (matEq_trans (matEq_symm (transpose_matMul Pi D m m m)) (transpose_congr_matEq hPiD))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
      (matEq_trans s5 (matEq_trans s6 (matEq_symm hD))))))
  have hInv : Γ ⊢[PRAAx] matEq
      (matMul (ratInv G m) (matMul G (matMul D Pi m m m) m m m) m m m)
      (matMul (ratInv G m) (matMul G D m m m) m m m) m m :=
    matMul_congr_right (ratInv G m) m m m hGD
  have cancel_left : ∀ M : PTm n, Γ ⊢[PRAAx] matEq
      (matMul (ratInv G m) (matMul G M m m m) m m m) M m m := fun M =>
    matEq_trans (matEq_symm (matMul_assoc (ratInv G m) G M m m m m))
      (matEq_trans (matMul_congr_left M m m m (ratInv_mul_left G m hGnz)) (matMul_id_left M m m))
  exact matEq_trans (matEq_symm (cancel_left (matMul D Pi m m m)))
    (matEq_trans hInv (cancel_left D))

private theorem trace_quad_diff_eq (Q₀ Pi D m : PTm n)
    (hPi2 : Γ ⊢[PRAAx] matEq (matMul Pi Pi m m m) Pi m m)
    (hPiD : Γ ⊢[PRAAx] matEq (matMul Pi D m m m) D m m)
    (hDPi : Γ ⊢[PRAAx] matEq (matMul D Pi m m m) D m m) :
    let X := matSub Pi D m m
    let twoD_sub_D2 := matSub (scaleMat (natCode two) D m m) (matMul D D m m m) m m
    Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul Q₀ (matMul X X m m m) m m m) m)
      (add (matTrace (matMul Q₀ Pi m m m) m)
        (negative (matTrace (matMul Q₀ twoD_sub_D2 m m m) m))) := by
  intro X twoD_sub_D2
  have hX2 : Γ ⊢[PRAAx] matEq (matMul X X m m m)
      (matSub (matSub Pi D m m) (matSub D (matMul D D m m m) m m) m m) m m := by
    have s1 : Γ ⊢[PRAAx] _ := matMul_sub_left Pi D X m m m
    have sPi : Γ ⊢[PRAAx] matEq (matMul Pi X m m m) (matSub Pi D m m) m m :=
      matEq_trans (matMul_sub_right Pi Pi D m m m) (matSub_congr_matEq hPi2 hPiD)
    have sD : Γ ⊢[PRAAx] matEq (matMul D X m m m) (matSub D (matMul D D m m m) m m) m m :=
      matEq_trans (matMul_sub_right D Pi D m m m)
        (matSub_congr_matEq hDPi (matEq_refl (matMul D D m m m) m m))
    exact matEq_trans s1 (matSub_congr_matEq sPi sD)
  have hLHS : Γ ⊢[PRAAx] matTrace (matMul Q₀ (matMul X X m m m) m m m) m ≐
      add (add (matTrace (matMul Q₀ Pi m m m) m) (negative (matTrace (matMul Q₀ D m m m) m)))
        (negative (add (matTrace (matMul Q₀ D m m m) m)
          (negative (matTrace (matMul Q₀ (matMul D D m m m) m m m) m)))) := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right Q₀ m m m hX2)
      (matMul_sub_right Q₀ (matSub Pi D m m) (matSub D (matMul D D m m m) m m) m m m)
    have p2 : Γ ⊢[PRAAx] _ := matSub_congr_matEq
      (matMul_sub_right Q₀ Pi D m m m)
      (matMul_sub_right Q₀ D (matMul D D m m m) m m m)
    exact (matTrace_congr_matEq (matEq_trans p1 p2)).eqTrans
      ((matTrace_sub _ _ m).eqTrans (add_congr (matTrace_sub _ _ m) (negative_congr (matTrace_sub _ _ m))))
  have hRHS_tr : Γ ⊢[PRAAx] matTrace (matMul Q₀ twoD_sub_D2 m m m) m ≐
      add (multiply (natCode two) (matTrace (matMul Q₀ D m m m) m))
        (negative (matTrace (matMul Q₀ (matMul D D m m m) m m m) m)) := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_sub_right Q₀ (scaleMat (natCode two) D m m) (matMul D D m m m) m m m
    have q2 : Γ ⊢[PRAAx] _ := matSub_congr_matEq
      (scaleMat_mul_left (natCode two) Q₀ D m m m)
      (matEq_refl (matMul Q₀ (matMul D D m m m) m m m) m m)
    exact (matTrace_congr_matEq (matEq_trans q1 q2)).eqTrans
      ((matTrace_sub _ _ m).eqTrans (add_congr (matTrace_scale (natCode two) _ m) (.eqRefl _)))
  have hScalars : Γ ⊢[PRAAx]
      add (add (matTrace (matMul Q₀ Pi m m m) m) (negative (matTrace (matMul Q₀ D m m m) m)))
        (negative (add (matTrace (matMul Q₀ D m m m) m)
          (negative (matTrace (matMul Q₀ (matMul D D m m m) m m m) m)))) ≐
      add (matTrace (matMul Q₀ Pi m m m) m)
        (negative (add (multiply (natCode two) (matTrace (matMul Q₀ D m m m) m))
          (negative (matTrace (matMul Q₀ (matMul D D m m m) m m m) m)))) := by
    let tP := matTrace (matMul Q₀ Pi m m m) m
    let tD := matTrace (matMul Q₀ D m m m) m
    let tD2 := matTrace (matMul Q₀ (matMul D D m m m) m m m) m
    have r1 : Γ ⊢[PRAAx] _ := represents_add _ _ _ _ _ _
      (represents_add _ _ _ _ _ _ (represents_self tP) (negative_value tD))
      (represents_negative _ _ _ (represents_add _ _ _ _ _ _ (represents_self tD) (negative_value tD2)))
    have r2 : Γ ⊢[PRAAx] _ := represents_add _ _ _ _ _ _ (represents_self tP)
      (represents_negative _ _ _
        (represents_add _ _ _ _ _ _
          (represents_multiply (natCode two) tD _ _ _ _ (natCode_represents two) (represents_self tD))
          (negative_value tD2)))
    refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (add_guard _ _) r1 r2
      (by ipra_pos with [denominator_positive tP, denominator_positive tD, denominator_positive tD2])
      (by ipra_pos with [denominator_positive tP, denominator_positive tD, denominator_positive tD2,
        le_refl (one : PTm n)]) ?_
    apply ZT.derive
    simp only [two, one, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat,
      Q.mk_mul, map_mul, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    ring
  exact rationalEq_of_eq (hLHS.eqTrans (hScalars.eqTrans
    (add_congr (.eqRefl _) (negative_congr hRHS_tr.eqSymm))))

private theorem le_right_of_zero_le_sub_left {a b d : PTm n}
    (hd : Γ ⊢[PRAAx] rationalEq d (add a (negative b)))
    (h0 : Γ ⊢[PRAAx] rationalLE scalarZero d) :
    Γ ⊢[PRAAx] rationalLE b a := by
  have hDiff : Γ ⊢[PRAAx] rationalLE scalarZero (add a (negative b)) :=
    rationalLE_of_rationalEq_right hd h0
  have hAdd : Γ ⊢[PRAAx] rationalLE (add b scalarZero) (add b (add a (negative b))) :=
    add_monotone b b scalarZero (add a (negative b)) (reflexive b) hDiff
  have hL : Γ ⊢[PRAAx] rationalEq (add b scalarZero) b :=
    rationalEq_trans (rationalEq_of_eq (add_zero_right b)) (rationalEq_recode b)
  have hR : Γ ⊢[PRAAx] rationalEq (add b (add a (negative b))) a := by
    have r1 : Γ ⊢[PRAAx] _ := represents_add b (add a (negative b)) _ _ _ _
      (represents_self b) (represents_add a (negative b) _ _ _ _ (represents_self a) (negative_value b))
    have e1 : Γ ⊢[PRAAx] add b (add a (negative b)) ≐ recode a := by
      refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (recode_guard a)
        r1 (recode_value a)
        (by ipra_pos with [denominator_positive a, denominator_positive b])
        (denominator_positive a) ?_
      apply ZT.derive
      simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      ring
    exact rationalEq_trans (rationalEq_of_eq e1) (rationalEq_recode a)
  exact rationalLE_of_rationalEq hL hR hAdd

theorem trace_adjoint_mul_quad_le_projector (G₁ G₂ R Pi D M m : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hPi : Γ ⊢[PRAAx] orthProjector G₂ Pi m)
    (hD : Γ ⊢[PRAAx] selfAdjoint G₂ D m)
    (hPiD : Γ ⊢[PRAAx] matEq (matMul Pi D m m m) D m m) :
    let Q₀ := matMul (rectMetricAdjoint G₁ G₂ R M m) R m M m
    let twoD_sub_D2 := matSub (scaleMat (natCode two) D m m) (matMul D D m m m) m m
    Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul Q₀ twoD_sub_D2 m m m) m)
      (matTrace (matMul Q₀ Pi m m m) m) := by
  intro Q₀ twoD_sub_D2
  have hG₂nz := symmetric_positive_nonzero G₂ m hG₂sym hG₂pos
  have hDPi := selfAdjoint_right_mul_projector_of_left G₂ Pi D m hG₂nz hPi hD hPiD
  have hDiff := trace_quad_diff_eq Q₀ Pi D m hPi.andE₁ hPiD hDPi
  have hXSA : Γ ⊢[PRAAx] selfAdjoint G₂ (matSub Pi D m m) m :=
    selfAdjoint_sub hPi.andE₂ hD
  have hNN := trace_adjoint_mul_sq_nonneg G₁ G₂ R (matSub Pi D m m) M m hG₁sym hG₁pos hG₂sym hG₂pos hXSA
  exact le_right_of_zero_le_sub_left hDiff hNN

theorem trace_sq_quad_le_projector (G B Pi D m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hB : Γ ⊢[PRAAx] selfAdjoint G B m)
    (hPi : Γ ⊢[PRAAx] orthProjector G Pi m)
    (hD : Γ ⊢[PRAAx] selfAdjoint G D m)
    (hPiD : Γ ⊢[PRAAx] matEq (matMul Pi D m m m) D m m) :
    let B2 := matMul B B m m m
    let twoD_sub_D2 := matSub (scaleMat (natCode two) D m m) (matMul D D m m m) m m
    Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul B2 twoD_sub_D2 m m m) m)
      (matTrace (matMul B2 Pi m m m) m) := by
  intro B2 twoD_sub_D2
  have hGnz := symmetric_positive_nonzero G m hGsym hGpos
  have hDPi := selfAdjoint_right_mul_projector_of_left G Pi D m hGnz hPi hD hPiD
  have hDiff := trace_quad_diff_eq B2 Pi D m hPi.andE₁ hPiD hDPi
  have hXSA : Γ ⊢[PRAAx] selfAdjoint G (matSub Pi D m m) m :=
    selfAdjoint_sub hPi.andE₂ hD
  have hNN := trace_selfAdjoint_sq_mul_sq_nonneg G B (matSub Pi D m m) m hGsym hGpos hB hXSA
  exact le_right_of_zero_le_sub_left hDiff hNN

/-- **Quadratic projector majorant (`rh_global.tex` lines 102–109)**:
for any `G`-orthogonal projector `Q₀`, `G`-orthogonal projector `Pi`, and `G`-self-adjoint `D`
with `Pi D = D`, `tr(Q₀ (2 D - D²)) ≤ tr(Q₀ Pi)`. -/
theorem trace_quad_le_projector (G Q₀ Pi D m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hQ₀ : Γ ⊢[PRAAx] orthProjector G Q₀ m)
    (hPi : Γ ⊢[PRAAx] orthProjector G Pi m)
    (hD : Γ ⊢[PRAAx] selfAdjoint G D m)
    (hPiD : Γ ⊢[PRAAx] matEq (matMul Pi D m m m) D m m) :
    let twoD_sub_D2 := matSub (scaleMat (natCode two) D m m) (matMul D D m m m) m m
    Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul Q₀ twoD_sub_D2 m m m) m)
      (matTrace (matMul Q₀ Pi m m m) m) := by
  intro twoD_sub_D2
  have hSq := trace_sq_quad_le_projector G Q₀ Pi D m hGsym hGpos hQ₀.andE₂ hPi hD hPiD
  have eL : Γ ⊢[PRAAx] matTrace (matMul (matMul Q₀ Q₀ m m m) twoD_sub_D2 m m m) m ≐
      matTrace (matMul Q₀ twoD_sub_D2 m m m) m :=
    matTrace_congr_matEq (matMul_congr_left twoD_sub_D2 m m m hQ₀.andE₁)
  have eR : Γ ⊢[PRAAx] matTrace (matMul (matMul Q₀ Q₀ m m m) Pi m m m) m ≐
      matTrace (matMul Q₀ Pi m m m) m :=
    matTrace_congr_matEq (matMul_congr_left Pi m m m hQ₀.andE₁)
  exact rationalLE_of_rationalEq (rationalEq_of_eq eL) (rationalEq_of_eq eR) hSq

/-! ## Rational / ZT Bridges for Cleared Root-Free Inequalities -/

private theorem represents_scale_denom {x : PTm n} {u : ZT n} {D c : PTm n}
    (h : Γ ⊢[PRAAx] represents x u D) :
    Γ ⊢[PRAAx] represents x (u * ZT.ofNat c) (D * c) := by
  have he := ZT.toZ_eq h
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at he ⊢
  linear_combination Groth.ι (Q.mk Γ c) * he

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

private theorem zt_sq_le_sq_of_nonneg {u w : ZT n}
    (hu : Γ ⊢[PRAAx] zle (ZT.ofNat zero) u) (huw : Γ ⊢[PRAAx] zle u w) :
    Γ ⊢[PRAAx] zle (u * u) (w * w) := by
  have hw : Γ ⊢[PRAAx] zle (ZT.ofNat zero) w := by ipra_zle zsl hu + zsl huw
  refine zle_of_comb (zsl huw * (zsl hu + zsl hw)) ?_
    (nn_mul (nn_zsl huw) (nn_add (nn_zsl hu) (nn_zsl hw)))
  rw [zsl_def]; zsimp
  simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_zero, map_zero]
  ring

/-! ## Section 3: Matrix-Level Two-Scalar Orbit Step (`lm:th:rank`) -/

/-- Matrix-level variance identity: for any `P² = P` and `A P = A`,
`tr((A - η P)²) = tr(A²) - 2 η tr(A) + η² tr(P)`. -/
theorem trace_centered_sq_eq (A P η m : PTm n)
    (hP2 : Γ ⊢[PRAAx] matEq (matMul P P m m m) P m m)
    (hAP : Γ ⊢[PRAAx] matEq (matMul A P m m m) A m m) :
    Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul (matSub A (scaleMat η P m m) m m)
                        (matSub A (scaleMat η P m m) m m) m m m) m)
      (add (matTrace (matMul A A m m m) m)
        (add (negative (multiply (multiply (natCode two) η) (matTrace A m)))
          (multiply (multiply η η) (matTrace P m)))) := by
  have hSA : Γ ⊢[PRAAx] matEq
      (matSub A (scaleMat η P m m) m m)
      (matSub (scaleMat scalarOne A m m) (scaleMat η P m m) m m) m m :=
    matSub_congr_matEq (matEq_symm (scaleMat_one A m m)) (matEq_refl _ m m)
  have h1 : Γ ⊢[PRAAx] matTrace (matMul (matSub A (scaleMat η P m m) m m)
      (matSub A (scaleMat η P m m) m m) m m m) m ≐
      matTrace (matMul (matSub (scaleMat scalarOne A m m) (scaleMat η P m m) m m)
        (matSub (scaleMat scalarOne A m m) (scaleMat η P m m) m m) m m m) m :=
    matTrace_congr_matEq (matMul_congr_matEq hSA hSA)
  have h2 : Γ ⊢[PRAAx] _ := matTrace_linear_sub_sq A P scalarOne η m
  have hOneSq : Γ ⊢[PRAAx] rationalEq (multiply scalarOne scalarOne) scalarOne :=
    rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne)
  have hT1 : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply scalarOne scalarOne) (matTrace (matMul A A m m m) m))
      (matTrace (matMul A A m m m) m) :=
    rationalEq_trans (rationalEq_multiply_congr hOneSq (rationalEq_refl _))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))
  have hT2 : Γ ⊢[PRAAx] rationalEq
      (negative (multiply (multiply (natCode two) (multiply scalarOne η)) (matTrace (matMul A P m m m) m)))
      (negative (multiply (multiply (natCode two) η) (matTrace A m))) :=
    rationalEq_negative_congr
      (rationalEq_multiply_congr
        (rationalEq_multiply_congr (rationalEq_refl _)
          (rationalEq_trans (rationalEq_of_eq (multiply_one_left η)) (rationalEq_recode η)))
        (rationalEq_of_eq (matTrace_congr_matEq hAP)))
  have hT3 : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply η η) (matTrace (matMul P P m m m) m))
      (multiply (multiply η η) (matTrace P m)) :=
    rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq (matTrace_congr_matEq hP2))
  exact rationalEq_trans (rationalEq_of_eq h1)
    (rationalEq_trans h2 (rationalEq_add_congr hT1 (rationalEq_add_congr hT2 hT3)))

/-- **Matrix-level orbit Cauchy–Schwarz inequality**:
for `G`-self-adjoint `A, P`, `G`-orthogonal projector `D` with `P D = D`, and scalar `ρ`,
`(ρ tr(D) - tr(A D))² ≤ tr(D) · tr((A - ρ P)²)`. -/
theorem matrix_orbit_cauchy_schwarz (G A P D ρ m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m) (hP : Γ ⊢[PRAAx] selfAdjoint G P m)
    (hD : Γ ⊢[PRAAx] orthProjector G D m) (hPD : Γ ⊢[PRAAx] matEq (matMul P D m m m) D m m) :
    let X := matSub A (scaleMat ρ P m m) m m
    let diff := subtract (multiply ρ (matTrace D m)) (matTrace (matMul A D m m m) m)
    Γ ⊢[PRAAx] rationalLE
      (multiply diff diff)
      (multiply (matTrace D m) (matTrace (matMul X X m m m) m)) := by
  intro X diff
  have hXSA : Γ ⊢[PRAAx] selfAdjoint G X m := selfAdjoint_sub hA (selfAdjoint_scale hP)
  have hCS := trace_self_adjoint_cauchy_schwarz G X D m hGsym hGpos hXSA hD.andE₂
  have tr1 : Γ ⊢[PRAAx] matTrace (matMul X D m m m) m ≐
      add (matTrace (matMul A D m m m) m) (negative (multiply ρ (matTrace D m))) := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_sub_left A (scaleMat ρ P m m) D m m m)
      (matSub_congr_matEq (matEq_refl _ m m)
        (matEq_trans (scaleMat_mul_right ρ P D m m m) (scaleMat_congr_matEq (rationalEq_refl ρ) hPD)))
    exact (matTrace_congr_matEq p1).eqTrans ((matTrace_sub _ _ m).eqTrans
      (add_congr (.eqRefl _) (negative_congr (matTrace_scale ρ D m))))
  have hDiffSq : Γ ⊢[PRAAx] rationalEq (multiply diff diff)
      (multiply (matTrace (matMul X D m m m) m) (matTrace (matMul X D m m m) m)) := by
    let tAD := matTrace (matMul A D m m m) m
    let tRD := multiply ρ (matTrace D m)
    have hDiffSq_eq : Γ ⊢[PRAAx] multiply diff diff ≐
        multiply (add tAD (negative tRD)) (add tAD (negative tRD)) := by
      have rDiff : Γ ⊢[PRAAx] _ := represents_add tRD (negative tAD) _ _ _ _
        (represents_self tRD) (negative_value tAD)
      have rNeg : Γ ⊢[PRAAx] _ := represents_add tAD (negative tRD) _ _ _ _
        (represents_self tAD) (negative_value tRD)
      have r1 : Γ ⊢[PRAAx] _ := represents_multiply diff diff _ _ _ _ rDiff rDiff
      have r2 : Γ ⊢[PRAAx] _ := represents_multiply (add tAD (negative tRD)) (add tAD (negative tRD))
        _ _ _ _ rNeg rNeg
      refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _) r1 r2
        (by ipra_pos with [denominator_positive tRD, denominator_positive tAD])
        (by ipra_pos with [denominator_positive tRD, denominator_positive tAD]) ?_
      apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul]; ring
    exact rationalEq_of_eq (hDiffSq_eq.eqTrans (multiply_congr tr1.eqSymm tr1.eqSymm))
  have hD2 : Γ ⊢[PRAAx] rationalEq
      (multiply (matTrace (matMul X X m m m) m) (matTrace (matMul D D m m m) m))
      (multiply (matTrace D m) (matTrace (matMul X X m m m) m)) :=
    rationalEq_trans (rationalEq_of_eq (multiply_commutative _ _))
      (rationalEq_multiply_congr (rationalEq_of_eq (matTrace_congr_matEq hD.andE₁)) (rationalEq_refl _))
  exact rationalLE_of_rationalEq (rationalEq_symm hDiffSq) hD2 hCS

/-- **Matrix-level two-scalar orbit step (`lm:th:rank`)**:
from mean bound `a₁/b₁ ≤ ρ`, variance bound `(K + 1) Δ² ≤ v (ρ - a₁/b₁)²`, complement guard
`v ≤ (K + 1) l`, `tr(D) = l`, `tr((A - ρ P)²) ≤ Δ²`, and `tr(A D) ≤ T`, conclude
`a₁ · l · T_den ≤ b₁ · T_num` without square roots. -/
theorem matrix_orbit_step_gain
    (G A P D v K a₁ b₁ ρ_num ρ_den Δ2_num Δ2_den l T_num T_den m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m) (hP : Γ ⊢[PRAAx] orthProjector G P m)
    (hD : Γ ⊢[PRAAx] orthProjector G D m) (hPD : Γ ⊢[PRAAx] matEq (matMul P D m m m) D m m)
    (hb₁ : Γ ⊢[PRAAx] le one b₁) (hρd : Γ ⊢[PRAAx] le one ρ_den)
    (hΔd : Γ ⊢[PRAAx] le one Δ2_den) (hTd : Γ ⊢[PRAAx] le one T_den)
    (hab : Γ ⊢[PRAAx] le a₁ b₁)
    (hρ : Γ ⊢[PRAAx] le (a₁ * ρ_den) (b₁ * ρ_num))
    (hΔ : Γ ⊢[PRAAx] le ((K + one) * Δ2_num * (b₁ * ρ_den) * (b₁ * ρ_den))
      (v * monus (b₁ * ρ_num) (a₁ * ρ_den) * monus (b₁ * ρ_num) (a₁ * ρ_den) * Δ2_den))
    (hl : Γ ⊢[PRAAx] le v ((K + one) * l))
    (hTrD : Γ ⊢[PRAAx] rationalEq (matTrace D m) (natCode l))
    (hVar : Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul (matSub A (scaleMat (divide (natCode ρ_num) (natCode ρ_den)) P m m) m m)
                        (matSub A (scaleMat (divide (natCode ρ_num) (natCode ρ_den)) P m m) m m) m m m) m)
      (divide (natCode Δ2_num) (natCode Δ2_den)))
    (hT : Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul A D m m m) m)
      (divide (natCode T_num) (natCode T_den))) :
    Γ ⊢[PRAAx] le (a₁ * l * T_den) (b₁ * T_num) := by
  let ρ := divide (natCode ρ_num) (natCode ρ_den)
  let tAD := matTrace (matMul A D m m m) m
  let dAD := denominatorOf tAD
  let uAD := numeratorOf tAD
  have hdAD : Γ ⊢[PRAAx] le one dAD := denominator_positive tAD
  have hSplit : Γ ⊢[PRAAx] le (ρ_num * l * T_den) (T_num * ρ_den) ⋎
      le (T_num * ρ_den) (ρ_num * l * T_den) := le_total _ _
  refine orbit_step_gain v K a₁ b₁ ρ_num ρ_den Δ2_num Δ2_den l T_num T_den
    hb₁ hρd hΔd hTd hab hρ hΔ hl (.orE hSplit (.orI₁ Prf.hyp0) (.orI₂ ?_))
  · let Δ₂ := le (T_num * ρ_den) (ρ_num * l * T_den) :: Γ
    let gap := monus (ρ_num * l * T_den) (T_num * ρ_den)
    have eg : Δ₂ ⊢[PRAAx] ρ_num * l * T_den ≐ T_num * ρ_den + gap := eq_add_of_le Prf.hyp0
    let uDiff := ZT.ofNat (ρ_num * l * dAD) - ZT.ofNat ρ_den * uAD
    let diff := subtract (multiply ρ (matTrace D m)) tAD
    have hT_zle : Δ₂ ⊢[PRAAx] zle (ZT.ofNat T_den * uAD) (ZT.ofNat (T_num * dAD)) := by
      have hz : Δ₂ ⊢[PRAAx] _ := zle_of_rationalLE_repr (represents_self tAD)
        (nat_ratio_represents T_num T_den hTd.wk) hdAD.wk hTd.wk hT.wk
      refine zle_of_comb (zsl hz) ?_ (nn_zsl hz)
      rw [zsl_def]; zsimp; simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_mul, map_mul]; ring
    have hRepDiff : Δ₂ ⊢[PRAAx] represents diff uDiff (ρ_den * dAD) := by
      have hρl_rep : Δ₂ ⊢[PRAAx] represents (multiply ρ (natCode l)) (ZT.ofNat (ρ_num * l)) ρ_den := by
        have rm : Δ₂ ⊢[PRAAx] _ := represents_multiply ρ (natCode l) (ZT.ofNat ρ_num) (ZT.ofNat l) ρ_den one
          (nat_ratio_represents ρ_num ρ_den hρd.wk) (natCode_represents l)
        have em := ZT.toZ_eq rm
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at em ⊢
        linear_combination em
      have hSub_rep : Δ₂ ⊢[PRAAx] represents (add (multiply ρ (natCode l)) (negative tAD)) uDiff (ρ_den * dAD) := by
        have ra := represents_add (multiply ρ (natCode l)) (negative tAD) _ _ _ _
          hρl_rep (negative_value tAD)
        have ea := ZT.toZ_eq ra
        apply ZT.derive
        simp only [uDiff, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat,
          Q.mk_mul, map_mul] at ea ⊢
        linear_combination ea
      have hDiffEq : Δ₂ ⊢[PRAAx] rationalEq diff (add (multiply ρ (natCode l)) (negative tAD)) :=
        rationalEq_add_congr (rationalEq_multiply_congr (rationalEq_refl ρ) hTrD.wk) (rationalEq_refl _)
      exact represents_of_rationalEq hDiffEq hSub_rep
    let X := matSub A (scaleMat ρ P m m) m m
    have hCS := matrix_orbit_cauchy_schwarz (Γ := Δ₂) G A P D ρ m
      hGsym.wk hGpos.wk hA.wk hP.andE₂.wk hD.wk hPD.wk
    have hl_nn : Δ₂ ⊢[PRAAx] rationalLE scalarZero (natCode l) := natCode_nonneg_rat l
    have hCS_rat : Δ₂ ⊢[PRAAx] rationalLE (multiply diff diff)
        (multiply (natCode l) (divide (natCode Δ2_num) (natCode Δ2_den))) :=
      transitive hCS
        (transitive
          (rationalLE_of_rationalEq_left
            (rationalEq_multiply_congr (rationalEq_symm hTrD.wk) (rationalEq_refl _)) (reflexive _))
          (multiply_monotone (natCode l) _ _ (nonneg_num_of_rationalLE_zero hl_nn) hVar.wk))
    have hLHS_rep : Δ₂ ⊢[PRAAx] represents (multiply diff diff) (uDiff * uDiff) ((ρ_den * dAD) * (ρ_den * dAD)) :=
      represents_multiply diff diff uDiff uDiff (ρ_den * dAD) (ρ_den * dAD) hRepDiff hRepDiff
    have hRHS_rep : Δ₂ ⊢[PRAAx] represents (multiply (natCode l) (divide (natCode Δ2_num) (natCode Δ2_den)))
        (ZT.ofNat (l * Δ2_num)) Δ2_den := by
      have rm : Δ₂ ⊢[PRAAx] _ := represents_multiply (natCode l) (divide (natCode Δ2_num) (natCode Δ2_den))
        (ZT.ofNat l) (ZT.ofNat Δ2_num) one Δ2_den
        (natCode_represents l) (nat_ratio_represents Δ2_num Δ2_den hΔd.wk)
      have em := ZT.toZ_eq rm
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at em ⊢
      linear_combination em
    have hZle_CS := zle_of_rationalLE_repr hLHS_rep hRHS_rep
      (positive_product (positive_product hρd.wk hdAD.wk) (positive_product hρd.wk hdAD.wk))
      hΔd.wk hCS_rat
    let u := ZT.ofNat (gap * dAD)
    let w := ZT.ofNat T_den * uDiff
    have h0u : Δ₂ ⊢[PRAAx] zle (ZT.ofNat zero) u := by
      refine zle_of_comb (Groth.ι (Q.mk Δ₂ (gap * dAD))) ?_ (nn_term (gap * dAD))
      zsimp; simp only [u, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring
    have huw : Δ₂ ⊢[PRAAx] zle u w := by
      refine zle_of_comb (Groth.ι (Q.mk Δ₂ ρ_den) * zsl hT_zle) ?_
        (nn_mul (nn_term ρ_den) (nn_zsl hT_zle))
      rw [zsl_def]; zsimp
      simp only [u, w, uDiff, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
      have heg := natEq eg
      simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at heg
      linear_combination Groth.ι (Q.mk Δ₂ dAD) * heg
    have hSq_gap := zt_sq_le_sq_of_nonneg h0u huw
    have hComb : Δ₂ ⊢[PRAAx] zle
        (ZT.ofNat ((dAD * dAD) * (gap * gap * Δ2_den)))
        (ZT.ofNat ((dAD * dAD) * (l * Δ2_num * (ρ_den * T_den) * (ρ_den * T_den)))) := by
      refine zle_of_comb
        (Groth.ι (Q.mk Δ₂ Δ2_den) * zsl hSq_gap + Groth.ι (Q.mk Δ₂ (T_den * T_den)) * zsl hZle_CS) ?_
        (nn_add (nn_mul (nn_term Δ2_den) (nn_zsl hSq_gap))
          (nn_mul (nn_term (T_den * T_den)) (nn_zsl hZle_CS)))
      rw [zsl_def]; zsimp; simp only [u, w, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]; ring
    have hScaled : Δ₂ ⊢[PRAAx] le ((dAD * dAD) * (gap * gap * Δ2_den))
        ((dAD * dAD) * (l * Δ2_num * (ρ_den * T_den) * (ρ_den * T_den))) :=
      le_congr (add_zero _) (add_zero _) hComb
    exact Common.mul_cancel_le (by ipra_pos with [hdAD.wk]) hScaled

/-! ## Section 4: Matrix-Level Root-Free `199/200` Greedy Step (`fr:thm:greedy`) -/

/-- **Matrix-level complement lower bound (`tr(D Z) ≥ -tr(D)/400 - 100 tr(Z²)`)**:
from `(200 Z + D)² ≥ 0` with `G`-self-adjoint `Z` and `G`-orthogonal projector `D`. -/
theorem matrix_greedy_complement_lower (G Z D m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hZ : Γ ⊢[PRAAx] selfAdjoint G Z m) (hD : Γ ⊢[PRAAx] orthProjector G D m) :
    Γ ⊢[PRAAx] rationalLE
      (negative (add (matTrace D m) (multiply (natCode (num 40000)) (matTrace (matMul Z Z m m m) m))))
      (multiply (natCode (num 400)) (matTrace (matMul Z D m m m) m)) := by
  let c200 : PTm n := natCode (num 200)
  let M := matAdd (scaleMat c200 Z m m) (scaleMat scalarOne D m m) m m
  have hMSA : Γ ⊢[PRAAx] selfAdjoint G M m :=
    selfAdjoint_add (selfAdjoint_scale hZ) (selfAdjoint_scale hD.andE₂)
  have hSqNN : Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul M M m m m) m) :=
    matTrace_self_adjoint_sq_nonneg G M m hGsym hGpos hMSA
  have hExp : Γ ⊢[PRAAx] _ := matTrace_linear_comb_sq Z D c200 scalarOne m
  have hT1 : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply c200 c200) (matTrace (matMul Z Z m m m) m))
      (multiply (natCode (num 40000)) (matTrace (matMul Z Z m m m) m)) := by
    have e200 : Γ ⊢[PRAAx] (num 200 * num 200 : PTm n) ≐ num 40000 := by
      apply deriveNat; ipra_simps; norm_num
    exact rationalEq_multiply_congr
      (rationalEq_of_eq ((mul_natCode_natCode (num 200) (num 200)).eqTrans (congr_natCode e200)))
      (rationalEq_refl _)
  have hT2 : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply (natCode two) (multiply c200 scalarOne)) (matTrace (matMul Z D m m m) m))
      (multiply (natCode (num 400)) (matTrace (matMul Z D m m m) m)) := by
    have e400 : Γ ⊢[PRAAx] (two * num 200 : PTm n) ≐ num 400 := by
      apply deriveNat; ipra_simps; norm_num
    have e200_1 : Γ ⊢[PRAAx] rationalEq (multiply c200 scalarOne) c200 :=
      rationalEq_trans (rationalEq_of_eq (multiply_one_right c200)) (rationalEq_recode c200)
    have eProd : Γ ⊢[PRAAx] rationalEq (multiply (natCode two) (multiply c200 scalarOne)) (natCode (num 400)) :=
      rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) e200_1)
        (rationalEq_of_eq ((mul_natCode_natCode two (num 200)).eqTrans (congr_natCode e400)))
    exact rationalEq_multiply_congr eProd (rationalEq_refl _)
  have hT3 : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply scalarOne scalarOne) (matTrace (matMul D D m m m) m))
      (matTrace D m) :=
    rationalEq_trans
      (rationalEq_multiply_congr
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne))
        (rationalEq_of_eq (matTrace_congr_matEq hD.andE₁)))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))
  have hSumNN : Γ ⊢[PRAAx] rationalLE scalarZero
      (add (multiply (natCode (num 400)) (matTrace (matMul Z D m m m) m))
        (add (matTrace D m) (multiply (natCode (num 40000)) (matTrace (matMul Z Z m m m) m)))) := by
    let tZZ := matTrace (matMul Z Z m m m) m
    let tZD := matTrace (matMul Z D m m m) m
    let tD := matTrace D m
    have rA := rationalEq_trans hExp (rationalEq_add_congr hT1 (rationalEq_add_congr hT2 hT3))
    have rComm : Γ ⊢[PRAAx]
        add (multiply (natCode (num 40000)) tZZ) (add (multiply (natCode (num 400)) tZD) tD) ≐
        add (multiply (natCode (num 400)) tZD) (add tD (multiply (natCode (num 40000)) tZZ)) := by
      have ra : Γ ⊢[PRAAx] _ := represents_add _ _ _ _ _ _
        (represents_self (multiply (natCode (num 40000)) tZZ))
        (represents_add _ _ _ _ _ _ (represents_self (multiply (natCode (num 400)) tZD)) (represents_self tD))
      have rb : Γ ⊢[PRAAx] _ := represents_add _ _ _ _ _ _
        (represents_self (multiply (natCode (num 400)) tZD))
        (represents_add _ _ _ _ _ _ (represents_self tD) (represents_self (multiply (natCode (num 40000)) tZZ)))
      refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (add_guard _ _) ra rb
        (by ipra_pos with [denominator_positive (multiply (natCode (num 40000)) tZZ),
          denominator_positive (multiply (natCode (num 400)) tZD), denominator_positive tD])
        (by ipra_pos with [denominator_positive (multiply (natCode (num 40000)) tZZ),
          denominator_positive (multiply (natCode (num 400)) tZD), denominator_positive tD]) ?_
      apply ZT.derive; simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]; ring
    exact rationalLE_of_rationalEq_right (rationalEq_trans rA (rationalEq_of_eq rComm)) hSqNN
  let rest := add (matTrace D m) (multiply (natCode (num 40000)) (matTrace (matMul Z Z m m m) m))
  have hAdd := add_monotone (negative rest) (negative rest) scalarZero
    (add (multiply (natCode (num 400)) (matTrace (matMul Z D m m m) m)) rest)
    (reflexive _) hSumNN
  have hL : Γ ⊢[PRAAx] rationalEq (add (negative rest) scalarZero) (negative rest) :=
    rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)
  have hR : Γ ⊢[PRAAx] rationalEq
      (add (negative rest) (add (multiply (natCode (num 400)) (matTrace (matMul Z D m m m) m)) rest))
      (multiply (natCode (num 400)) (matTrace (matMul Z D m m m) m)) := by
    let u := multiply (natCode (num 400)) (matTrace (matMul Z D m m m) m)
    have r1 : Γ ⊢[PRAAx] _ := represents_add (negative rest) (add u rest) _ _ _ _
      (negative_value rest) (represents_add u rest _ _ _ _ (represents_self u) (represents_self rest))
    have e1 : Γ ⊢[PRAAx] add (negative rest) (add u rest) ≐ recode u := by
      refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (recode_guard u)
        r1 (recode_value u)
        (by ipra_pos with [denominator_positive rest, denominator_positive u])
        (denominator_positive u) ?_
      apply ZT.derive; simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]; ring
    exact rationalEq_trans (rationalEq_of_eq e1) (rationalEq_recode u)
  exact rationalLE_of_rationalEq hL hR hAdd

private theorem hsNormSq_right_projector_trace_eq (G₁ G₂ P₀ R M m : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ m))
    (hR : Γ ⊢[PRAAx] orthProjector G₂ R m) :
    let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
    Γ ⊢[PRAAx] hsNormSq G₁ G₂ (matMul P₀ R M m m) M m ≐ matTrace (matMul R A m m m) m := by
  intro A
  have hRadj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₂ G₂ R m m) R m m :=
    RationalMatrixTraceAndProjectors.metricAdjoint_eq_of_self_adjoint G₂ R m hG₂nz hR.andE₂
  have hPRadj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ (matMul P₀ R M m m) M m)
      (matMul R (rectMetricAdjoint G₁ G₂ P₀ M m) m m M) m M :=
    matEq_trans (rectMetricAdjoint_mul G₁ G₂ G₂ P₀ R M m m hG₂nz)
      (matMul_congr_left (rectMetricAdjoint G₁ G₂ P₀ M m) m m M hRadj)
  have hProd : Γ ⊢[PRAAx] matEq
      (matMul (rectMetricAdjoint G₁ G₂ (matMul P₀ R M m m) M m) (matMul P₀ R M m m) m M m)
      (matMul (matMul R A m m m) R m m m) m m := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul P₀ R M m m) m M m hPRadj
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc R (rectMetricAdjoint G₁ G₂ P₀ M m) (matMul P₀ R M m m) m m M m
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right R m m m
      (matEq_symm (matMul_assoc (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ R m M m m))
    have p4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc R A R m m m m)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul (matMul R A m m m) R m m m) m ≐
      matTrace (matMul (matMul R R m m m) A m m m) m :=
    (matTrace_mul_cyclic (matMul R A m m m) R m m).eqTrans
      ((matTrace_congr_matEq (matEq_symm (matMul_assoc R R A m m m m))).eqTrans (.eqRefl _))
  have hIdem : Γ ⊢[PRAAx] matTrace (matMul (matMul R R m m m) A m m m) m ≐
      matTrace (matMul R A m m m) m :=
    matTrace_congr_matEq (matMul_congr_left A m m m hR.andE₁)
  exact (matTrace_congr_matEq hProd).eqTrans (hCyc.eqTrans hIdem)

/-- **Matrix-level greedy energy contraction (`tr(D (P₀^* P₀)) ≤ tr(C_k (P₀^* P₀))`)**:
when `C_k` and `D` are `G₂`-orthogonal projectors with `C_k D = D`,
`tr(D P₀^* P₀) = ‖P₀ D‖² ≤ ‖P₀ C_k‖² = tr(C_k P₀^* P₀)`. -/
theorem matrix_greedy_energy_contraction (G₁ G₂ P₀ Ck D M m : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hCk : Γ ⊢[PRAAx] orthProjector G₂ Ck m) (hD : Γ ⊢[PRAAx] orthProjector G₂ D m)
    (hSpan : Γ ⊢[PRAAx] matEq (matMul Ck D m m m) D m m) :
    let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
    Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul D A m m m) m)
      (matTrace (matMul Ck A m m m) m) := by
  intro A
  have hG₂nz := symmetric_positive_nonzero G₂ m hG₂sym hG₂pos
  have eL := hsNormSq_right_projector_trace_eq G₁ G₂ P₀ D M m hG₂nz hD
  have eR := hsNormSq_right_projector_trace_eq G₁ G₂ P₀ Ck M m hG₂nz hCk
  have hP0D : Γ ⊢[PRAAx] matEq (matMul P₀ D M m m) (matMul (matMul P₀ Ck M m m) D M m m) M m :=
    matEq_trans (matMul_congr_right P₀ M m m (matEq_symm hSpan))
      (matEq_symm (matMul_assoc P₀ Ck D M m m m))
  have hLe := hsNormSq_right_projector_le G₁ G₂ D (matMul P₀ Ck M m m) M m
    hG₁sym hG₁pos hG₂sym hG₂pos hD
  exact rationalLE_of_rationalEq (rationalEq_of_eq eL) (rationalEq_of_eq eR)
    (rationalLE_of_rationalEq_left (rationalEq_of_eq (hsNormSq_congr_matEq (matEq_symm hP0D))) hLe)

/-- **Matrix-level upper energy bound (`b^6 tr(C_k A) ≤ b^6 k + s`)**:
from near-isometry `b^{12} tr((A - Q)²) ≤ s` and projector cap `tr(C_k) ≤ k` with `C_k Q = C_k`. -/
theorem matrix_greedy_energy_upper (G A Ck Qproj b k s m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hA : Γ ⊢[PRAAx] selfAdjoint G A m)
    (hCk : Γ ⊢[PRAAx] orthProjector G Ck m)
    (hQ : Γ ⊢[PRAAx] orthProjector G Qproj m)
    (hCkQ : Γ ⊢[PRAAx] matEq (matMul Ck Qproj m m m) Ck m m)
    (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le k s)
    (hTrCk : Γ ⊢[PRAAx] rationalLE (matTrace Ck m) (natCode k))
    (hDelta : Γ ⊢[PRAAx] rationalLE
      (multiply (natCode (pw b (num 12)))
        (matTrace (matMul (matSub A Qproj m m) (matSub A Qproj m m) m m m) m))
      (natCode s)) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (natCode (pw b (num 6))) (matTrace (matMul Ck A m m m) m))
      (natCode (pw b (num 6) * k + s)) := by
  let Delta := matSub A Qproj m m
  let rDelta2 := matTrace (matMul Delta Delta m m m) m
  let rCkDelta := matTrace (matMul Ck Delta m m m) m
  let rE := matTrace (matMul Ck A m m m) m
  let d1 := denominatorOf rDelta2
  let d2 := denominatorOf rCkDelta
  let d3 := denominatorOf rE
  let dE := d1 * d2 * d3
  let tDelta2 := numeratorOf rDelta2 * ZT.ofNat (d2 * d3)
  let tCkDelta := numeratorOf rCkDelta * ZT.ofNat (d1 * d3)
  let tE := numeratorOf rE * ZT.ofNat (d1 * d2)
  have hd1 := denominator_positive (Γ := Γ) rDelta2
  have hd2 := denominator_positive (Γ := Γ) rCkDelta
  have hd3 := denominator_positive (Γ := Γ) rE
  have hdE : Γ ⊢[PRAAx] le one dE := by ipra_pos with [hd1, hd2, hd3]
  have hrDelta2 : Γ ⊢[PRAAx] represents rDelta2 tDelta2 dE := by
    apply ZT.derive
    simp only [tDelta2, dE, d1, d2, d3, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring
  have hrCkDelta : Γ ⊢[PRAAx] represents rCkDelta tCkDelta dE := by
    apply ZT.derive
    simp only [tCkDelta, dE, d1, d2, d3, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring
  have hrE : Γ ⊢[PRAAx] represents rE tE dE := by
    apply ZT.derive
    simp only [tE, dE, d1, d2, d3, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring
  have h12_6 : Γ ⊢[PRAAx] pw b (num 12) ≐ pw b (num 6) * pw b (num 6) := by
    have e : Γ ⊢[PRAAx] (num 12 : PTm n) ≐ num 6 + num 6 := by
      apply deriveNat; ipra_simps; norm_num
    exact (congrAp2 powF e (.eqRefl b)).eqTrans (pw_add b (num 6) (num 6))
  have hb6 : Γ ⊢[PRAAx] le one (pw b (num 6)) := pw_one_le hb (num 6)
  have hDelta_zle : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 12)) * tDelta2) (ZT.ofNat (s * dE)) := by
    have rLHS : Γ ⊢[PRAAx] represents (multiply (natCode (pw b (num 12))) rDelta2)
        (ZT.ofNat (pw b (num 12)) * tDelta2) dE := by
      have rm := represents_multiply (natCode (pw b (num 12))) rDelta2 _ _ _ _
        (natCode_represents (pw b (num 12))) hrDelta2
      have em := ZT.toZ_eq rm
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at em ⊢
      linear_combination em
    have hz := zle_of_rationalLE_repr rLHS (natCode_represents s) hdE (le_refl one) hDelta
    refine zle_of_comb (zsl hz) ?_ (nn_zsl hz)
    rw [zsl_def]; zsimp; simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_one, Q.mk_mul, map_one, map_mul]
    ring
  have hSq_zle : Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (ZT.ofNat (pw b (num 12)) * tDelta2 - ZT.ofNat (two * pw b (num 6)) * tCkDelta +
        ZT.ofNat (k * dE)) := by
    let b6inv := divide (natCode one) (natCode (pw b (num 6)))
    have hb6inv_rep : Γ ⊢[PRAAx] represents b6inv (ZT.ofNat one) (pw b (num 6)) :=
      nat_ratio_represents one (pw b (num 6)) hb6
    let M := matSub Delta (scaleMat b6inv Ck m m) m m
    have hMSA : Γ ⊢[PRAAx] selfAdjoint G M m :=
      selfAdjoint_sub (selfAdjoint_sub hA hQ.andE₂) (selfAdjoint_scale hCk.andE₂)
    have hSqNN : Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul M M m m m) m) :=
      matTrace_self_adjoint_sq_nonneg G M m hGsym hGpos hMSA
    have hSA : Γ ⊢[PRAAx] matEq M (matSub (scaleMat scalarOne Delta m m) (scaleMat b6inv Ck m m) m m) m m :=
      matSub_congr_matEq (matEq_symm (scaleMat_one Delta m m)) (matEq_refl _ m m)
    have hLin : Γ ⊢[PRAAx] _ := matTrace_linear_sub_sq Delta Ck scalarOne b6inv m
    have hExp := rationalEq_trans
      (rationalEq_of_eq (matTrace_congr_matEq (matMul_congr_matEq hSA hSA)))
      hLin
    have hOneSq : Γ ⊢[PRAAx] rationalEq (multiply scalarOne scalarOne) scalarOne :=
      rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne)
    have hT1 : Γ ⊢[PRAAx] rationalEq (multiply (multiply scalarOne scalarOne) rDelta2) rDelta2 :=
      rationalEq_trans (rationalEq_multiply_congr hOneSq (rationalEq_refl _))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))
    have hT2 : Γ ⊢[PRAAx] rationalEq
        (negative (multiply (multiply (natCode two) (multiply scalarOne b6inv))
          (matTrace (matMul Delta Ck m m m) m)))
        (negative (multiply (multiply (natCode two) b6inv) rCkDelta)) :=
      rationalEq_negative_congr
        (rationalEq_multiply_congr
          (rationalEq_multiply_congr (rationalEq_refl _)
            (rationalEq_trans (rationalEq_of_eq (multiply_one_left b6inv)) (rationalEq_recode b6inv)))
          (rationalEq_of_eq (matTrace_mul_cyclic Delta Ck m m)))
    have hB6Sq_nn : Γ ⊢[PRAAx] rationalLE scalarZero (multiply b6inv b6inv) := by
      have h0 : Γ ⊢[PRAAx] rationalLE scalarZero b6inv := by
        refine order_of_representations scalarZero b6inv (ZT.ofNat zero) (ZT.ofNat one) one (pw b (num 6))
          (natCode_represents zero) hb6inv_rep (le_refl one) hb6 ?_
        refine zle_of_comb (Groth.ι (Q.mk Γ one)) ?_ (nn_term one)
        zsimp; simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_zero, Q.mk_one, map_zero, map_one]; ring
      exact product_nonneg' h0 h0
    have hT3_le : Γ ⊢[PRAAx] rationalLE
        (multiply (multiply b6inv b6inv) (matTrace (matMul Ck Ck m m m) m))
        (multiply (multiply b6inv b6inv) (natCode k)) :=
      multiply_monotone (multiply b6inv b6inv) _ _ (nonneg_num_of_rationalLE_zero hB6Sq_nn)
        (rationalLE_of_rationalEq_left (rationalEq_of_eq (matTrace_congr_matEq hCk.andE₁).eqSymm) hTrCk)
    have hUpperRat : Γ ⊢[PRAAx] rationalLE scalarZero
        (add rDelta2 (add (negative (multiply (multiply (natCode two) b6inv) rCkDelta))
          (multiply (multiply b6inv b6inv) (natCode k)))) := by
      have hSubLe := add_monotone _ _ _ _
        (reflexive (add rDelta2 (negative (multiply (multiply (natCode two) b6inv) rCkDelta)))) hT3_le
      have hSumEq := rationalEq_trans hExp
        (rationalEq_add_congr hT1 (rationalEq_add_congr hT2 (rationalEq_refl _)))
      have hAssoc : Γ ⊢[PRAAx] add rDelta2 (add (negative (multiply (multiply (natCode two) b6inv) rCkDelta))
          (multiply (multiply b6inv b6inv) (matTrace (matMul Ck Ck m m m) m))) ≐
          add (add rDelta2 (negative (multiply (multiply (natCode two) b6inv) rCkDelta)))
          (multiply (multiply b6inv b6inv) (matTrace (matMul Ck Ck m m m) m)) :=
        add_associative _ _ _ |>.eqSymm
      have hAssoc2 : Γ ⊢[PRAAx]
          add (add rDelta2 (negative (multiply (multiply (natCode two) b6inv) rCkDelta)))
            (multiply (multiply b6inv b6inv) (natCode k)) ≐
          add rDelta2 (add (negative (multiply (multiply (natCode two) b6inv) rCkDelta))
            (multiply (multiply b6inv b6inv) (natCode k))) :=
        add_associative _ _ _
      exact transitive (rationalLE_of_rationalEq_right (rationalEq_trans hSumEq (rationalEq_of_eq hAssoc)) hSqNN)
        (rationalLE_of_rationalEq_right (rationalEq_of_eq hAssoc2) hSubLe)
    let b6 := pw b (num 6)
    have rm1 := represents_multiply (natCode two) b6inv (ZT.ofNat two) (ZT.ofNat one) one b6
      (natCode_represents two) hb6inv_rep
    have rm2 := represents_multiply (multiply (natCode two) b6inv) rCkDelta _ _ _ _ rm1 hrCkDelta
    have rm3 := represents_multiply b6inv b6inv _ _ _ _ hb6inv_rep hb6inv_rep
    have rm4 := represents_multiply (multiply b6inv b6inv) (natCode k) _ _ _ _ rm3 (natCode_represents k)
    have ra1 := represents_add _ _ _ _ _ _ (represents_negative _ _ _ rm2) rm4
    have ra2 := represents_add rDelta2 _ _ _ _ _ hrDelta2 ra1
    have hDenPos : Γ ⊢[PRAAx] le one (dE * ((one * b6 * dE) * (b6 * b6 * one))) := by
      ipra_pos with [hdE, hb6]
    have hz := zle_of_rationalLE_repr (natCode_represents zero) ra2 (le_refl one) hDenPos hUpperRat
    have hScaled : Γ ⊢[PRAAx] zle (ZT.ofNat (b6 * dE) * ZT.ofNat zero)
        (ZT.ofNat (b6 * dE) * (ZT.ofNat (pw b (num 12)) * tDelta2 -
          ZT.ofNat (two * b6) * tCkDelta + ZT.ofNat (k * dE))) := by
      refine zle_of_comb (zsl hz) ?_ (nn_zsl hz)
      rw [zsl_def]; zsimp
      simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat,
        Q.mk_zero, Q.mk_one, Q.mk_mul, map_zero, map_one, map_mul, natEq h12_6]
      ring
    exact zt_mul_cancel_left_le (positive_product hb6 hdE) hScaled
  have hContr_zle : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 6)) * tE)
      (ZT.ofNat (pw b (num 6)) * (ZT.ofNat (k * dE) + tCkDelta)) := by
    have hDecomp : Γ ⊢[PRAAx] matEq A (matAdd Qproj Delta m m) m m :=
      matEq_symm (matEq_trans (matAdd_comm Qproj Delta m m) (matAdd_sub_cancel A Qproj m m))
    have hCkA : Γ ⊢[PRAAx] matEq (matMul Ck A m m m) (matAdd Ck (matMul Ck Delta m m m) m m) m m :=
      matEq_trans (matMul_congr_right Ck m m m hDecomp)
        (matEq_trans (matMul_add_right Ck Qproj Delta m m m) (matAdd_congr_matEq hCkQ (matEq_refl _ m m)))
    have hTrEq : Γ ⊢[PRAAx] rE ≐ add (matTrace Ck m) rCkDelta :=
      (matTrace_congr_matEq hCkA).eqTrans (matTrace_add Ck (matMul Ck Delta m m m) m)
    have hLeRat : Γ ⊢[PRAAx] rationalLE rE (add (natCode k) rCkDelta) :=
      rationalLE_of_rationalEq_left (rationalEq_of_eq hTrEq.eqSymm)
        (add_monotone _ _ _ _ hTrCk (reflexive rCkDelta))
    have hAddRep : Γ ⊢[PRAAx] represents (add (natCode k) rCkDelta) (ZT.ofNat (k * dE) + tCkDelta) dE := by
      have ra := represents_add (natCode k) rCkDelta _ _ _ _ (natCode_represents k) hrCkDelta
      have ea := ZT.toZ_eq ra
      apply ZT.derive
      simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at ea ⊢
      linear_combination ea
    have hBase : Γ ⊢[PRAAx] zle tE (ZT.ofNat (k * dE) + tCkDelta) :=
      zt_mul_cancel_left_le hdE (zle_of_rationalLE_repr hrE hAddRep hdE hdE hLeRat)
    refine zle_of_comb (Groth.ι (Q.mk Γ (pw b (num 6))) * zsl hBase) ?_
      (nn_mul (nn_term (pw b (num 6))) (nn_zsl hBase))
    rw [zsl_def]; zsimp; simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]; ring
  have hOut := energy_upper_of_near_isometry b k s dE tDelta2 tCkDelta tE hk hdE hDelta_zle hSq_zle hContr_zle
  have hrLHS : Γ ⊢[PRAAx] represents (multiply (natCode (pw b (num 6))) rE)
      (ZT.ofNat (pw b (num 6)) * tE) dE := by
    have rm := represents_multiply (natCode (pw b (num 6))) rE _ _ _ _ (natCode_represents (pw b (num 6))) hrE
    have em := ZT.toZ_eq rm
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at em ⊢
    linear_combination em
  refine order_of_representations _ _ (ZT.ofNat (pw b (num 6)) * tE) (ZT.ofNat (pw b (num 6) * k + s))
    dE one hrLHS (natCode_represents _) hdE (le_refl one) ?_
  refine zle_of_comb (zsl hOut) ?_ (nn_zsl hOut)
  rw [zsl_def]; zsimp
  simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_one, Q.mk_add, Q.mk_mul, map_one, map_add, map_mul]
  ring

/-- **Matrix-level root-free `199/200` greedy rank step (`fr:thm:greedy`)**:
combines matrix Hilbert–Schmidt contraction, variance bound, complement lower bound, and near-isometry
upper bound to deduce `199 · l · s ≤ 200 · v · k` and `199 · l · a₀ ≤ 200 · v · k` with zero square roots. -/
theorem matrix_greedy_step_199_200
    (G₁ G₂ P₀ Ck D Qproj v s a₀ b K l k M m : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hCk : Γ ⊢[PRAAx] orthProjector G₂ Ck m) (hD : Γ ⊢[PRAAx] orthProjector G₂ D m)
    (hQ : Γ ⊢[PRAAx] orthProjector G₂ Qproj m)
    (hSpan : Γ ⊢[PRAAx] matEq (matMul Ck D m m m) D m m)
    (hP0Q : Γ ⊢[PRAAx] matEq (matMul P₀ Qproj M m m) P₀ M m)
    (hCkQ : Γ ⊢[PRAAx] matEq (matMul Ck Qproj m m m) Ck m m)
    (hDQ : Γ ⊢[PRAAx] matEq (matMul D Qproj m m m) D m m)
    (hb : Γ ⊢[PRAAx] le (num 1000) b)
    (hv : Γ ⊢[PRAAx] le one v) (hs : Γ ⊢[PRAAx] le one s) (hk : Γ ⊢[PRAAx] le k s)
    (ha0_le : Γ ⊢[PRAAx] le a₀ s)
    (ha0_lb : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a₀))
    (hK : Γ ⊢[PRAAx] le K (pw b two)) (hl : Γ ⊢[PRAAx] le v (K * l))
    (hTrQ : Γ ⊢[PRAAx] rationalEq (matTrace Qproj m) (natCode v))
    (hTrD : Γ ⊢[PRAAx] rationalEq (matTrace D m) (natCode l))
    (hTrCk : Γ ⊢[PRAAx] rationalLE (matTrace Ck m) (natCode k))
    (hA1 : Γ ⊢[PRAAx] rationalLE
      (add (natCode a₀) (negative (divide (natCode (num 5 * s)) (natCode (pw b (num 4))))))
      (matTrace (matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m) m))
    (hA2 : Γ ⊢[PRAAx] rationalLE
      (multiply (natCode (v * pw b (num 4)))
        (matTrace (matMul (matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m)
                          (matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m) m m m) m))
      (natCode ((pw b (num 4) + num 9) * s * s)))
    (hDelta : Γ ⊢[PRAAx] rationalLE
      (multiply (natCode (pw b (num 12)))
        (matTrace (matMul (matSub (matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m) Qproj m m)
                          (matSub (matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m) Qproj m m) m m m) m))
      (natCode s)) :
    Γ ⊢[PRAAx] le (num 199 * l * s) (num 200 * v * k) ⋏
      le (num 199 * l * a₀) (num 200 * v * k) := by
  let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
  have hG₂nz := symmetric_positive_nonzero G₂ m hG₂sym hG₂pos
  have hASA : Γ ⊢[PRAAx] selfAdjoint G₂ A m :=
    selfAdjoint_mul_adjoint_left G₁ G₂ P₀ M m hG₁sym hG₂sym hG₂nz
  have hAQ : Γ ⊢[PRAAx] matEq (matMul A Qproj m m m) A m m :=
    matEq_trans (matMul_assoc (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ Qproj m M m m)
      (matMul_congr_right (rectMetricAdjoint G₁ G₂ P₀ M m) m M m hP0Q)
  have hOne1000 : Γ ⊢[PRAAx] le one (num 1000 : PTm n) := by
    refine le_of_eq_add (d := num 999) ?_
    apply deriveNat; ipra_simps; norm_num
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans hOne1000 hb
  have hb4 : Γ ⊢[PRAAx] le one (pw b (num 4)) := pw_one_le hb1 (num 4)
  let vs := divide (natCode v) (natCode s)
  have hvs_rep : Γ ⊢[PRAAx] represents vs (ZT.ofNat v) s := nat_ratio_represents v s hs
  let Z := matSub (scaleMat vs A m m) Qproj m m
  have hZSA : Γ ⊢[PRAAx] selfAdjoint G₂ Z m := selfAdjoint_sub (selfAdjoint_scale hASA) hQ.andE₂
  let rA := matTrace A m
  let rA2 := matTrace (matMul A A m m m) m
  let rZ2 := matTrace (matMul Z Z m m m) m
  let rDZ := matTrace (matMul Z D m m m) m
  let rE := matTrace (matMul Ck A m m m) m
  let dA := denominatorOf rA
  let tA := numeratorOf rA
  let dA2 := denominatorOf rA2
  let tA2 := numeratorOf rA2
  let d1 := denominatorOf rZ2
  let d2 := denominatorOf rDZ
  let dZ := d1 * d2
  let tZ2 := numeratorOf rZ2 * ZT.ofNat d2
  let tDZ := numeratorOf rDZ * ZT.ofNat d1
  let dE := denominatorOf rE
  let tE := numeratorOf rE
  have hdA := denominator_positive (Γ := Γ) rA
  have hdA2 := denominator_positive (Γ := Γ) rA2
  have hd1 := denominator_positive (Γ := Γ) rZ2
  have hd2 := denominator_positive (Γ := Γ) rDZ
  have hdZ : Γ ⊢[PRAAx] le one dZ := positive_product hd1 hd2
  have hdE := denominator_positive (Γ := Γ) rE
  have hrZ2 : Γ ⊢[PRAAx] represents rZ2 tZ2 dZ := represents_scale_denom (represents_self rZ2)
  have hrDZ : Γ ⊢[PRAAx] represents rDZ tDZ dZ := by
    apply ZT.derive
    simp only [tDZ, dZ, d1, d2, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring
  have hA2_zle : Γ ⊢[PRAAx] zle (ZT.ofNat (v * pw b (num 4)) * tA2)
      (ZT.ofNat ((pw b (num 4) + num 9) * s * s * dA2)) := by
    have hrL : Γ ⊢[PRAAx] represents (multiply (natCode (v * pw b (num 4))) rA2)
        (ZT.ofNat (v * pw b (num 4)) * tA2) dA2 := by
      have rm : Γ ⊢[PRAAx] _ := represents_multiply (natCode (v * pw b (num 4))) rA2 _ _ _ _
        (natCode_represents _) (represents_self rA2)
      have em := ZT.toZ_eq rm
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at em ⊢
      linear_combination em
    have hz := zle_of_rationalLE_repr hrL (natCode_represents _) hdA2 (le_refl one) hA2
    refine zle_of_comb (zsl hz) ?_ (nn_zsl hz)
    rw [zsl_def]; zsimp; simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_one, Q.mk_mul, map_one, map_mul]; ring
  have hA1_zle : Γ ⊢[PRAAx] zle
      (ZT.ofNat (pw b (num 4) * a₀ * dA) - ZT.ofNat (num 5 * s * dA))
      (ZT.ofNat (pw b (num 4)) * tA) := by
    have hRatio := nat_ratio_represents (Γ := Γ) (num 5 * s) (pw b (num 4)) hb4
    have hLrep : Γ ⊢[PRAAx] represents
        (add (natCode a₀) (negative (divide (natCode (num 5 * s)) (natCode (pw b (num 4))))))
        (ZT.ofNat (pw b (num 4) * a₀) - ZT.ofNat (num 5 * s)) (pw b (num 4)) := by
      have ra := represents_add (natCode a₀) _ _ _ _ _ (natCode_represents a₀) (represents_negative _ _ _ hRatio)
      have ea := ZT.toZ_eq ra
      apply ZT.derive
      simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat,
        Q.mk_one, Q.mk_mul, map_one, map_mul] at ea ⊢
      linear_combination ea
    have hz := zle_of_rationalLE_repr hLrep (represents_self rA) hb4 hdA hA1
    refine zle_of_comb (zsl hz) ?_ (nn_zsl hz)
    rw [zsl_def]; zsimp; simp only [ZT.toZ_sub, ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_mul, map_mul]; ring
  have hDefZ2 : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (s * s * dA * dA2) * tZ2)
      (ZT.ofNat dZ * (ZT.ofNat (v * v * dA) * tA2 - ZT.ofNat (two * v * s * dA2) * tA +
        ZT.ofNat (v * s * s * dA * dA2))) := by
    have hZeq : Γ ⊢[PRAAx] matEq Z
        (matSub (scaleMat vs A m m) (scaleMat scalarOne Qproj m m) m m) m m :=
      matSub_congr_matEq (matEq_refl _ m m) (matEq_symm (scaleMat_one Qproj m m))
    have hLin0 : Γ ⊢[PRAAx] _ := matTrace_linear_sub_sq A Qproj vs scalarOne m
    have hLin := rationalEq_trans
      (rationalEq_of_eq (matTrace_congr_matEq (matMul_congr_matEq hZeq hZeq)))
      hLin0
    have hT2 : Γ ⊢[PRAAx] rationalEq
        (negative (multiply (multiply (natCode two) (multiply vs scalarOne)) (matTrace (matMul A Qproj m m m) m)))
        (negative (multiply (multiply (natCode two) vs) rA)) :=
      rationalEq_negative_congr
        (rationalEq_multiply_congr
          (rationalEq_multiply_congr (rationalEq_refl _)
            (rationalEq_trans (rationalEq_of_eq (multiply_one_right vs)) (rationalEq_recode vs)))
          (rationalEq_of_eq (matTrace_congr_matEq hAQ)))
    have hT3 : Γ ⊢[PRAAx] rationalEq
        (multiply (multiply scalarOne scalarOne) (matTrace (matMul Qproj Qproj m m m) m))
        (natCode v) :=
      rationalEq_trans
        (rationalEq_multiply_congr
          (rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne))
          (rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq hQ.andE₁)) hTrQ))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left (natCode v))) (rationalEq_recode (natCode v)))
    have hEq := rationalEq_trans hLin
      (rationalEq_add_congr (rationalEq_refl _) (rationalEq_add_congr hT2 hT3))
    let rhsZ := add (multiply (multiply vs vs) rA2)
      (add (negative (multiply (multiply (natCode two) vs) rA)) (natCode v))
    have hrRHS : Γ ⊢[PRAAx] represents rhsZ
        (ZT.ofNat (v * v * dA) * tA2 - ZT.ofNat (two * v * s * dA2) * tA +
          ZT.ofNat (v * s * s * dA * dA2))
        (s * s * dA * dA2) := by
      have rm1 := represents_multiply vs vs _ _ _ _ hvs_rep hvs_rep
      have rm2 := represents_multiply (multiply vs vs) rA2 _ _ _ _ rm1 (represents_self rA2)
      have rm3 := represents_multiply (natCode two) vs _ _ _ _ (natCode_represents two) hvs_rep
      have rm4 := represents_multiply (multiply (natCode two) vs) rA _ _ _ _ rm3 (represents_self rA)
      have ra1 := represents_add _ _ _ _ _ _ (represents_negative _ _ _ rm4) (natCode_represents v)
      have ra2 := represents_add _ _ _ _ _ _ rm2 ra1
      have ea := ZT.toZ_eq ra2
      have hSc : Γ ⊢[PRAAx] ZT.eq
          (ZT.ofNat s * ((ZT.ofNat (v * v * dA) * tA2 - ZT.ofNat (two * v * s * dA2) * tA +
            ZT.ofNat (v * s * s * dA * dA2)) * ZT.ofNat (denominatorOf rhsZ)))
          (ZT.ofNat s * (numeratorOf rhsZ * ZT.ofNat (s * s * dA * dA2))) := by
        apply ZT.derive
        simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat,
          Q.mk_one, Q.mk_mul, map_one, map_mul] at ea ⊢
        linear_combination ea
      exact zt_mul_cancel_left_eq hs hSc
    exact zt_eq_of_rationalEq_repr hrZ2 hrRHS hEq
  have hZ2 := trace_Z_sq_bound v s a₀ b dA dA2 dZ tA tA2 tZ2 hb1 hs hdA hdA2 ha0_le ha0_lb
    hA2_zle hA1_zle hDefZ2
  have hDZ : Γ ⊢[PRAAx] zle (-(ZT.ofNat (l * dZ) + ZT.ofNat (num 40000) * tZ2))
      (ZT.ofNat (num 400) * tDZ) := by
    have hComp := matrix_greedy_complement_lower G₂ Z D m hG₂sym hG₂pos hZSA hD
    have hLrep : Γ ⊢[PRAAx] represents
        (negative (add (natCode l) (multiply (natCode (num 40000)) rZ2)))
        (-(ZT.ofNat (l * dZ) + ZT.ofNat (num 40000) * tZ2)) dZ := by
      have rm := represents_multiply (natCode (num 40000)) rZ2 _ _ _ _ (natCode_represents (num 40000)) hrZ2
      have ra := represents_add (natCode l) _ _ _ _ _ (natCode_represents l) rm
      have rn := represents_negative _ _ _ ra
      have en := ZT.toZ_eq rn
      apply ZT.derive
      simp only [ZT.toZ_neg, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at en ⊢
      linear_combination en
    have hRrep : Γ ⊢[PRAAx] represents (multiply (natCode (num 400)) rDZ)
        (ZT.ofNat (num 400) * tDZ) dZ := by
      have rm := represents_multiply (natCode (num 400)) rDZ _ _ _ _ (natCode_represents (num 400)) hrDZ
      have em := ZT.toZ_eq rm
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at em ⊢
      linear_combination em
    have hComp' := rationalLE_of_rationalEq_left
      (rationalEq_negative_congr (rationalEq_add_congr hTrD (rationalEq_refl _))) hComp
    exact zt_mul_cancel_left_le hdZ (zle_of_rationalLE_repr hLrep hRrep hdZ hdZ hComp')
  have hE_lower : Γ ⊢[PRAAx] zle (ZT.ofNat (s * dE) * (tDZ + ZT.ofNat (l * dZ)))
      (ZT.ofNat (v * dZ) * tE) := by
    have hContr := matrix_greedy_energy_contraction G₁ G₂ P₀ Ck D M m
      hG₁sym hG₁pos hG₂sym hG₂pos hCk hD hSpan
    let rDA := matTrace (matMul D A m m m) m
    let dDA := denominatorOf rDA
    let tDA := numeratorOf rDA
    have hdDA := denominator_positive (Γ := Γ) rDA
    have hLe_zle : Γ ⊢[PRAAx] zle (ZT.ofNat dE * tDA) (ZT.ofNat dDA * tE) :=
      zle_of_rationalLE_repr (represents_self rDA) (represents_self rE) hdDA hdE hContr
    have hDecomp : Γ ⊢[PRAAx] matEq (matAdd Z Qproj m m) (scaleMat vs A m m) m m :=
      matAdd_sub_cancel (scaleMat vs A m m) Qproj m m
    have hDmul : Γ ⊢[PRAAx] matEq (matAdd (matMul D Z m m m) (matMul D Qproj m m m) m m)
        (scaleMat vs (matMul D A m m m) m m) m m :=
      matEq_trans (matEq_symm (matMul_add_right D Z Qproj m m m))
        (matEq_trans (matMul_congr_right D m m m hDecomp) (scaleMat_mul_left vs D A m m m))
    have hTrEq : Γ ⊢[PRAAx] rationalEq (add rDZ (natCode l)) (multiply vs rDA) := by
      have e1 : Γ ⊢[PRAAx] matTrace (matAdd (matMul D Z m m m) (matMul D Qproj m m m) m m) m ≐
          add (matTrace (matMul D Z m m m) m) (matTrace (matMul D Qproj m m m) m) :=
        matTrace_add _ _ m
      have e2 : Γ ⊢[PRAAx] matTrace (matAdd (matMul D Z m m m) (matMul D Qproj m m m) m m) m ≐
          multiply vs rDA :=
        (matTrace_congr_matEq hDmul).eqTrans (matTrace_scale vs (matMul D A m m m) m)
      have eDZ : Γ ⊢[PRAAx] matTrace (matMul D Z m m m) m ≐ rDZ := matTrace_mul_cyclic D Z m m
      have eDQ : Γ ⊢[PRAAx] rationalEq (matTrace (matMul D Qproj m m m) m) (natCode l) :=
        rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq hDQ)) hTrD
      exact rationalEq_trans
        (rationalEq_add_congr (rationalEq_of_eq eDZ.eqSymm) (rationalEq_symm eDQ))
        (rationalEq_of_eq (e1.eqSymm.eqTrans e2))
    have hrLHS : Γ ⊢[PRAAx] represents (add rDZ (natCode l)) (tDZ + ZT.ofNat (l * dZ)) dZ := by
      have ra := represents_add rDZ (natCode l) _ _ _ _ hrDZ (natCode_represents l)
      have ea := ZT.toZ_eq ra
      apply ZT.derive
      simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at ea ⊢
      linear_combination ea
    have hrRHS : Γ ⊢[PRAAx] represents (multiply vs rDA) (ZT.ofNat v * tDA) (s * dDA) :=
      represents_multiply vs rDA _ _ _ _ hvs_rep (represents_self rDA)
    have hEq_zt := zt_eq_of_rationalEq_repr hrLHS hrRHS hTrEq
    have eEq := ZT.toZ_eq hEq_zt
    have hScaled : Γ ⊢[PRAAx] zle
        (ZT.ofNat dDA * (ZT.ofNat (s * dE) * (tDZ + ZT.ofNat (l * dZ))))
        (ZT.ofNat dDA * (ZT.ofNat (v * dZ) * tE)) := by
      refine zle_of_comb (Groth.ι (Q.mk Γ (v * dZ)) * zsl hLe_zle) ?_
        (nn_mul (nn_term (v * dZ)) (nn_zsl hLe_zle))
      rw [zsl_def]; zsimp
      simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at eEq ⊢
      linear_combination -Groth.ι (Q.mk Γ dE) * eEq
    exact zt_mul_cancel_left_le hdDA hScaled
  have hE_upper : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 6)) * tE)
      (ZT.ofNat (pw b (num 6) * k * dE + s * dE)) := by
    have hUp := matrix_greedy_energy_upper G₂ A Ck Qproj b k s m hG₂sym hG₂pos hASA hCk hQ hCkQ hb1 hk hTrCk hDelta
    have hrL : Γ ⊢[PRAAx] represents (multiply (natCode (pw b (num 6))) rE)
        (ZT.ofNat (pw b (num 6)) * tE) dE := by
      have rm : Γ ⊢[PRAAx] _ := represents_multiply (natCode (pw b (num 6))) rE _ _ _ _
        (natCode_represents (pw b (num 6))) (represents_self rE)
      have em := ZT.toZ_eq rm
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, Q.mk_mul, map_one, map_mul] at em ⊢
      linear_combination em
    have hz := zle_of_rationalLE_repr hrL (natCode_represents _) hdE (le_refl one) hUp
    refine zle_of_comb (zsl hz) ?_ (nn_zsl hz)
    rw [zsl_def]; zsimp
    simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_one, Q.mk_add, Q.mk_mul, map_one, map_add, map_mul]
    ring
  exact greedy_gain_199_200 v s a₀ b K l k dZ dE tZ2 tDZ tE hb hv hs ha0_le hK hl hdZ hdE
    hZ2 hDZ hE_lower hE_upper

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

-- Axiom audits
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.hsNormSq_nonneg_of_psd
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.hsNormSq_nonneg
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.hsNormSq_unitary_left
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.hsNormSq_left_projector_le
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.hsNormSq_right_projector_le
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.trace_self_adjoint_cauchy_schwarz
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.trace_sq_compression_le
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.trace_quad_le_projector
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.trace_centered_sq_eq
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.matrix_orbit_cauchy_schwarz
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.matrix_orbit_step_gain
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.matrix_greedy_complement_lower
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.matrix_greedy_energy_contraction
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.matrix_greedy_energy_upper
#print axioms LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities.matrix_greedy_step_199_200

