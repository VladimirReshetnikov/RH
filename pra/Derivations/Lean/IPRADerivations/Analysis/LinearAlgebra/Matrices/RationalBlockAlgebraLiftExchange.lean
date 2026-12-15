import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeFloor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix

/-!
# K-Linear Hermitian Adjoints, Quadratic Projector Envelopes, Lift-Chain Exchange, and Local Floors

General rational linear algebra module (outside `GRH/`) unifying `RationalBlockAlgebraDeterminant`,
`RationalLiftChainExchange`, `RationalMetricTraceInequalities`, `RationalDeterminantPrimeFloor`,
`RationalDeterminantGramMatrix`, and `RationalLocalOptimalCarry`:

1. **Section 1 — `K`-Linear Hermitian Metric Adjoint (`blockHermAdjoint`) and Trace-Form Adjoint**:
   - Defines `blockHermAdjoint T G₁ G₂ A v₁ v₂ h := G₂⁻¹ (A^* G₁)`, proves trace-form inverse
     factorizations (`ratInv_blockMetric`, `ratInv_traceForm`), the identification
     `rectMetricAdjoint (traceForm T G₁ v₁ h) (traceForm T G₂ v₂ h) A = blockHermAdjoint T G₁ G₂ A`,
     closure under `isBlockAlgMat`, intertwining `G₂ · A^† = A^* · G₁`, anti-multiplicativity,
     involution on `isBlockHermitian` metrics, and the self-adjointness characterization.
2. **Section 2 — Projector Trace, `K`-Linear Projectors, and Quadratic Envelope `B = 2D - D²`**:
   - Proves complement projector trace `tr(I_m - P) = m - r`, `K`-linearity of both `P` and `I - P`
     on block-`∗`-Hermitian trace-form metrics (`orthProjector_traceForm_blockAlgMat`),
     `G₁`-self-adjointness of `A A^†`, projector absorption `A^† P = A^†`, `P (A A^†) = A A^†`,
     the quadratic envelope `quadEnvelope D m := 2D - D²`, `quadEnvelope_trace_le_projector`
     (`tr(Q (2D - D²)) ≤ tr(Q P)`), the Frobenius-error trace identity
     `quadEnvelope_trace_eq_gram_error`, and the combined rank lower bounds
     `metricProjector_quadEnvelope_rank_lower_bound` and `traceForm_quadEnvelope_rank_lower_bound`.
3. **Section 3 — `K`-Linear Lift-Chain Exchange with Norm-Determinants (`det(T₀)^{v₀}` Cancelled)**:
   - Defines `algNormBody`, transports `ratProd` / `valSum` of `detBody` to `algNormBody`, and proves
     `determinant_blockAlg_lift_chain_exchange`, `val_determinant_blockAlg_lift_chain_exchange`,
     `determinant_blockAlg_good_subspace_lift_chain_exchange`, and
     `val_determinant_blockAlg_good_subspace_lift_chain_exchange`.
4. **Section 4 — `p`-Local `K`-Hermitian Determinant and Lattice Valuation Floors**:
   - Proves `integralRect_traceForm`, `val_algNorm_two_sided_floor`,
     `val_algNorm_traceForm_gram_floor`, `val_algNorm_traceForm_pullback_floor`, and
     `val_algNorm_traceForm_ge_two_rowLatticeVal` (bounding rectangular `B` by `2 rowLatticeVal`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalBlockAlgebraLiftExchange

open_ipra
open LeanProofs.IPRA (one two inst2 subst_inst2)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_add natCode_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic
  (add multiply negative recode represents add_guard multiply_guard negative_guard recode_guard
    negative_value recode_value subst_add subst_multiply subst_negative subst_recode)
open RationalAlgebra
  (add_congr multiply_congr negative_congr add_commutative multiply_commutative multiply_associative
    add_associative multiply_negative positive_product)
open RationalArgmin
  (rationalLE rationalEq subst_rationalLE subst_rationalEq rationalLE_congr rationalEq_congr
    denominator_positive)
open RationalDivision
  (subtract reciprocal subst_subtract
    rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
    rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr rationalEq_subtract_congr
    subtract_self add_zero_left add_zero_right
    multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
    multiply_reciprocal_left)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalFiniteSum (canonical_equal)
open RationalLocalExceptional (matInv_unique matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right)
open RationalLocalInversion
  (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right
    scaleMat_scaleMat scaleMat_one)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalMatrixAlgebra
  (identityMat subst_identityMat
    matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr subst_matEq
    matMul subst_matMul matMul_congr matMul_congr_left matMul_congr_right
    matMul_assoc matMul_id_left matMul_id_right
    integralRect integralRect_congr_matEq integralRect_matMul integralRect_identityMat
    matEq_matMul_product determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat)
open RationalBlockTriangular
  (zeroMat subst_zeroMat matNeg subst_matNeg matAdd subst_matAdd
    matMul_zero_left matMul_zero_right transpose_identityMat determinant_transpose)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix gram_matrix_floor)
open RationalMatrixProductDeterminant (product)
open RationalPositiveDefiniteInverse
  (ratInv subst_ratInv ratInv_mul_right ratInv_mul_left ratInv_nonzero_det ratInv_congr_matEq
    ratInv_transpose ratInv_symmetric ratInv_matMul
    symmetric_to_matEq_transpose symmetric_of_matEq_transpose
    rationalLE_of_rationalEq rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matSub_congr_matEq matSub_zero_right matSub_self
    matMul_sub_left matMul_sub_right transpose_scaleMat
    matTrace subst_matTrace matTrace_congr_matEq matTrace_id matTrace_add matTrace_scale
    matTrace_neg matTrace_sub matTrace_mul_cyclic
    metricGram subst_metricGram metricProjector metricComplementProjector
    metricProjector_mul_V metricProjector_idempotent metricProjector_self_adjoint metricProjector_trace
    metricAdjoint metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities
  (rectMetricAdjoint subst_rectMetricAdjoint
    rectMetricAdjoint_eq_metricAdjoint rectMetricAdjoint_congr_matEq
    rectMetricAdjoint_add rectMetricAdjoint_neg rectMetricAdjoint_sub rectMetricAdjoint_scale
    rectMetricAdjoint_invol rectMetricAdjoint_mul
    selfAdjoint_congr_matEq selfAdjoint_id selfAdjoint_sub selfAdjoint_scale
    orthProjector orthProjector_metricProjector orthProjector_complement
    trace_quad_le_projector)
open RationalKroneckerProduct
  (matKron subst_matKron matKron_congr_matEq matMul_congr_matEq
    ratInv_matKron nonzero_determinant_matKron integralRect_matKron)
open RationalStarAlgebraTraceForm
  (algNorm subst_algNorm isRatAlg isCommRatAlg isStarAlg basisTraceGram
    blockMetric subst_blockMetric traceForm subst_traceForm starAdjoint subst_starAdjoint
    determinant_blockMetric determinant_traceForm traceForm_pullback_starAdjoint)
open RationalBlockAlgebraDeterminant
  (isRatField subst_isRatField isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_congr_matEq
    isBlockAlgMat_congr_dims isBlockAlgMat_id isBlockAlgMat_sub isBlockAlgMat_scale
    isBlockAlgMat_matMul isBlockAlgMat_ratInv isBlockAlgMat_starAdjoint
    isBlockHermitian subst_isBlockHermitian traceForm_symmetric_of_blockHermitian
    isBlockAlgMat_metricProjector_traceForm
    blockAlgDetCoords subst_blockAlgDetCoords
    determinant_eq_algNorm_blockAlgDet val_determinant_eq_val_algNorm
    determinant_traceForm_blockAlgMat val_determinant_traceForm_blockAlgMat
    val_determinant_traceForm_gram_blockAlgMat)
open RationalLiftChainExchange
  (inst1 subst_inst1
    detBody subst_detBody inst2_detBody ratProd subst_ratProd valSum subst_valSum
    ratProd_congr_bounded valSum_congr_bounded
    LiftTriangle triAlpha triMu triLam triKappa nodeBasis
    LiftTriangleValid nodeGram detStemBody
    determinant_lift_chain_exchange val_determinant_lift_chain_exchange
    determinant_good_subspace_lift_chain_exchange val_determinant_good_subspace_lift_chain_exchange)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalPrimeValuation
  (nonzero subst_nonzero value subst_value congr_value value_multiply value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalLocalLattice (hasFullColRank rowLatticeVal integralMatrix_product_of_matMul)
open RationalLocalOptimalCarry (determinant_quadForm_ge_two_rowLatticeVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Basic Helpers -/

@[simp] private theorem subst_one' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

@[simp] private theorem subst_two' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (two : PTm n) = two := by
  simp only [two, one, PTm.subst_succ, PTm.subst_zero]

private theorem subst_succ_eq_shift (t : PTm n) :
    Syn.subst (fun i => var i.succ) t = Syn.shift t := rfl

private theorem up_var_zero {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.up σ 0 = var 0 := by
  simp only [Syn.up_zero]

private theorem subst_up_shift'' {l : ℕ} (σ : Fin n → PTm l) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) :=
  subst_up_shift' σ t

private theorem nonzero_power {a : PTm n} (k : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero (power a k) :=
  (value_power two a k prime_two ha).andE₁

private theorem nonzero_multiply {a b : PTm n}
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] nonzero (multiply a b) :=
  (value_multiply two a b prime_two ha hb).andE₁

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (RationalPrimeValuation.value_of_representation two scalarOne one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl one) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one)
    (LeanProofs.IPRA.Analysis.RationalIntegerNormalization.normalize_preserves_value
      (ZT.ofNat one) one (le_refl one))).andE₁

private theorem power_congr_eq {a a' k k' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] power a k ≐ power a' k' := by
  ipra_congr (power (var 0) (var 1) : PTm 2) with [ha, hk] using [subst_power]

private theorem ratEq_mul_assoc_swap (a b c : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply a (multiply b c)) (multiply b (multiply a c)) :=
  rationalEq_trans (rationalEq_of_eq (multiply_associative a b c).eqSymm)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq (multiply_commutative a b))
        (rationalEq_refl c))
      (rationalEq_of_eq (multiply_associative b a c)))

theorem ratEq_cancel_left (c a b : PTm n)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] rationalEq (multiply c a) (multiply c b)) :
    Γ ⊢[PRAAx] rationalEq a b := by
  have h1 := rationalEq_multiply_congr (rationalEq_refl (reciprocal c)) h
  have hL : Γ ⊢[PRAAx] rationalEq (multiply (reciprocal c) (multiply c a)) a :=
    rationalEq_trans (rationalEq_of_eq (multiply_associative (reciprocal c) c a).eqSymm)
      (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_of_eq (multiply_reciprocal_left c hc)) (rationalEq_refl a))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left a)) (rationalEq_recode a)))
  have hR : Γ ⊢[PRAAx] rationalEq (multiply (reciprocal c) (multiply c b)) b :=
    rationalEq_trans (rationalEq_of_eq (multiply_associative (reciprocal c) c b).eqSymm)
      (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_of_eq (multiply_reciprocal_left c hc)) (rationalEq_refl b))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left b)) (rationalEq_recode b)))
  exact rationalEq_trans (rationalEq_symm hL) (rationalEq_trans h1 hR)

theorem ratInv_identityMat (m : PTm n) :
    Γ ⊢[PRAAx] matEq (ratInv (identityMat m) m) (identityMat m) m m := by
  have hDet : Γ ⊢[PRAAx] nonzero (determinant (identityMat m) m) :=
    nonzero_of_rationalEq scalar_one_nonzero (determinant_identityMat m)
  exact matInv_unique (identityMat m) (ratInv (identityMat m) m) (identityMat m) m
    (ratInv_mul_left (identityMat m) m hDet) (matMul_id_left (identityMat m) m m)

/-! ## Section 1: K-Linear Hermitian Metric Adjoint and Trace-Form Adjoint -/

/-- `K`-linear Hermitian metric adjoint of a `(v₁ h) × (v₂ h)` block matrix `A` with respect to
trace-form metrics `T G₁` on the source and `T G₂` on the target:
`blockHermAdjoint T G₁ G₂ A v₁ v₂ h := G₂⁻¹ (A^* G₁)`. -/
def blockHermAdjoint (T G₁ G₂ A v₁ v₂ h : PTm n) : PTm n :=
  matMul (ratInv G₂ (v₂ * h))
    (matMul (starAdjoint T A v₁ v₂ h) G₁ (v₂ * h) (v₁ * h) (v₁ * h))
    (v₂ * h) (v₂ * h) (v₁ * h)

@[simp] theorem subst_blockHermAdjoint {l : ℕ} (σ : Fin n → PTm l)
    (T G₁ G₂ A v₁ v₂ h : PTm n) :
    Syn.subst σ (blockHermAdjoint T G₁ G₂ A v₁ v₂ h) =
      blockHermAdjoint (Syn.subst σ T) (Syn.subst σ G₁) (Syn.subst σ G₂) (Syn.subst σ A)
        (Syn.subst σ v₁) (Syn.subst σ v₂) (Syn.subst σ h) := by
  simp only [blockHermAdjoint, subst_matMul, subst_ratInv, subst_starAdjoint, PTm.subst_mul]

theorem blockHermAdjoint_congr_matEq {T G₁ G₂ A A' v₁ v₂ h : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' (v₁ * h) (v₂ * h)) :
    Γ ⊢[PRAAx] matEq (blockHermAdjoint T G₁ G₂ A v₁ v₂ h) (blockHermAdjoint T G₁ G₂ A' v₁ v₂ h)
      (v₂ * h) (v₁ * h) := by
  unfold blockHermAdjoint starAdjoint
  have hAt : Γ ⊢[PRAAx] matEq (transpose A (v₁ * h) (v₂ * h)) (transpose A' (v₁ * h) (v₂ * h))
      (v₂ * h) (v₁ * h) := transpose_congr_matEq hA
  have hStar : Γ ⊢[PRAAx] matEq (starAdjoint T A v₁ v₂ h) (starAdjoint T A' v₁ v₂ h) (v₂ * h) (v₁ * h) :=
    matMul_congr_right _ (v₂ * h) (v₂ * h) (v₁ * h)
      (matMul_congr_left (blockMetric T v₁ h) (v₂ * h) (v₁ * h) (v₁ * h) hAt)
  exact matMul_congr_right (ratInv G₂ (v₂ * h)) (v₂ * h) (v₂ * h) (v₁ * h)
    (matMul_congr_left G₁ (v₂ * h) (v₁ * h) (v₁ * h) hStar)

theorem ratInv_blockMetric (T v h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] matEq (ratInv (blockMetric T v h) (v * h))
      (matKron (identityMat v) (ratInv T h) v v h h) (v * h) (v * h) := by
  have hId : Γ ⊢[PRAAx] nonzero (determinant (identityMat v) v) :=
    nonzero_of_rationalEq scalar_one_nonzero (determinant_identityMat v)
  exact matEq_trans (ratInv_matKron (identityMat v) T v h hId hT)
    (matKron_congr_matEq (ratInv_identityMat v) (matEq_refl (ratInv T h) h h))

theorem ratInv_traceForm (T G v h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hG : Γ ⊢[PRAAx] nonzero (determinant G (v * h))) :
    Γ ⊢[PRAAx] matEq (ratInv (traceForm T G v h) (v * h))
      (matMul (ratInv G (v * h)) (matKron (identityMat v) (ratInv T h) v v h h)
        (v * h) (v * h) (v * h))
      (v * h) (v * h) := by
  have hId : Γ ⊢[PRAAx] nonzero (determinant (identityMat v) v) :=
    nonzero_of_rationalEq scalar_one_nonzero (determinant_identityMat v)
  have hBM : Γ ⊢[PRAAx] nonzero (determinant (blockMetric T v h) (v * h)) :=
    nonzero_determinant_matKron (identityMat v) T v h hId hT
  exact matEq_trans (ratInv_matMul (blockMetric T v h) G (v * h) hBM hG)
    (matMul_congr_right (ratInv G (v * h)) (v * h) (v * h) (v * h) (ratInv_blockMetric T v h hT))

theorem rectMetricAdjoint_traceForm_eq_blockHermAdjoint (T G₁ G₂ A v₁ v₂ h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hG₂ : Γ ⊢[PRAAx] nonzero (determinant G₂ (v₂ * h))) :
    Γ ⊢[PRAAx] matEq
      (rectMetricAdjoint (traceForm T G₁ v₁ h) (traceForm T G₂ v₂ h) A (v₁ * h) (v₂ * h))
      (blockHermAdjoint T G₁ G₂ A v₁ v₂ h) (v₂ * h) (v₁ * h) := by
  unfold rectMetricAdjoint blockHermAdjoint starAdjoint
  let M₁ := v₁ * h
  let M₂ := v₂ * h
  let T₁ := blockMetric T v₁ h
  let Tinv := matKron (identityMat v₂) (ratInv T h) v₂ v₂ h h
  let G₂inv := ratInv G₂ M₂
  let At := transpose A M₁ M₂
  have p1 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (ratInv (traceForm T G₂ v₂ h) M₂) At M₂ M₂ M₁) (traceForm T G₁ v₁ h) M₂ M₁ M₁)
      (matMul (matMul (matMul G₂inv Tinv M₂ M₂ M₂) At M₂ M₂ M₁) (matMul T₁ G₁ M₁ M₁ M₁) M₂ M₁ M₁)
      M₂ M₁ :=
    matMul_congr_left (traceForm T G₁ v₁ h) M₂ M₁ M₁
      (matMul_congr_left At M₂ M₂ M₁ (ratInv_traceForm T G₂ v₂ h hT hG₂))
  have p2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul G₂inv Tinv M₂ M₂ M₂) At M₂ M₂ M₁) (matMul T₁ G₁ M₁ M₁ M₁) M₂ M₁ M₁)
      (matMul G₂inv (matMul (matMul Tinv At M₂ M₂ M₁) (matMul T₁ G₁ M₁ M₁ M₁) M₂ M₁ M₁) M₂ M₂ M₁)
      M₂ M₁ :=
    matEq_trans (matMul_congr_left (matMul T₁ G₁ M₁ M₁ M₁) M₂ M₁ M₁
        (matMul_assoc G₂inv Tinv At M₂ M₂ M₂ M₁))
      (matMul_assoc G₂inv (matMul Tinv At M₂ M₂ M₁) (matMul T₁ G₁ M₁ M₁ M₁) M₂ M₂ M₁ M₁)
  have p3 : Γ ⊢[PRAAx] matEq
      (matMul (matMul Tinv At M₂ M₂ M₁) (matMul T₁ G₁ M₁ M₁ M₁) M₂ M₁ M₁)
      (matMul (matMul Tinv (matMul At T₁ M₂ M₁ M₁) M₂ M₂ M₁) G₁ M₂ M₁ M₁) M₂ M₁ :=
    matEq_trans (matEq_symm (matMul_assoc (matMul Tinv At M₂ M₂ M₁) T₁ G₁ M₂ M₁ M₁ M₁))
      (matMul_congr_left G₁ M₂ M₁ M₁ (matMul_assoc Tinv At T₁ M₂ M₂ M₁ M₁))
  exact matEq_trans p1 (matEq_trans p2 (matMul_congr_right G₂inv M₂ M₂ M₁ p3))

theorem isBlockAlgMat_blockHermAdjoint (E uAlg C G₁ G₂ A v₁ v₂ h : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG₁ : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₁ v₁ h G₁)
    (hG₂ : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₂ v₂ h G₂)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ (v₂ * h)))
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₁ v₂ h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₂ v₁ h
      (blockHermAdjoint (basisTraceGram E C h) G₁ G₂ A v₁ v₂ h) := by
  have hC : Γ ⊢[PRAAx] isCommRatAlg E uAlg h := hS.andE₁
  have hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h := hC.andE₁
  have hStar : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₂ v₁ h (starAdjoint (basisTraceGram E C h) A v₁ v₂ h) :=
    isBlockAlgMat_starAdjoint hS hT hA
  have hInv : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₂ v₂ h (ratInv G₂ (v₂ * h)) :=
    isBlockAlgMat_ratInv hC hG₂ hG₂nz
  exact isBlockAlgMat_matMul hAlg hInv (isBlockAlgMat_matMul hAlg hStar hG₁)

theorem isBlockAlgMat_rectMetricAdjoint_traceForm (E uAlg C G₁ G₂ A v₁ v₂ h : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG₁ : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₁ v₁ h G₁)
    (hG₂ : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₂ v₂ h G₂)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ (v₂ * h)))
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₁ v₂ h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v₂ v₁ h
      (rectMetricAdjoint (traceForm (basisTraceGram E C h) G₁ v₁ h)
        (traceForm (basisTraceGram E C h) G₂ v₂ h) A (v₁ * h) (v₂ * h)) :=
  isBlockAlgMat_congr_matEq
    (matEq_symm (rectMetricAdjoint_traceForm_eq_blockHermAdjoint
      (basisTraceGram E C h) G₁ G₂ A v₁ v₂ h hT hG₂nz))
    (isBlockAlgMat_blockHermAdjoint E uAlg C G₁ G₂ A v₁ v₂ h hS hT hG₁ hG₂ hG₂nz hA)

theorem blockHermAdjoint_intertwine (T G₁ G₂ A v₁ v₂ h : PTm n)
    (hG₂ : Γ ⊢[PRAAx] nonzero (determinant G₂ (v₂ * h))) :
    Γ ⊢[PRAAx] matEq
      (matMul G₂ (blockHermAdjoint T G₁ G₂ A v₁ v₂ h) (v₂ * h) (v₂ * h) (v₁ * h))
      (matMul (starAdjoint T A v₁ v₂ h) G₁ (v₂ * h) (v₁ * h) (v₁ * h))
      (v₂ * h) (v₁ * h) := by
  let X := matMul (starAdjoint T A v₁ v₂ h) G₁ (v₂ * h) (v₁ * h) (v₁ * h)
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left X (v₂ * h) (v₂ * h) (v₁ * h) (ratInv_mul_right G₂ (v₂ * h) hG₂)
  exact matEq_trans (matEq_symm (matMul_assoc G₂ (ratInv G₂ (v₂ * h)) X (v₂ * h) (v₂ * h) (v₂ * h) (v₁ * h)))
    (matEq_trans p1 (matMul_id_left X (v₂ * h) (v₁ * h)))

theorem blockHermAdjoint_mul (T G₁ G₂ G₃ A B v₁ v₂ v₃ h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hG₂ : Γ ⊢[PRAAx] nonzero (determinant G₂ (v₂ * h)))
    (hG₃ : Γ ⊢[PRAAx] nonzero (determinant G₃ (v₃ * h))) :
    Γ ⊢[PRAAx] matEq
      (blockHermAdjoint T G₁ G₃ (matMul A B (v₁ * h) (v₂ * h) (v₃ * h)) v₁ v₃ h)
      (matMul (blockHermAdjoint T G₂ G₃ B v₂ v₃ h) (blockHermAdjoint T G₁ G₂ A v₁ v₂ h)
        (v₃ * h) (v₂ * h) (v₁ * h))
      (v₃ * h) (v₁ * h) := by
  let H₁ := traceForm T G₁ v₁ h
  let H₂ := traceForm T G₂ v₂ h
  let H₃ := traceForm T G₃ v₃ h
  have hH₂nz : Γ ⊢[PRAAx] nonzero (determinant H₂ (v₂ * h)) :=
    nonzero_of_rationalEq (nonzero_multiply (nonzero_power v₂ hT) hG₂) (determinant_traceForm T G₂ v₂ h)
  have pL := matEq_symm (rectMetricAdjoint_traceForm_eq_blockHermAdjoint T G₁ G₃
    (matMul A B (v₁ * h) (v₂ * h) (v₃ * h)) v₁ v₃ h hT hG₃)
  have pM := rectMetricAdjoint_mul H₁ H₂ H₃ A B (v₁ * h) (v₂ * h) (v₃ * h) hH₂nz
  have pR := matMul_congr_matEq
    (rectMetricAdjoint_traceForm_eq_blockHermAdjoint T G₂ G₃ B v₂ v₃ h hT hG₃)
    (rectMetricAdjoint_traceForm_eq_blockHermAdjoint T G₁ G₂ A v₁ v₂ h hT hG₂)
  exact matEq_trans pL (matEq_trans pM pR)

theorem blockHermAdjoint_invol (E uAlg C G₁ G₂ A v₁ v₂ h : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG₁ : Γ ⊢[PRAAx] isBlockHermitian E uAlg C v₁ h G₁)
    (hG₁nz : Γ ⊢[PRAAx] nonzero (determinant G₁ (v₁ * h)))
    (hG₂ : Γ ⊢[PRAAx] isBlockHermitian E uAlg C v₂ h G₂)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ (v₂ * h))) :
    Γ ⊢[PRAAx] matEq
      (blockHermAdjoint (basisTraceGram E C h) G₂ G₁
        (blockHermAdjoint (basisTraceGram E C h) G₁ G₂ A v₁ v₂ h) v₂ v₁ h)
      A (v₁ * h) (v₂ * h) := by
  let T₀ := basisTraceGram E C h
  let H₁ := traceForm T₀ G₁ v₁ h
  let H₂ := traceForm T₀ G₂ v₂ h
  have hSym₁ := traceForm_symmetric_of_blockHermitian E uAlg C v₁ h G₁ hS hG₁
  have hSym₂ := traceForm_symmetric_of_blockHermitian E uAlg C v₂ h G₂ hS hG₂
  have hH₁nz : Γ ⊢[PRAAx] nonzero (determinant H₁ (v₁ * h)) :=
    nonzero_of_rationalEq (nonzero_multiply (nonzero_power v₁ hT) hG₁nz) (determinant_traceForm T₀ G₁ v₁ h)
  have hH₂nz : Γ ⊢[PRAAx] nonzero (determinant H₂ (v₂ * h)) :=
    nonzero_of_rationalEq (nonzero_multiply (nonzero_power v₂ hT) hG₂nz) (determinant_traceForm T₀ G₂ v₂ h)
  have p1 := matEq_symm (rectMetricAdjoint_traceForm_eq_blockHermAdjoint T₀ G₂ G₁
    (blockHermAdjoint T₀ G₁ G₂ A v₁ v₂ h) v₂ v₁ h hT hG₁nz)
  have p2 := rectMetricAdjoint_congr_matEq (G₁ := H₂) (G₂ := H₁) (M := v₂ * h) (N := v₁ * h)
    (matEq_symm (rectMetricAdjoint_traceForm_eq_blockHermAdjoint T₀ G₁ G₂ A v₁ v₂ h hT hG₂nz))
  have p3 := rectMetricAdjoint_invol H₁ H₂ A (v₁ * h) (v₂ * h) hSym₁ hH₁nz hSym₂ hH₂nz
  exact matEq_trans p1 (matEq_trans p2 p3)

theorem selfAdjoint_traceForm_iff_blockHermAdjoint_self (T G A v h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hG : Γ ⊢[PRAAx] nonzero (determinant G (v * h))) :
    Γ ⊢[PRAAx] Fm.iff (RationalMetricTraceInequalities.selfAdjoint (traceForm T G v h) A (v * h))
      (matEq (blockHermAdjoint T G G A v v h) A (v * h) (v * h)) := by
  let H := traceForm T G v h
  let m := v * h
  have hHnz : Γ ⊢[PRAAx] nonzero (determinant H m) :=
    nonzero_of_rationalEq (nonzero_multiply (nonzero_power v hT) hG) (determinant_traceForm T G v h)
  have hBridge : Γ ⊢[PRAAx] matEq (metricAdjoint H A m) (blockHermAdjoint T G G A v v h) m m := by
    rw [← rectMetricAdjoint_eq_metricAdjoint]
    exact rectMetricAdjoint_traceForm_eq_blockHermAdjoint T G G A v v h hT hG
  refine .iffI (.impI ?_) (.impI ?_)
  · exact matEq_trans (matEq_symm hBridge.wk)
      (metricAdjoint_eq_of_self_adjoint H A m hHnz.wk Prf.hyp0)
  · have hMA : (matEq (blockHermAdjoint T G G A v v h) A m m :: Γ) ⊢[PRAAx]
        matEq (metricAdjoint H A m) A m m :=
      matEq_trans hBridge.wk Prf.hyp0
    have h1 := matMul_congr_right H m m m hMA
    have h2 : (matEq (blockHermAdjoint T G G A v v h) A m m :: Γ) ⊢[PRAAx]
        matEq (matMul H (metricAdjoint H A m) m m m) (matMul (transpose A m m) H m m m) m m := by
      unfold metricAdjoint
      have a1 : (matEq (blockHermAdjoint T G G A v v h) A m m :: Γ) ⊢[PRAAx] _ :=
        matMul_assoc H (matMul (ratInv H m) (transpose A m m) m m m) H m m m m
      have a2 : (matEq (blockHermAdjoint T G G A v v h) A m m :: Γ) ⊢[PRAAx] _ :=
        matMul_congr_left H m m m
          (matEq_trans (matEq_symm (matMul_assoc H (ratInv H m) (transpose A m m) m m m m))
            (matEq_trans (matMul_congr_left (transpose A m m) m m m (ratInv_mul_right H m hHnz.wk))
              (matMul_id_left (transpose A m m) m m)))
      exact matEq_trans (matEq_symm a1) a2
    exact matEq_trans (matEq_symm h1) h2

/-! ## Section 2: Projector Trace, K-Linear Projectors, and Quadratic Envelope `2D - D²` -/

theorem metricComplementProjector_trace (G V m r : PTm n)
    (hrm : Γ ⊢[PRAAx] le r m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] rationalEq (matTrace (metricComplementProjector G V m r) m)
      (natCode (monus m r)) := by
  let P := metricProjector G V m r
  have hSub : Γ ⊢[PRAAx] matTrace (metricComplementProjector G V m r) m ≐
      RationalDivision.subtract (matTrace (identityMat m) m) (matTrace P m) :=
    matTrace_sub (identityMat m) P m
  have hDiff : Γ ⊢[PRAAx] RationalDivision.subtract (matTrace (identityMat m) m) (matTrace P m) ≐
      RationalDivision.subtract (natCode m) (natCode r) :=
    RationalDivision.subtract_congr (matTrace_id m) (metricProjector_trace G V m r hGramNZ)
  have hm : Γ ⊢[PRAAx] m ≐ r + monus m r := eq_add_of_le hrm
  let nr := natCode r
  let nd := natCode (monus m r)
  have hSum : Γ ⊢[PRAAx] natCode m ≐ add nr nd :=
    (natCode_congr hm).eqTrans (natCode_add r (monus m r)).eqSymm
  have hSubAdd : Γ ⊢[PRAAx] RationalDivision.subtract (natCode m) nr ≐
      RationalDivision.subtract (add nr nd) nr :=
    RationalDivision.subtract_congr hSum (.eqRefl nr)
  have hCancelEq : Γ ⊢[PRAAx] RationalDivision.subtract (add nr nd) nr ≐ recode nd := by
    unfold RationalDivision.subtract
    exact (add_congr (add_commutative nr nd) (.eqRefl (negative nr))).eqTrans
      ((add_associative nd nr (negative nr)).eqTrans
        ((add_congr (.eqRefl nd) (subtract_self nr)).eqTrans (add_zero_right nd)))
  exact rationalEq_trans (rationalEq_of_eq (hSub.eqTrans (hDiff.eqTrans (hSubAdd.eqTrans hCancelEq))))
    (rationalEq_recode nd)

theorem orthProjector_traceForm_blockAlgMat (E uAlg C G Y v w h : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG : Γ ⊢[PRAAx] isBlockHermitian E uAlg C v h G)
    (hY : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v w h Y)
    (hDetS : Γ ⊢[PRAAx] nonzero (determinant
      (matMul (starAdjoint (basisTraceGram E C h) Y v w h)
        (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) (w * h))) :
    let H := traceForm (basisTraceGram E C h) G v h
    let P := metricProjector H Y (v * h) (w * h)
    let Q := metricComplementProjector H Y (v * h) (w * h)
    Γ ⊢[PRAAx] orthProjector H P (v * h) ⋏ orthProjector H Q (v * h) ⋏
      isBlockAlgMat E uAlg v v h P ⋏ isBlockAlgMat E uAlg v v h Q ⋏
      (matTrace P (v * h) ≐ natCode (w * h)) := by
  intro H P Q
  let T₀ := basisTraceGram E C h
  let S := matMul (starAdjoint T₀ Y v w h) (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)
  have hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h := hS.andE₁.andE₁
  have hPull : Γ ⊢[PRAAx] matEq (metricGram H Y (v * h) (w * h)) (traceForm T₀ S w h) (w * h) (w * h) :=
    traceForm_pullback_starAdjoint T₀ G Y v w h hT
  have hDetTS : Γ ⊢[PRAAx] nonzero (determinant (traceForm T₀ S w h) (w * h)) :=
    nonzero_of_rationalEq (nonzero_multiply (nonzero_power w hT) hDetS) (determinant_traceForm T₀ S w h)
  have hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram H Y (v * h) (w * h)) (w * h)) :=
    nonzero_of_rationalEq hDetTS (determinant_congr_matEq (metricGram H Y (v * h) (w * h))
      (traceForm T₀ S w h) (w * h) hPull)
  have hSym : Γ ⊢[PRAAx] symmetric H (v * h) :=
    traceForm_symmetric_of_blockHermitian E uAlg C v h G hS hG
  have hOrthP : Γ ⊢[PRAAx] orthProjector H P (v * h) := orthProjector_metricProjector H Y (v * h) (w * h) hSym hGramNZ
  have hOrthQ : Γ ⊢[PRAAx] orthProjector H Q (v * h) := orthProjector_complement hOrthP
  have hAlgP : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h P :=
    isBlockAlgMat_metricProjector_traceForm E uAlg C G Y v w h hS hT hG.andE₁ hY hDetS
  have hAlgQ : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h Q :=
    isBlockAlgMat_sub (isBlockAlgMat_id E uAlg v h hAlg) hAlgP
  have hTrP : Γ ⊢[PRAAx] matTrace P (v * h) ≐ natCode (w * h) :=
    metricProjector_trace H Y (v * h) (w * h) hGramNZ
  exact .andI hOrthP (.andI hOrthQ (.andI hAlgP (.andI hAlgQ hTrP)))

theorem selfAdjoint_mul_adjoint_right (G₁ G₂ A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint
      G₁ (matMul A (rectMetricAdjoint G₁ G₂ A M N) M N M) M := by
  unfold RationalMetricTraceInequalities.selfAdjoint rectMetricAdjoint
  let G₂inv := ratInv G₂ N
  let At := transpose A M N
  have hG₁T : Γ ⊢[PRAAx] matEq (transpose G₁ M M) G₁ M M := symmetric_to_matEq_transpose hG₁sym
  have hG₂invT : Γ ⊢[PRAAx] matEq (transpose G₂inv N N) G₂inv N N :=
    symmetric_to_matEq_transpose (ratInv_symmetric G₂ N hG₂sym hG₂nz)
  let B := matMul (matMul G₂inv At N N M) G₁ N M M
  have hBT : Γ ⊢[PRAAx] matEq (transpose B N M) (matMul (matMul G₁ A M M N) G₂inv M N N) M N := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_matMul (matMul G₂inv At N N M) G₁ N M M
    have t2 : Γ ⊢[PRAAx] _ := transpose_matMul G₂inv At N N M
    have t3 : Γ ⊢[PRAAx] matEq (matMul (transpose At N M) (transpose G₂inv N N) M N N)
        (matMul A G₂inv M N N) M N :=
      matMul_congr_matEq (transpose_transpose A M N) hG₂invT
    exact matEq_trans t1
      (matEq_trans (matMul_congr_matEq hG₁T (matEq_trans t2 t3))
        (matEq_symm (matMul_assoc G₁ A G₂inv M M N N)))
  have hR : Γ ⊢[PRAAx] matEq (matMul (transpose (matMul A B M N M) M M) G₁ M M M)
      (matMul (matMul (matMul (matMul G₁ A M M N) G₂inv M N N) At M N M) G₁ M M M) M M := by
    have u1 : Γ ⊢[PRAAx] _ := transpose_matMul A B M N M
    exact matMul_congr_left G₁ M M M (matEq_trans u1 (matMul_congr_matEq hBT (matEq_refl At N M)))
  have hL : Γ ⊢[PRAAx] matEq (matMul G₁ (matMul A B M N M) M M M)
      (matMul (matMul (matMul (matMul G₁ A M M N) G₂inv M N N) At M N M) G₁ M M M) M M := by
    have l1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc G₁ A B M M N M)
    have l2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul G₁ A M M N) (matMul G₂inv At N N M) G₁ M N M M
    have l3 : Γ ⊢[PRAAx] _ := matMul_congr_left G₁ M M M
      (matEq_symm (matMul_assoc (matMul G₁ A M M N) G₂inv At M N N M))
    exact matEq_trans l1 (matEq_trans (matEq_symm l2) l3)
  exact matEq_trans hL (matEq_symm hR)

theorem rectMetricAdjoint_mul_metricProjector (G₁ G₂ A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G₁ A M N) N)) :
    Γ ⊢[PRAAx] matEq
      (matMul (rectMetricAdjoint G₁ G₂ A M N) (metricProjector G₁ A M N) N M M)
      (rectMetricAdjoint G₁ G₂ A M N) N M := by
  let P := metricProjector G₁ A M N
  let G₂inv := ratInv G₂ N
  let At := transpose A M N
  let L := matMul G₂inv At N N M
  have hGP : Γ ⊢[PRAAx] matEq (matMul G₁ P M M M) (matMul (transpose P M M) G₁ M M M) M M :=
    metricProjector_self_adjoint G₁ A M N hG₁sym hGramNZ
  have hTP : Γ ⊢[PRAAx] matEq (matMul At (transpose P M M) N M M) At N M := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_matMul P A M M N
    have t2 := transpose_congr_matEq (metricProjector_mul_V G₁ A M N hGramNZ)
    exact matEq_trans (matEq_symm t1) t2
  have s1 : Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G₁ G₂ A M N) P N M M)
      (matMul L (matMul (transpose P M M) G₁ M M M) N M M) N M :=
    matEq_trans (matMul_assoc L G₁ P N M M M) (matMul_congr_right L N M M hGP)
  have s2 : Γ ⊢[PRAAx] matEq (matMul L (matMul (transpose P M M) G₁ M M M) N M M)
      (matMul (matMul G₂inv (matMul At (transpose P M M) N M M) N N M) G₁ N M M) N M :=
    matEq_trans (matEq_symm (matMul_assoc L (transpose P M M) G₁ N M M M))
      (matMul_congr_left G₁ N M M (matMul_assoc G₂inv At (transpose P M M) N N M M))
  have s3 : Γ ⊢[PRAAx] matEq
      (matMul (matMul G₂inv (matMul At (transpose P M M) N M M) N N M) G₁ N M M)
      (rectMetricAdjoint G₁ G₂ A M N) N M :=
    matMul_congr_left G₁ N M M (matMul_congr_right G₂inv N N M hTP)
  exact matEq_trans s1 (matEq_trans s2 s3)

theorem metricProjector_mul_adjoint_right (G₁ G₂ A M N : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G₁ A M N) N)) :
    Γ ⊢[PRAAx] matEq
      (matMul (metricProjector G₁ A M N) (matMul A (rectMetricAdjoint G₁ G₂ A M N) M N M) M M M)
      (matMul A (rectMetricAdjoint G₁ G₂ A M N) M N M) M M :=
  matEq_trans
    (matEq_symm (matMul_assoc (metricProjector G₁ A M N) A (rectMetricAdjoint G₁ G₂ A M N) M M N M))
    (matMul_congr_left (rectMetricAdjoint G₁ G₂ A M N) M N M (metricProjector_mul_V G₁ A M N hGramNZ))

/-- Quadratic projector envelope `2 D - D²` (`rh_global.tex` lines 102–109). -/
def quadEnvelope (D m : PTm n) : PTm n :=
  matSub (scaleMat (natCode two) D m m) (matMul D D m m m) m m

@[simp] theorem subst_quadEnvelope {l : ℕ} (σ : Fin n → PTm l) (D m : PTm n) :
    Syn.subst σ (quadEnvelope D m) = quadEnvelope (Syn.subst σ D) (Syn.subst σ m) := by
  simp only [quadEnvelope, subst_matSub, subst_scaleMat, subst_natCode, subst_two', subst_matMul]

theorem quadEnvelope_congr_matEq {D D' m : PTm n}
    (hD : Γ ⊢[PRAAx] matEq D D' m m) :
    Γ ⊢[PRAAx] matEq (quadEnvelope D m) (quadEnvelope D' m) m m :=
  matSub_congr_matEq (scaleMat_congr_matEq (rationalEq_refl (natCode two)) hD) (matMul_congr_matEq hD hD)

theorem quadEnvelope_selfAdjoint {G D m : PTm n}
    (hD : Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G D m) :
    Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G (quadEnvelope D m) m :=
  selfAdjoint_sub (selfAdjoint_scale hD) (RationalMetricTraceInequalities.selfAdjoint_sq hD)

theorem quadEnvelope_isBlockAlgMat {E uAlg v h D : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h)
    (hD : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h D) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h (quadEnvelope D (v * h)) :=
  isBlockAlgMat_sub (isBlockAlgMat_scale (natCode two) hD) (isBlockAlgMat_matMul hAlg hD hD)

theorem quadEnvelope_trace_le_projector (G Q Pi D m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPi : Γ ⊢[PRAAx] orthProjector G Pi m)
    (hD : Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G D m)
    (hPiD : Γ ⊢[PRAAx] matEq (matMul Pi D m m m) D m m) :
    Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul Q (quadEnvelope D m) m m m) m)
      (matTrace (matMul Q Pi m m m) m) :=
  trace_quad_le_projector G Q Pi D m hGsym hGpos hQ hPi hD hPiD

theorem quadEnvelope_trace_le_projector_global (G Pi D m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPi : Γ ⊢[PRAAx] orthProjector G Pi m)
    (hD : Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G D m)
    (hPiD : Γ ⊢[PRAAx] matEq (matMul Pi D m m m) D m m) :
    Γ ⊢[PRAAx] rationalLE (matTrace (quadEnvelope D m) m) (matTrace Pi m) := by
  have hId : Γ ⊢[PRAAx] orthProjector G (identityMat m) m :=
    .andI (matMul_id_left (identityMat m) m m) (selfAdjoint_id G m)
  have hQ := quadEnvelope_trace_le_projector G (identityMat m) Pi D m hGsym hGpos hId hPi hD hPiD
  have eL : Γ ⊢[PRAAx] matTrace (matMul (identityMat m) (quadEnvelope D m) m m m) m ≐
      matTrace (quadEnvelope D m) m :=
    matTrace_congr_matEq (matMul_id_left (quadEnvelope D m) m m)
  have eR : Γ ⊢[PRAAx] matTrace (matMul (identityMat m) Pi m m m) m ≐ matTrace Pi m :=
    matTrace_congr_matEq (matMul_id_left Pi m m)
  exact rationalLE_of_rationalEq (rationalEq_of_eq eL) (rationalEq_of_eq eR) hQ

theorem matTrace_scaleMat_mul_cyclic (A B s M N : PTm n) :
    Γ ⊢[PRAAx] matTrace (scaleMat s (matMul A B M N M) M M) M ≐
      matTrace (scaleMat s (matMul B A N M N) N N) N :=
  (matTrace_scale s (matMul A B M N M) M).eqTrans
    ((multiply_congr (.eqRefl s) (matTrace_mul_cyclic A B M N)).eqTrans
      (matTrace_scale s (matMul B A N M N) N).eqSymm)

theorem matTrace_scaleMat_mul_sq_cyclic (A B s M N : PTm n) :
    Γ ⊢[PRAAx] matTrace
        (matMul (scaleMat s (matMul A B M N M) M M) (scaleMat s (matMul A B M N M) M M) M M M) M ≐
      matTrace
        (matMul (scaleMat s (matMul B A N M N) N N) (scaleMat s (matMul B A N M N) N N) N N N) N := by
  let X := matMul A B M N M
  let Y := matMul B A N M N
  have hSX : Γ ⊢[PRAAx] matEq (matMul (scaleMat s X M M) (scaleMat s X M M) M M M)
      (scaleMat (multiply s s) (matMul X X M M M) M M) M M :=
    matEq_trans (scaleMat_mul_left s (scaleMat s X M M) X M M M)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) (scaleMat_mul_right s X X M M M))
        (scaleMat_scaleMat s s (matMul X X M M M) M M))
  have hSY : Γ ⊢[PRAAx] matEq (matMul (scaleMat s Y N N) (scaleMat s Y N N) N N N)
      (scaleMat (multiply s s) (matMul Y Y N N N) N N) N N :=
    matEq_trans (scaleMat_mul_left s (scaleMat s Y N N) Y N N N)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) (scaleMat_mul_right s Y Y N N N))
        (scaleMat_scaleMat s s (matMul Y Y N N N) N N))
  let BAB := matMul Y B N N M
  have hX2 : Γ ⊢[PRAAx] matEq (matMul X X M M M) (matMul A BAB M N M) M M :=
    matEq_trans (matMul_assoc A B X M N M M)
      (matMul_congr_right A M N M (matEq_symm (matMul_assoc B A B N M N M)))
  have hY2 : Γ ⊢[PRAAx] matEq (matMul BAB A N M N) (matMul Y Y N N N) N N :=
    matMul_assoc Y B A N N M N
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul X X M M M) M ≐ matTrace (matMul Y Y N N N) N :=
    (matTrace_congr_matEq hX2).eqTrans
      ((matTrace_mul_cyclic A BAB M N).eqTrans (matTrace_congr_matEq hY2))
  exact (matTrace_congr_matEq hSX).eqTrans
    ((matTrace_scale (multiply s s) (matMul X X M M M) M).eqTrans
      ((multiply_congr (.eqRefl _) hCyc).eqTrans
        ((matTrace_scale (multiply s s) (matMul Y Y N N N) N).eqSymm.eqTrans
          (matTrace_congr_matEq (matEq_symm hSY)))))

theorem quadEnvelope_trace_eq_gram_error_general (A B s M N : PTm n) :
    let D := scaleMat s (matMul A B M N M) M M
    let G_op := scaleMat s (matMul B A N M N) N N
    Γ ⊢[PRAAx] rationalEq (matTrace (quadEnvelope D M) M)
      (subtract (natCode N)
        (matTrace (matMul (matSub G_op (identityMat N) N N)
          (matSub G_op (identityMat N) N N) N N N) N)) := by
  intro D G_op
  let t1 := matTrace G_op N
  let t2 := matTrace (matMul G_op G_op N N N) N
  let tN := natCode N
  let Qdiff := matSub G_op (identityMat N) N N
  have hLHS : Γ ⊢[PRAAx] matTrace (quadEnvelope D M) M ≐
      subtract (multiply (natCode two) t1) t2 := by
    have s1 : Γ ⊢[PRAAx] matTrace (quadEnvelope D M) M ≐
        subtract (matTrace (scaleMat (natCode two) D M M) M) (matTrace (matMul D D M M M) M) :=
      matTrace_sub (scaleMat (natCode two) D M M) (matMul D D M M M) M
    have s2 : Γ ⊢[PRAAx] matTrace (scaleMat (natCode two) D M M) M ≐ multiply (natCode two) t1 :=
      (matTrace_scale (natCode two) D M).eqTrans
        (multiply_congr (.eqRefl (natCode two)) (matTrace_scaleMat_mul_cyclic A B s M N))
    have s3 : Γ ⊢[PRAAx] matTrace (matMul D D M M M) M ≐ t2 :=
      matTrace_scaleMat_mul_sq_cyclic A B s M N
    exact s1.eqTrans (RationalDivision.subtract_congr s2 s3)
  have hQdiff2 : Γ ⊢[PRAAx] matEq (matMul Qdiff Qdiff N N N)
      (matSub (matSub (matMul G_op G_op N N N) G_op N N) (matSub G_op (identityMat N) N N) N N) N N := by
    have d1 : Γ ⊢[PRAAx] _ := matMul_sub_right Qdiff G_op (identityMat N) N N N
    have d2L : Γ ⊢[PRAAx] matEq (matMul Qdiff G_op N N N) (matSub (matMul G_op G_op N N N) G_op N N) N N :=
      matEq_trans (matMul_sub_left G_op (identityMat N) G_op N N N)
        (matSub_congr_matEq (matEq_refl (matMul G_op G_op N N N) N N) (matMul_id_left G_op N N))
    have d2R : Γ ⊢[PRAAx] matEq (matMul Qdiff (identityMat N) N N N) (matSub G_op (identityMat N) N N) N N :=
      matEq_trans (matMul_sub_left G_op (identityMat N) (identityMat N) N N N)
        (matSub_congr_matEq (matMul_id_right G_op N N) (matMul_id_left (identityMat N) N N))
    exact matEq_trans d1 (matSub_congr_matEq d2L d2R)
  have hRHS_tr : Γ ⊢[PRAAx] matTrace (matMul Qdiff Qdiff N N N) N ≐
      subtract (subtract t2 t1) (subtract t1 tN) := by
    have tr1 : Γ ⊢[PRAAx] _ := matTrace_congr_matEq hQdiff2
    have tr2 : Γ ⊢[PRAAx] _ :=
      matTrace_sub (matSub (matMul G_op G_op N N N) G_op N N) (matSub G_op (identityMat N) N N) N
    have tr3 : Γ ⊢[PRAAx] _ :=
      RationalDivision.subtract_congr (matTrace_sub (Γ := Γ) (matMul G_op G_op N N N) G_op N)
        ((matTrace_sub (Γ := Γ) G_op (identityMat N) N).eqTrans
          (RationalDivision.subtract_congr (.eqRefl t1) (matTrace_id N)))
    exact tr1.eqTrans (tr2.eqTrans tr3)
  have hRHS : Γ ⊢[PRAAx] subtract tN (matTrace (matMul Qdiff Qdiff N N N) N) ≐
      subtract tN (subtract (subtract t2 t1) (subtract t1 tN)) :=
    RationalDivision.subtract_congr (.eqRefl tN) hRHS_tr
  have hCan : Γ ⊢[PRAAx] subtract (multiply (natCode two) t1) t2 ≐
      subtract tN (subtract (subtract t2 t1) (subtract t1 tN)) := by
    have rt1 := represents_self (Γ := Γ) t1
    have rt2 := represents_self (Γ := Γ) t2
    have rtN := represents_self (Γ := Γ) tN
    have rLHS := represents_add (multiply (natCode two) t1) (negative t2) _ _ _ _
      (represents_multiply (natCode two) t1 _ _ _ _ (natCode_represents two) rt1)
      (represents_negative t2 _ _ rt2)
    have rDiff21 := represents_add t2 (negative t1) _ _ _ _ rt2 (represents_negative t1 _ _ rt1)
    have rDiff1N := represents_add t1 (negative tN) _ _ _ _ rt1 (represents_negative tN _ _ rtN)
    have rInner := represents_add (subtract t2 t1) (negative (subtract t1 tN)) _ _ _ _
      rDiff21 (represents_negative _ _ _ rDiff1N)
    have rRHS := represents_add tN (negative (subtract (subtract t2 t1) (subtract t1 tN))) _ _ _ _
      rtN (represents_negative _ _ _ rInner)
    refine canonical_equal _ _ _ _ _ _ (add_guard _ _) (add_guard _ _) rLHS rRHS
      (by ipra_pos with [denominator_positive t1, denominator_positive t2, le_refl (one : PTm n)])
      (by ipra_pos with [denominator_positive t1, denominator_positive t2, denominator_positive tN]) ?_
    apply ZT.derive
    simp only [two, one, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat,
      Q.mk_mul, map_mul, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    ring
  exact rationalEq_of_eq (hLHS.eqTrans (hCan.eqTrans hRHS.eqSymm))

theorem metricProjector_quadEnvelope_rank_lower_bound (G₁ G₂ Q₀ A s M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N))
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G₁ A M N) N))
    (hQ₀ : Γ ⊢[PRAAx] orthProjector G₁ Q₀ M) :
    let Adag := rectMetricAdjoint G₁ G₂ A M N
    let D := scaleMat s (matMul A Adag M N M) M M
    let G_op := scaleMat s (matMul Adag A N M N) N N
    let P := metricProjector G₁ A M N
    Γ ⊢[PRAAx]
      rationalLE (matTrace (matMul Q₀ (quadEnvelope D M) M M M) M)
        (matTrace (matMul Q₀ P M M M) M) ⋏
      rationalEq (matTrace (quadEnvelope D M) M)
        (subtract (natCode N)
          (matTrace (matMul (matSub G_op (identityMat N) N N)
            (matSub G_op (identityMat N) N N) N N N) N)) := by
  intro Adag D G_op P
  have hDSA : Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint G₁ D M :=
    selfAdjoint_scale (selfAdjoint_mul_adjoint_right G₁ G₂ A M N hG₁sym hG₂sym hG₂nz)
  have hP : Γ ⊢[PRAAx] orthProjector G₁ P M := orthProjector_metricProjector G₁ A M N hG₁sym hGramNZ
  have hPD : Γ ⊢[PRAAx] matEq (matMul P D M M M) D M M :=
    matEq_trans (scaleMat_mul_left s P (matMul A Adag M N M) M M M)
      (scaleMat_congr_matEq (rationalEq_refl s) (metricProjector_mul_adjoint_right G₁ G₂ A M N hGramNZ))
  exact .andI (quadEnvelope_trace_le_projector G₁ Q₀ P D M hG₁sym hG₁pos hQ₀ hP hDSA hPD)
    (quadEnvelope_trace_eq_gram_error_general A Adag s M N)

theorem traceForm_quadEnvelope_rank_lower_bound (E uAlg C G₁ G₂ Q₀ Y s v w h : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG₁ : Γ ⊢[PRAAx] isBlockHermitian E uAlg C v h G₁)
    (hG₁pos : Γ ⊢[PRAAx] positivePivots (traceForm (basisTraceGram E C h) G₁ v h) (v * h))
    (hG₂ : Γ ⊢[PRAAx] isBlockHermitian E uAlg C w h G₂)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ (w * h)))
    (hY : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v w h Y)
    (hDetS : Γ ⊢[PRAAx] nonzero (determinant
      (matMul (starAdjoint (basisTraceGram E C h) Y v w h)
        (matMul G₁ Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) (w * h)))
    (hQ₀ : Γ ⊢[PRAAx] orthProjector (traceForm (basisTraceGram E C h) G₁ v h) Q₀ (v * h)) :
    let T₀ := basisTraceGram E C h
    let H₁ := traceForm T₀ G₁ v h
    let H₂ := traceForm T₀ G₂ w h
    let Ydag := rectMetricAdjoint H₁ H₂ Y (v * h) (w * h)
    let D := scaleMat s (matMul Y Ydag (v * h) (w * h) (v * h)) (v * h) (v * h)
    let G_op := scaleMat s (matMul Ydag Y (w * h) (v * h) (w * h)) (w * h) (w * h)
    let P := metricProjector H₁ Y (v * h) (w * h)
    Γ ⊢[PRAAx]
      isBlockAlgMat E uAlg w v h Ydag ⋏
      isBlockAlgMat E uAlg v v h (quadEnvelope D (v * h)) ⋏
      isBlockAlgMat E uAlg w w h G_op ⋏
      isBlockAlgMat E uAlg v v h P ⋏
      rationalLE (matTrace (matMul Q₀ (quadEnvelope D (v * h)) (v * h) (v * h) (v * h)) (v * h))
        (matTrace (matMul Q₀ P (v * h) (v * h) (v * h)) (v * h)) ⋏
      rationalEq (matTrace (quadEnvelope D (v * h)) (v * h))
        (subtract (natCode (w * h))
          (matTrace (matMul (matSub G_op (identityMat (w * h)) (w * h) (w * h))
            (matSub G_op (identityMat (w * h)) (w * h) (w * h)) (w * h) (w * h) (w * h)) (w * h))) := by
  intro T₀ H₁ H₂ Ydag D G_op P
  have hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h := hS.andE₁.andE₁
  have hH₁sym : Γ ⊢[PRAAx] symmetric H₁ (v * h) :=
    traceForm_symmetric_of_blockHermitian E uAlg C v h G₁ hS hG₁
  have hH₂sym : Γ ⊢[PRAAx] symmetric H₂ (w * h) :=
    traceForm_symmetric_of_blockHermitian E uAlg C w h G₂ hS hG₂
  have hH₂nz : Γ ⊢[PRAAx] nonzero (determinant H₂ (w * h)) :=
    nonzero_of_rationalEq (nonzero_multiply (nonzero_power w hT) hG₂nz) (determinant_traceForm T₀ G₂ w h)
  let S := matMul (starAdjoint T₀ Y v w h) (matMul G₁ Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)
  have hPull : Γ ⊢[PRAAx] matEq (metricGram H₁ Y (v * h) (w * h)) (traceForm T₀ S w h) (w * h) (w * h) :=
    traceForm_pullback_starAdjoint T₀ G₁ Y v w h hT
  have hDetTS : Γ ⊢[PRAAx] nonzero (determinant (traceForm T₀ S w h) (w * h)) :=
    nonzero_of_rationalEq (nonzero_multiply (nonzero_power w hT) hDetS) (determinant_traceForm T₀ S w h)
  have hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram H₁ Y (v * h) (w * h)) (w * h)) :=
    nonzero_of_rationalEq hDetTS (determinant_congr_matEq (metricGram H₁ Y (v * h) (w * h))
      (traceForm T₀ S w h) (w * h) hPull)
  have hYdagAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg w v h Ydag :=
    isBlockAlgMat_rectMetricAdjoint_traceForm E uAlg C G₁ G₂ Y v w h hS hT hG₁.andE₁ hG₂.andE₁ hG₂nz hY
  have hDAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h D :=
    isBlockAlgMat_scale s (isBlockAlgMat_matMul hAlg hY hYdagAlg)
  have hQuadAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h (quadEnvelope D (v * h)) :=
    quadEnvelope_isBlockAlgMat hAlg hDAlg
  have hGopAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg w w h G_op :=
    isBlockAlgMat_scale s (isBlockAlgMat_matMul hAlg hYdagAlg hY)
  have hPAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h P :=
    isBlockAlgMat_metricProjector_traceForm E uAlg C G₁ Y v w h hS hT hG₁.andE₁ hY hDetS
  have hEnv := metricProjector_quadEnvelope_rank_lower_bound H₁ H₂ Q₀ Y s (v * h) (w * h)
    hH₁sym hG₁pos hH₂sym hH₂nz hGramNZ hQ₀
  exact .andI hYdagAlg (.andI hQuadAlg (.andI hGopAlg (.andI hPAlg hEnv)))

/-! ## Section 3: K-Linear Lift-Chain Exchange with Norm-Determinants -/

/-- `algNormBody A E uAlg v h` maps `(r, x)` to `N_{K/Q}(det_K(A(r, x)))`. -/
def algNormBody (A : PTm 2) (E uAlg v h : PTm 1) : PTm 2 :=
  algNorm (inst1 E (var 1)) (inst1 h (var 1))
    (blockAlgDetCoords (inst1 uAlg (var 1)) A (inst1 v (var 1)) (inst1 h (var 1)))

@[simp] theorem subst_algNormBody {l : ℕ} (σ : Fin 2 → PTm l)
    (A : PTm 2) (E uAlg v h : PTm 1) :
    Syn.subst σ (algNormBody A E uAlg v h) =
      algNorm (inst1 E (Syn.subst σ (var 1))) (inst1 h (Syn.subst σ (var 1)))
        (blockAlgDetCoords (inst1 uAlg (Syn.subst σ (var 1))) (Syn.subst σ A)
          (inst1 v (Syn.subst σ (var 1))) (inst1 h (Syn.subst σ (var 1)))) := by
  simp only [algNormBody, subst_algNorm, subst_blockAlgDetCoords, subst_inst1]

@[simp] theorem inst2_algNormBody (A : PTm 2) (E uAlg v h : PTm 1) (r x : PTm n) :
    inst2 (algNormBody A E uAlg v h) r x =
      algNorm (inst1 E x) (inst1 h x)
        (blockAlgDetCoords (inst1 uAlg x) (inst2 A r x) (inst1 v x) (inst1 h x)) := by
  simp only [inst2, subst_algNormBody, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]

theorem ratProd_detBody_eq_algNormBody (A : PTm 2) (E uAlg d v h : PTm 1) (N x : PTm n)
    (hDim : Γ ⊢[PRAAx] inst1 d x ≐ inst1 v x * inst1 h x)
    (hF : Γ ⊢[PRAAx] isRatField (inst1 E x) (inst1 uAlg x) (inst1 h x))
    (hh : Γ ⊢[PRAAx] le one (inst1 h x))
    (hBlock : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      isBlockAlgMat (inst1 E (Syn.shift x)) (inst1 uAlg (Syn.shift x))
        (inst1 v (Syn.shift x)) (inst1 v (Syn.shift x)) (inst1 h (Syn.shift x))
        (inst2 A (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalEq (ratProd (detBody A d) N x) (ratProd (algNormBody A E uAlg v h) N x) := by
  refine ratProd_congr_bounded (detBody A d) (algNormBody A E uAlg v h) N x x (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let x₁ := Syn.shift x
  have hDim₁ : Δ ⊢[PRAAx] inst1 d x₁ ≐ inst1 v x₁ * inst1 h x₁ := by
    simpa only [Δ, x₁, Fm.shift, Fm.subst_eq, subst_inst1, PTm.subst_mul, subst_succ_eq_shift] using hDim.shift.wk
  have hF₁ : Δ ⊢[PRAAx] isRatField (inst1 E x₁) (inst1 uAlg x₁) (inst1 h x₁) := by
    simpa only [Δ, x₁, Fm.shift, subst_isRatField, subst_inst1, subst_succ_eq_shift] using hF.shift.wk
  have hh₁ : Δ ⊢[PRAAx] le one (inst1 h x₁) := by
    simpa only [Δ, x₁, Fm.shift, subst_le, subst_one', subst_inst1, subst_succ_eq_shift] using hh.shift.wk
  have hBA₁ : Δ ⊢[PRAAx] _ := (hBlock.shift.wk : Δ ⊢[PRAAx] _).allE (var 0)
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_isBlockAlgMat, subst_inst1,
    subst_inst2, Syn.subst_var, up_var_zero, subst_up_shift'', Syn.inst_zero,
    Syn.subst_inst_shift, subst_succ_eq_shift] at hBA₁
  have hBA := hBA₁.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
  rw [inst2_detBody, inst2_algNormBody]
  have eDim : Δ ⊢[PRAAx] rationalEq (determinant (inst2 A (var 0) x₁) (inst1 d x₁))
      (determinant (inst2 A (var 0) x₁) (inst1 v x₁ * inst1 h x₁)) :=
    rationalEq_of_eq (determinant_congr (.eqRefl _) hDim₁)
  exact rationalEq_trans eDim
    (determinant_eq_algNorm_blockAlgDet (inst1 E x₁) (inst1 uAlg x₁)
      (inst2 A (var 0) x₁) (inst1 v x₁) (inst1 h x₁) hF₁ hh₁ hBA)

theorem valSum_detBody_eq_algNormBody (A : PTm 2) (E uAlg d v h : PTm 1) (p N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hDim : Γ ⊢[PRAAx] inst1 d x ≐ inst1 v x * inst1 h x)
    (hF : Γ ⊢[PRAAx] isRatField (inst1 E x) (inst1 uAlg x) (inst1 h x))
    (hh : Γ ⊢[PRAAx] le one (inst1 h x))
    (hBlock : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      isBlockAlgMat (inst1 E (Syn.shift x)) (inst1 uAlg (Syn.shift x))
        (inst1 v (Syn.shift x)) (inst1 v (Syn.shift x)) (inst1 h (Syn.shift x))
        (inst2 A (var 0) (Syn.shift x))))
    (hNZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nonzero (determinant (inst2 A (var 0) (Syn.shift x)) (inst1 v (Syn.shift x) * inst1 h (Syn.shift x))))) :
    Γ ⊢[PRAAx] ZT.eq (valSum (detBody A d) p N x) (valSum (algNormBody A E uAlg v h) p N x) := by
  refine valSum_congr_bounded (detBody A d) (algNormBody A E uAlg v h) p N x x (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let x₁ := Syn.shift x
  have hp₁ : Δ ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Δ, Fm.shift, subst_prime, subst_succ_eq_shift] using hp.shift.wk
  have hDim₁ : Δ ⊢[PRAAx] inst1 d x₁ ≐ inst1 v x₁ * inst1 h x₁ := by
    simpa only [Δ, x₁, Fm.shift, Fm.subst_eq, subst_inst1, PTm.subst_mul, subst_succ_eq_shift] using hDim.shift.wk
  have hF₁ : Δ ⊢[PRAAx] isRatField (inst1 E x₁) (inst1 uAlg x₁) (inst1 h x₁) := by
    simpa only [Δ, x₁, Fm.shift, subst_isRatField, subst_inst1, subst_succ_eq_shift] using hF.shift.wk
  have hh₁ : Δ ⊢[PRAAx] le one (inst1 h x₁) := by
    simpa only [Δ, x₁, Fm.shift, subst_le, subst_one', subst_inst1, subst_succ_eq_shift] using hh.shift.wk
  have hBA₁ : Δ ⊢[PRAAx] _ := (hBlock.shift.wk : Δ ⊢[PRAAx] _).allE (var 0)
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_isBlockAlgMat, subst_inst1,
    subst_inst2, Syn.subst_var, up_var_zero, subst_up_shift'', Syn.inst_zero,
    Syn.subst_inst_shift, subst_succ_eq_shift] at hBA₁
  have hBA := hBA₁.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
  have hNZ₁ : Δ ⊢[PRAAx] _ := (hNZ.shift.wk : Δ ⊢[PRAAx] _).allE (var 0)
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant,
    subst_inst1, subst_inst2, PTm.subst_mul, Syn.subst_var, up_var_zero, subst_up_shift'',
    Syn.inst_zero, Syn.subst_inst_shift, subst_succ_eq_shift] at hNZ₁
  have hNZ_at := hNZ₁.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
  rw [inst2_detBody, inst2_algNormBody]
  have hv := val_determinant_eq_val_algNorm (Syn.shift p) (inst1 E x₁) (inst1 uAlg x₁)
    (inst2 A (var 0) x₁) (inst1 v x₁) (inst1 h x₁) hp₁ hF₁ hh₁ hBA hNZ_at
  have eDim := congr_value (Syn.shift p) (determinant (inst2 A (var 0) x₁) (inst1 d x₁))
    (determinant (inst2 A (var 0) x₁) (inst1 v x₁ * inst1 h x₁)) hp₁ hNZ_at
    (rationalEq_of_eq (determinant_congr (.eqRefl _) hDim₁))
  exact ZT.derive ((ZT.toZ_eq eDim.andE₂).trans (ZT.toZ_eq hv.andE₂))

theorem determinant_blockAlg_lift_chain_exchange (T : LiftTriangle) (E uAlg v₀ h : PTm 1)
    (m x T₀ G_top G_base : PTm n)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hDim0 : Γ ⊢[PRAAx] T.d₀At x ≐ inst1 v₀ x * inst1 h x)
    (hF : Γ ⊢[PRAAx] isRatField (inst1 E x) (inst1 uAlg x) (inst1 h x))
    (hh : Γ ⊢[PRAAx] le one (inst1 h x))
    (hT₀ : Γ ⊢[PRAAx] nonzero (determinant T₀ (inst1 h x)))
    (hTopEq : Γ ⊢[PRAAx] matEq (nodeGram T zero m x) (traceForm T₀ G_top (inst1 v₀ x) (inst1 h x))
      (inst1 v₀ x * inst1 h x) (inst1 v₀ x * inst1 h x))
    (hBaseEq : Γ ⊢[PRAAx] matEq (T.G₀At x) (traceForm T₀ G_base (inst1 v₀ x) (inst1 h x))
      (inst1 v₀ x * inst1 h x) (inst1 v₀ x * inst1 h x))
    (hGtop : Γ ⊢[PRAAx] isBlockAlgMat (inst1 E x) (inst1 uAlg x) (inst1 v₀ x) (inst1 v₀ x) (inst1 h x) G_top)
    (hGbase : Γ ⊢[PRAAx] isBlockAlgMat (inst1 E x) (inst1 uAlg x) (inst1 v₀ x) (inst1 v₀ x) (inst1 h x) G_base)
    (hSblock : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      isBlockAlgMat (inst1 E (Syn.shift x)) (inst1 uAlg (Syn.shift x))
        (inst1 v₀ (Syn.shift x)) (inst1 v₀ (Syn.shift x)) (inst1 h (Syn.shift x))
        (T.SAt (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (inst1 v₀ x * inst1 h x))
        (algNorm (inst1 E x) (inst1 h x) (blockAlgDetCoords (inst1 uAlg x) G_top (inst1 v₀ x) (inst1 h x))))
      (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) (inst1 v₀ x * inst1 h x))
        (multiply (algNorm (inst1 E x) (inst1 h x) (blockAlgDetCoords (inst1 uAlg x) G_base (inst1 v₀ x) (inst1 h x)))
          (ratProd (algNormBody T.S E uAlg v₀ h) m x))) := by
  let Ex := inst1 E x; let ux := inst1 uAlg x; let v0x := inst1 v₀ x; let hx := inst1 h x
  let d := v0x * hx
  let c := power (determinant T₀ hx) v0x
  have hc : Γ ⊢[PRAAx] nonzero c := nonzero_power v0x hT₀
  have hEx := determinant_lift_chain_exchange T m x hValid
  have hPowL : Γ ⊢[PRAAx] rationalEq
      (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (T.d₀At x))
      (power (multiply (triAlpha T zero m x) (triMu T zero m x)) d) :=
    rationalEq_of_eq (power_congr_eq (.eqRefl _) hDim0)
  have hPowR : Γ ⊢[PRAAx] rationalEq
      (power (multiply (triLam T zero m x) (triKappa T zero m x)) (T.d₀At x))
      (power (multiply (triLam T zero m x) (triKappa T zero m x)) d) :=
    rationalEq_of_eq (power_congr_eq (.eqRefl _) hDim0)
  have hDetTop : Γ ⊢[PRAAx] rationalEq (determinant (nodeGram T zero m x) (T.d₀At x))
      (multiply c (algNorm Ex hx (blockAlgDetCoords ux G_top v0x hx))) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDim0))
      (rationalEq_trans (determinant_congr_matEq _ _ d hTopEq)
        (determinant_traceForm_blockAlgMat Ex ux T₀ G_top v0x hx hF hh hGtop))
  have hDetBase : Γ ⊢[PRAAx] rationalEq (determinant (T.G₀At x) (T.d₀At x))
      (multiply c (algNorm Ex hx (blockAlgDetCoords ux G_base v0x hx))) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDim0))
      (rationalEq_trans (determinant_congr_matEq _ _ d hBaseEq)
        (determinant_traceForm_blockAlgMat Ex ux T₀ G_base v0x hx hF hh hGbase))
  have hSProd : Γ ⊢[PRAAx] rationalEq (ratProd (detStemBody T) m x)
      (ratProd (algNormBody T.S E uAlg v₀ h) m x) :=
    ratProd_detBody_eq_algNormBody T.S E uAlg T.d₀ v₀ h m x hDim0 hF hh hSblock
  have hLHS : Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (T.d₀At x))
        (determinant (nodeGram T zero m x) (T.d₀At x)))
      (multiply c (multiply (power (multiply (triAlpha T zero m x) (triMu T zero m x)) d)
        (algNorm Ex hx (blockAlgDetCoords ux G_top v0x hx)))) :=
    rationalEq_trans (rationalEq_multiply_congr hPowL hDetTop)
      (ratEq_mul_assoc_swap _ c _)
  have hRHS1 : Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) (T.d₀At x))
        (multiply (determinant (T.G₀At x) (T.d₀At x)) (ratProd (detStemBody T) m x)))
      (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) d)
        (multiply c (multiply (algNorm Ex hx (blockAlgDetCoords ux G_base v0x hx))
          (ratProd (algNormBody T.S E uAlg v₀ h) m x)))) :=
    rationalEq_trans (rationalEq_multiply_congr hPowR (rationalEq_multiply_congr hDetBase hSProd))
      (rationalEq_multiply_congr (rationalEq_refl _)
        (rationalEq_of_eq (multiply_associative c _ _)))
  have hRHS : Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) (T.d₀At x))
        (multiply (determinant (T.G₀At x) (T.d₀At x)) (ratProd (detStemBody T) m x)))
      (multiply c (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) d)
        (multiply (algNorm Ex hx (blockAlgDetCoords ux G_base v0x hx))
          (ratProd (algNormBody T.S E uAlg v₀ h) m x)))) :=
    rationalEq_trans hRHS1 (ratEq_mul_assoc_swap _ c _)
  exact ratEq_cancel_left c _ _ hc (rationalEq_trans (rationalEq_symm hLHS) (rationalEq_trans hEx hRHS))

theorem val_determinant_blockAlg_lift_chain_exchange (T : LiftTriangle) (E uAlg v₀ h : PTm 1)
    (p m x T₀ G_top G_base : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hDim0 : Γ ⊢[PRAAx] T.d₀At x ≐ inst1 v₀ x * inst1 h x)
    (hF : Γ ⊢[PRAAx] isRatField (inst1 E x) (inst1 uAlg x) (inst1 h x))
    (hh : Γ ⊢[PRAAx] le one (inst1 h x))
    (hT₀ : Γ ⊢[PRAAx] nonzero (determinant T₀ (inst1 h x)))
    (hTopEq : Γ ⊢[PRAAx] matEq (nodeGram T zero m x) (traceForm T₀ G_top (inst1 v₀ x) (inst1 h x))
      (inst1 v₀ x * inst1 h x) (inst1 v₀ x * inst1 h x))
    (hBaseEq : Γ ⊢[PRAAx] matEq (T.G₀At x) (traceForm T₀ G_base (inst1 v₀ x) (inst1 h x))
      (inst1 v₀ x * inst1 h x) (inst1 v₀ x * inst1 h x))
    (hGtop : Γ ⊢[PRAAx] isBlockAlgMat (inst1 E x) (inst1 uAlg x) (inst1 v₀ x) (inst1 v₀ x) (inst1 h x) G_top)
    (hGbase : Γ ⊢[PRAAx] isBlockAlgMat (inst1 E x) (inst1 uAlg x) (inst1 v₀ x) (inst1 v₀ x) (inst1 h x) G_base)
    (hSblock : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      isBlockAlgMat (inst1 E (Syn.shift x)) (inst1 uAlg (Syn.shift x))
        (inst1 v₀ (Syn.shift x)) (inst1 v₀ (Syn.shift x)) (inst1 h (Syn.shift x))
        (T.SAt (var 0) (Syn.shift x))))
    (hA : Γ ⊢[PRAAx] nonzero (triAlpha T zero m x))
    (hM : Γ ⊢[PRAAx] nonzero (triMu T zero m x))
    (hL : Γ ⊢[PRAAx] nonzero (triLam T zero m x))
    (hK : Γ ⊢[PRAAx] nonzero (triKappa T zero m x))
    (hGbaseNZ : Γ ⊢[PRAAx] nonzero (determinant G_base (inst1 v₀ x * inst1 h x)))
    (hSNZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (determinant (T.SAt (var 0) (Syn.shift x)) (inst1 v₀ (Syn.shift x) * inst1 h (Syn.shift x))))) :
    let Ex := inst1 E x; let ux := inst1 uAlg x; let v0x := inst1 v₀ x; let hx := inst1 h x
    Γ ⊢[PRAAx] nonzero (algNorm Ex hx (blockAlgDetCoords ux G_top v0x hx)) ⋏
      ZT.eq
        (ZT.ofNat (v0x * hx) * (value p (triAlpha T zero m x) + value p (triMu T zero m x)) +
          value p (algNorm Ex hx (blockAlgDetCoords ux G_top v0x hx)))
        (ZT.ofNat (v0x * hx) * (value p (triLam T zero m x) + value p (triKappa T zero m x)) +
          value p (algNorm Ex hx (blockAlgDetCoords ux G_base v0x hx)) +
          valSum (algNormBody T.S E uAlg v₀ h) p m x) := by
  intro Ex ux v0x hx
  let d := v0x * hx
  have hBaseVal := val_determinant_traceForm_blockAlgMat p Ex ux T₀ G_base v0x hx hp hF hh hT₀ hGbase hGbaseNZ
  have eqTop : Γ ⊢[PRAAx] rationalEq (determinant (nodeGram T zero m x) (T.d₀At x))
      (determinant (traceForm T₀ G_top v0x hx) d) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDim0))
      (determinant_congr_matEq _ _ d hTopEq)
  have eqBase : Γ ⊢[PRAAx] rationalEq (determinant (T.G₀At x) (T.d₀At x))
      (determinant (traceForm T₀ G_base v0x hx) d) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDim0))
      (determinant_congr_matEq _ _ d hBaseEq)
  have hG₀_nz : Γ ⊢[PRAAx] nonzero (determinant (T.G₀At x) (T.d₀At x)) :=
    nonzero_of_rationalEq hBaseVal.andE₁ eqBase
  have hS_nz' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (determinant (T.SAt (var 0) (Syn.shift x)) (T.d₀At (Syn.shift x)))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let x₁ := Syn.shift x
    have hDim₁ : Δ ⊢[PRAAx] T.d₀At x₁ ≐ inst1 v₀ x₁ * inst1 h x₁ := by
      simpa only [Δ, x₁, Fm.shift, Fm.subst_eq, LiftTriangle.subst_d₀At, subst_inst1,
        PTm.subst_mul, subst_succ_eq_shift] using hDim0.shift.wk
    have hNZ₁ : Δ ⊢[PRAAx] _ := (hSNZ.shift.wk : Δ ⊢[PRAAx] _).allE (var 0)
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant,
      LiftTriangle.subst_SAt, subst_inst1, PTm.subst_mul, Syn.subst_var, up_var_zero,
      subst_up_shift'', Syn.inst_zero, Syn.subst_inst_shift, subst_succ_eq_shift] at hNZ₁
    have hNZ := hNZ₁.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m))
    exact nonzero_of_rationalEq hNZ (rationalEq_of_eq (determinant_congr (.eqRefl _) hDim₁))
  have hExVal := val_determinant_lift_chain_exchange T p m x hp hValid hA hM hL hK hG₀_nz hS_nz'
  have hNodeTopNZ : Γ ⊢[PRAAx] nonzero (determinant (traceForm T₀ G_top v0x hx) d) :=
    nonzero_of_rationalEq hExVal.andE₁ (rationalEq_symm eqTop)
  have hTopMulNZ : Γ ⊢[PRAAx] nonzero
      (multiply (power (determinant T₀ hx) v0x) (determinant G_top d)) :=
    nonzero_of_rationalEq hNodeTopNZ (rationalEq_symm (determinant_traceForm T₀ G_top v0x hx))
  have hGtopNZ : Γ ⊢[PRAAx] nonzero (determinant G_top d) :=
    ((nonzero_multiply_iff _ _).iffMp hTopMulNZ).andE₂
  have hTopVal := val_determinant_traceForm_blockAlgMat p Ex ux T₀ G_top v0x hx hp hF hh hT₀ hGtop hGtopNZ
  have hTopCong := congr_value p (determinant (nodeGram T zero m x) (T.d₀At x))
    (determinant (traceForm T₀ G_top v0x hx) d) hp hTopVal.andE₁ eqTop
  have hBaseCong := congr_value p (determinant (T.G₀At x) (T.d₀At x))
    (determinant (traceForm T₀ G_base v0x hx) d) hp hBaseVal.andE₁ eqBase
  have hValSum := valSum_detBody_eq_algNormBody T.S E uAlg T.d₀ v₀ h p m x hp hDim0 hF hh hSblock hSNZ
  have hNormNZ := (val_determinant_eq_val_algNorm p Ex ux G_top v0x hx hp hF hh hGtop hGtopNZ).andE₁
  refine .andI hNormNZ (ZT.derive ?_)
  have eMain := ZT.toZ_eq hExVal.andE₂
  have eTop := (ZT.toZ_eq hTopCong.andE₂).trans (ZT.toZ_eq hTopVal.andE₂)
  have eBase := (ZT.toZ_eq hBaseCong.andE₂).trans (ZT.toZ_eq hBaseVal.andE₂)
  have eSum := ZT.toZ_eq hValSum
  have eDim : ZT.toZ Γ (ZT.ofNat (T.d₀At x)) = ZT.toZ Γ (ZT.ofNat d) := by
    simp only [ZT.toZ_ofNat]
    rw [natEq hDim0]
  dsimp only [detStemBody] at eMain
  simp only [ZT.toZ_add, ZT.toZ_mul] at eMain eTop eBase ⊢
  rw [eDim, eTop, eBase, eSum] at eMain
  linear_combination eMain

theorem determinant_blockAlg_good_subspace_lift_chain_exchange (T : LiftTriangle)
    (E_alg uAlg u₀ h : PTm 1) (m x T₀ E_sub G_top_u G_base_u : PTm n) (S_good : PTm 2) (d_u : PTm 1)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hInv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      matEq
        (matMul (T.SAt (var 0) (Syn.shift x)) (Syn.shift E_sub)
          (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (matMul (Syn.shift E_sub) (inst2 S_good (var 0) (Syn.shift x))
          (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x))))
    (hDimu : Γ ⊢[PRAAx] inst1 d_u x ≐ inst1 u₀ x * inst1 h x)
    (hF : Γ ⊢[PRAAx] isRatField (inst1 E_alg x) (inst1 uAlg x) (inst1 h x))
    (hh : Γ ⊢[PRAAx] le one (inst1 h x))
    (hT₀ : Γ ⊢[PRAAx] nonzero (determinant T₀ (inst1 h x)))
    (hTopSubEq : Γ ⊢[PRAAx] matEq
      (metricGram (T.GAt zero m x)
        (matMul (nodeBasis T zero m x) E_sub (T.dimAt zero m x) (T.d₀At x) (inst1 d_u x))
        (T.dimAt zero m x) (inst1 d_u x))
      (traceForm T₀ G_top_u (inst1 u₀ x) (inst1 h x))
      (inst1 u₀ x * inst1 h x) (inst1 u₀ x * inst1 h x))
    (hBaseSubEq : Γ ⊢[PRAAx] matEq
      (metricGram (T.G₀At x) E_sub (T.d₀At x) (inst1 d_u x))
      (traceForm T₀ G_base_u (inst1 u₀ x) (inst1 h x))
      (inst1 u₀ x * inst1 h x) (inst1 u₀ x * inst1 h x))
    (hGtop : Γ ⊢[PRAAx] isBlockAlgMat (inst1 E_alg x) (inst1 uAlg x) (inst1 u₀ x) (inst1 u₀ x) (inst1 h x) G_top_u)
    (hGbase : Γ ⊢[PRAAx] isBlockAlgMat (inst1 E_alg x) (inst1 uAlg x) (inst1 u₀ x) (inst1 u₀ x) (inst1 h x) G_base_u)
    (hSblock : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      isBlockAlgMat (inst1 E_alg (Syn.shift x)) (inst1 uAlg (Syn.shift x))
        (inst1 u₀ (Syn.shift x)) (inst1 u₀ (Syn.shift x)) (inst1 h (Syn.shift x))
        (inst2 S_good (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (inst1 u₀ x * inst1 h x))
        (algNorm (inst1 E_alg x) (inst1 h x) (blockAlgDetCoords (inst1 uAlg x) G_top_u (inst1 u₀ x) (inst1 h x))))
      (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) (inst1 u₀ x * inst1 h x))
        (multiply (algNorm (inst1 E_alg x) (inst1 h x) (blockAlgDetCoords (inst1 uAlg x) G_base_u (inst1 u₀ x) (inst1 h x)))
          (ratProd (algNormBody S_good E_alg uAlg u₀ h) m x))) := by
  let Ex := inst1 E_alg x; let ux := inst1 uAlg x; let u0x := inst1 u₀ x; let hx := inst1 h x
  let du := u0x * hx
  let c := power (determinant T₀ hx) u0x
  have hc : Γ ⊢[PRAAx] nonzero c := nonzero_power u0x hT₀
  have hEx := determinant_good_subspace_lift_chain_exchange T m x E_sub S_good d_u hValid hInv
  have hPowL : Γ ⊢[PRAAx] rationalEq
      (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (inst1 d_u x))
      (power (multiply (triAlpha T zero m x) (triMu T zero m x)) du) :=
    rationalEq_of_eq (power_congr_eq (.eqRefl _) hDimu)
  have hPowR : Γ ⊢[PRAAx] rationalEq
      (power (multiply (triLam T zero m x) (triKappa T zero m x)) (inst1 d_u x))
      (power (multiply (triLam T zero m x) (triKappa T zero m x)) du) :=
    rationalEq_of_eq (power_congr_eq (.eqRefl _) hDimu)
  have hDetTop : Γ ⊢[PRAAx] rationalEq
      (determinant (metricGram (T.GAt zero m x)
        (matMul (nodeBasis T zero m x) E_sub (T.dimAt zero m x) (T.d₀At x) (inst1 d_u x))
        (T.dimAt zero m x) (inst1 d_u x)) (inst1 d_u x))
      (multiply c (algNorm Ex hx (blockAlgDetCoords ux G_top_u u0x hx))) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDimu))
      (rationalEq_trans (determinant_congr_matEq _ _ du hTopSubEq)
        (determinant_traceForm_blockAlgMat Ex ux T₀ G_top_u u0x hx hF hh hGtop))
  have hDetBase : Γ ⊢[PRAAx] rationalEq
      (determinant (metricGram (T.G₀At x) E_sub (T.d₀At x) (inst1 d_u x)) (inst1 d_u x))
      (multiply c (algNorm Ex hx (blockAlgDetCoords ux G_base_u u0x hx))) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDimu))
      (rationalEq_trans (determinant_congr_matEq _ _ du hBaseSubEq)
        (determinant_traceForm_blockAlgMat Ex ux T₀ G_base_u u0x hx hF hh hGbase))
  have hSProd : Γ ⊢[PRAAx] rationalEq (ratProd (detBody S_good d_u) m x)
      (ratProd (algNormBody S_good E_alg uAlg u₀ h) m x) :=
    ratProd_detBody_eq_algNormBody S_good E_alg uAlg d_u u₀ h m x hDimu hF hh hSblock
  have hLHS := rationalEq_trans (rationalEq_multiply_congr hPowL hDetTop)
    (ratEq_mul_assoc_swap _ c _)
  have hRHS1 := rationalEq_trans (rationalEq_multiply_congr hPowR (rationalEq_multiply_congr hDetBase hSProd))
    (rationalEq_multiply_congr (rationalEq_refl _)
      (rationalEq_of_eq (multiply_associative c _ _)))
  have hRHS := rationalEq_trans hRHS1 (ratEq_mul_assoc_swap _ c _)
  exact ratEq_cancel_left c _ _ hc (rationalEq_trans (rationalEq_symm hLHS) (rationalEq_trans hEx hRHS))

theorem val_determinant_blockAlg_good_subspace_lift_chain_exchange (T : LiftTriangle)
    (E_alg uAlg u₀ h : PTm 1) (p m x T₀ E_sub G_top_u G_base_u : PTm n) (S_good : PTm 2) (d_u : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hInv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      matEq
        (matMul (T.SAt (var 0) (Syn.shift x)) (Syn.shift E_sub)
          (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (matMul (Syn.shift E_sub) (inst2 S_good (var 0) (Syn.shift x))
          (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x))))
    (hDimu : Γ ⊢[PRAAx] inst1 d_u x ≐ inst1 u₀ x * inst1 h x)
    (hF : Γ ⊢[PRAAx] isRatField (inst1 E_alg x) (inst1 uAlg x) (inst1 h x))
    (hh : Γ ⊢[PRAAx] le one (inst1 h x))
    (hT₀ : Γ ⊢[PRAAx] nonzero (determinant T₀ (inst1 h x)))
    (hTopSubEq : Γ ⊢[PRAAx] matEq
      (metricGram (T.GAt zero m x)
        (matMul (nodeBasis T zero m x) E_sub (T.dimAt zero m x) (T.d₀At x) (inst1 d_u x))
        (T.dimAt zero m x) (inst1 d_u x))
      (traceForm T₀ G_top_u (inst1 u₀ x) (inst1 h x))
      (inst1 u₀ x * inst1 h x) (inst1 u₀ x * inst1 h x))
    (hBaseSubEq : Γ ⊢[PRAAx] matEq
      (metricGram (T.G₀At x) E_sub (T.d₀At x) (inst1 d_u x))
      (traceForm T₀ G_base_u (inst1 u₀ x) (inst1 h x))
      (inst1 u₀ x * inst1 h x) (inst1 u₀ x * inst1 h x))
    (hGtop : Γ ⊢[PRAAx] isBlockAlgMat (inst1 E_alg x) (inst1 uAlg x) (inst1 u₀ x) (inst1 u₀ x) (inst1 h x) G_top_u)
    (hGbase : Γ ⊢[PRAAx] isBlockAlgMat (inst1 E_alg x) (inst1 uAlg x) (inst1 u₀ x) (inst1 u₀ x) (inst1 h x) G_base_u)
    (hSblock : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      isBlockAlgMat (inst1 E_alg (Syn.shift x)) (inst1 uAlg (Syn.shift x))
        (inst1 u₀ (Syn.shift x)) (inst1 u₀ (Syn.shift x)) (inst1 h (Syn.shift x))
        (inst2 S_good (var 0) (Syn.shift x))))
    (hA : Γ ⊢[PRAAx] nonzero (triAlpha T zero m x))
    (hM : Γ ⊢[PRAAx] nonzero (triMu T zero m x))
    (hL : Γ ⊢[PRAAx] nonzero (triLam T zero m x))
    (hK : Γ ⊢[PRAAx] nonzero (triKappa T zero m x))
    (hGbaseNZ : Γ ⊢[PRAAx] nonzero (determinant G_base_u (inst1 u₀ x * inst1 h x)))
    (hSNZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (determinant (inst2 S_good (var 0) (Syn.shift x)) (inst1 u₀ (Syn.shift x) * inst1 h (Syn.shift x))))) :
    let Ex := inst1 E_alg x; let ux := inst1 uAlg x; let u0x := inst1 u₀ x; let hx := inst1 h x
    Γ ⊢[PRAAx] nonzero (algNorm Ex hx (blockAlgDetCoords ux G_top_u u0x hx)) ⋏
      ZT.eq
        (ZT.ofNat (u0x * hx) * (value p (triAlpha T zero m x) + value p (triMu T zero m x)) +
          value p (algNorm Ex hx (blockAlgDetCoords ux G_top_u u0x hx)))
        (ZT.ofNat (u0x * hx) * (value p (triLam T zero m x) + value p (triKappa T zero m x)) +
          value p (algNorm Ex hx (blockAlgDetCoords ux G_base_u u0x hx)) +
          valSum (algNormBody S_good E_alg uAlg u₀ h) p m x) := by
  intro Ex ux u0x hx
  let du := u0x * hx
  let nodeGramSub := metricGram (T.GAt zero m x)
    (matMul (nodeBasis T zero m x) E_sub (T.dimAt zero m x) (T.d₀At x) (inst1 d_u x))
    (T.dimAt zero m x) (inst1 d_u x)
  let baseGramSub := metricGram (T.G₀At x) E_sub (T.d₀At x) (inst1 d_u x)
  have hBaseVal := val_determinant_traceForm_blockAlgMat p Ex ux T₀ G_base_u u0x hx hp hF hh hT₀ hGbase hGbaseNZ
  have eqTop : Γ ⊢[PRAAx] rationalEq (determinant nodeGramSub (inst1 d_u x))
      (determinant (traceForm T₀ G_top_u u0x hx) du) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDimu))
      (determinant_congr_matEq _ _ du hTopSubEq)
  have eqBase : Γ ⊢[PRAAx] rationalEq (determinant baseGramSub (inst1 d_u x))
      (determinant (traceForm T₀ G_base_u u0x hx) du) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDimu))
      (determinant_congr_matEq _ _ du hBaseSubEq)
  have hGE_nz : Γ ⊢[PRAAx] nonzero (determinant baseGramSub (inst1 d_u x)) :=
    nonzero_of_rationalEq hBaseVal.andE₁ eqBase
  have hS_nz' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (determinant (inst2 S_good (var 0) (Syn.shift x)) (inst1 d_u (Syn.shift x)))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let x₁ := Syn.shift x
    have hDim₁ : Δ ⊢[PRAAx] inst1 d_u x₁ ≐ inst1 u₀ x₁ * inst1 h x₁ := by
      simpa only [Δ, x₁, Fm.shift, Fm.subst_eq, subst_inst1, PTm.subst_mul,
        subst_succ_eq_shift] using hDimu.shift.wk
    have hNZ₁ : Δ ⊢[PRAAx] _ := (hSNZ.shift.wk : Δ ⊢[PRAAx] _).allE (var 0)
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant,
      subst_inst1, subst_inst2, PTm.subst_mul, Syn.subst_var, up_var_zero, subst_up_shift'',
      Syn.inst_zero, Syn.subst_inst_shift, subst_succ_eq_shift] at hNZ₁
    have hNZ := hNZ₁.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m))
    exact nonzero_of_rationalEq hNZ (rationalEq_of_eq (determinant_congr (.eqRefl _) hDim₁))
  have hExVal := val_determinant_good_subspace_lift_chain_exchange T p m x E_sub S_good d_u
    hp hValid hInv hA hM hL hK hGE_nz hS_nz'
  have hTopGramNZ : Γ ⊢[PRAAx] nonzero (determinant (traceForm T₀ G_top_u u0x hx) du) :=
    nonzero_of_rationalEq hExVal.andE₁ (rationalEq_symm eqTop)
  have hTopMulNZ : Γ ⊢[PRAAx] nonzero
      (multiply (power (determinant T₀ hx) u0x) (determinant G_top_u du)) :=
    nonzero_of_rationalEq hTopGramNZ (rationalEq_symm (determinant_traceForm T₀ G_top_u u0x hx))
  have hGtopNZ : Γ ⊢[PRAAx] nonzero (determinant G_top_u du) :=
    ((nonzero_multiply_iff _ _).iffMp hTopMulNZ).andE₂
  have hTopVal := val_determinant_traceForm_blockAlgMat p Ex ux T₀ G_top_u u0x hx hp hF hh hT₀ hGtop hGtopNZ
  have hTopCong := congr_value p (determinant nodeGramSub (inst1 d_u x))
    (determinant (traceForm T₀ G_top_u u0x hx) du) hp hTopVal.andE₁ eqTop
  have hBaseCong := congr_value p (determinant baseGramSub (inst1 d_u x))
    (determinant (traceForm T₀ G_base_u u0x hx) du) hp hBaseVal.andE₁ eqBase
  have hValSum := valSum_detBody_eq_algNormBody S_good E_alg uAlg d_u u₀ h p m x hp hDimu hF hh hSblock hSNZ
  have hNormNZ := (val_determinant_eq_val_algNorm p Ex ux G_top_u u0x hx hp hF hh hGtop hGtopNZ).andE₁
  refine .andI hNormNZ (ZT.derive ?_)
  have eMain := ZT.toZ_eq hExVal.andE₂
  have eTop := (ZT.toZ_eq hTopCong.andE₂).trans (ZT.toZ_eq hTopVal.andE₂)
  have eBase := (ZT.toZ_eq hBaseCong.andE₂).trans (ZT.toZ_eq hBaseVal.andE₂)
  have eSum := ZT.toZ_eq hValSum
  have eDim : ZT.toZ Γ (ZT.ofNat (inst1 d_u x)) = ZT.toZ Γ (ZT.ofNat du) := by
    simp only [ZT.toZ_ofNat]
    rw [natEq hDimu]
  dsimp only [nodeGramSub, baseGramSub] at eTop eBase
  dsimp only [inst1, RationalLiftChainExchange.inst1] at eMain eTop eBase eDim ⊢
  simp only [ZT.toZ_add, ZT.toZ_mul] at eMain eTop eBase ⊢
  rw [eDim, eTop, eBase, eSum] at eMain
  linear_combination eMain

/-! ## Section 4: p-Local K-Hermitian Determinant and Lattice Valuation Floors -/

theorem integralRect_traceForm (p T₀ G v h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hT : Γ ⊢[PRAAx] integralRect p T₀ h h)
    (hG : Γ ⊢[PRAAx] integralRect p G (v * h) (v * h)) :
    Γ ⊢[PRAAx] integralRect p (traceForm T₀ G v h) (v * h) (v * h) :=
  integralRect_matMul p (blockMetric T₀ v h) G (v * h) (v * h) (v * h) hp
    (integralRect_matKron p (identityMat v) T₀ v v h h hp (integralRect_identityMat p v hp) hT) hG

theorem val_algNorm_two_sided_floor (p E uAlg D B V v h : PTm n) (t e gain : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hD_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h D)
    (hB_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h B)
    (hV_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h V)
    (hD_nz : Γ ⊢[PRAAx] nonzero (determinant D (v * h)))
    (hB_nz : Γ ⊢[PRAAx] nonzero (determinant B (v * h)))
    (hV_nz : Γ ⊢[PRAAx] nonzero (determinant V (v * h)))
    (hInt : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul D B (v * h) (v * h) (v * h)) V (v * h) (v * h) (v * h)) (v * h) (v * h))
    (ht : Γ ⊢[PRAAx] zle (value p (algNorm E h (blockAlgDetCoords uAlg D v h))) t)
    (he : Γ ⊢[PRAAx] zle (value p (algNorm E h (blockAlgDetCoords uAlg V v h))) (e - gain)) :
    Γ ⊢[PRAAx] zle (gain - e - t) (value p (algNorm E h (blockAlgDetCoords uAlg B v h))) := by
  let m := v * h
  have hIntProd := integralMatrix_product_of_matMul p D B V m hp hInt
  have hDv := val_determinant_eq_val_algNorm p E uAlg D v h hp hF hh hD_alg hD_nz
  have hBv := val_determinant_eq_val_algNorm p E uAlg B v h hp hF hh hB_alg hB_nz
  have hVv := val_determinant_eq_val_algNorm p E uAlg V v h hp hF hh hV_alg hV_nz
  have ht' : Γ ⊢[PRAAx] zle (value p (determinant D m)) t := by
    ipra_zle zsl ht with -ZT.toZ_eq hDv.andE₂
  have he' : Γ ⊢[PRAAx] zle (value p (determinant V m)) (e - gain) := by
    ipra_zle zsl he with -ZT.toZ_eq hVv.andE₂
  have hFloor := RationalDeterminantPrimeFloor.two_sided_floor p D B V m t e gain hp
    hD_nz hB_nz hV_nz hIntProd ht' he'
  ipra_zle zsl hFloor with -ZT.toZ_eq hBv.andE₂

theorem val_algNorm_traceForm_gram_floor (p E uAlg T₀ H D B V v h : PTm n)
    (g t e gain : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hT₀ : Γ ⊢[PRAAx] nonzero (determinant T₀ h))
    (hH_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h H)
    (hD_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h D)
    (hB_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h B)
    (hV_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h V)
    (hH_nz : Γ ⊢[PRAAx] nonzero (determinant H (v * h)))
    (hD_nz : Γ ⊢[PRAAx] nonzero (determinant D (v * h)))
    (hB_nz : Γ ⊢[PRAAx] nonzero (determinant B (v * h)))
    (hV_nz : Γ ⊢[PRAAx] nonzero (determinant V (v * h)))
    (hInt : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul D B (v * h) (v * h) (v * h)) V (v * h) (v * h) (v * h)) (v * h) (v * h))
    (hg : Γ ⊢[PRAAx] zle g (value p (algNorm E h (blockAlgDetCoords uAlg H v h))))
    (ht : Γ ⊢[PRAAx] zle (value p (algNorm E h (blockAlgDetCoords uAlg D v h))) t)
    (he : Γ ⊢[PRAAx] zle (value p (algNorm E h (blockAlgDetCoords uAlg V v h))) (e - gain)) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (gain - e - t))
      (value p (algNorm E h (blockAlgDetCoords uAlg H v h)) +
        ZT.ofNat two * value p (algNorm E h (blockAlgDetCoords uAlg B v h))) := by
  let m := v * h
  have hIntProd := integralMatrix_product_of_matMul p D B V m hp hInt
  have hDv := val_determinant_eq_val_algNorm p E uAlg D v h hp hF hh hD_alg hD_nz
  have hVv := val_determinant_eq_val_algNorm p E uAlg V v h hp hF hh hV_alg hV_nz
  have hTH := val_determinant_traceForm_blockAlgMat p E uAlg T₀ H v h hp hF hh hT₀ hH_alg hH_nz
  have hGram := val_determinant_traceForm_gram_blockAlgMat p E uAlg T₀ H B v h hp hF hh
    hT₀ hH_alg hB_alg hH_nz hB_nz
  have hg' : Γ ⊢[PRAAx] zle (ZT.ofNat v * value p (determinant T₀ h) + g)
      (value p (determinant (traceForm T₀ H v h) m)) := by
    ipra_zle zsl hg with ZT.toZ_eq hTH.andE₂
  have ht' : Γ ⊢[PRAAx] zle (value p (determinant D m)) t := by
    ipra_zle zsl ht with -ZT.toZ_eq hDv.andE₂
  have he' : Γ ⊢[PRAAx] zle (value p (determinant V m)) (e - gain) := by
    ipra_zle zsl he with -ZT.toZ_eq hVv.andE₂
  have hFloor := gram_matrix_floor p (traceForm T₀ H v h) D B V m
    (ZT.ofNat v * value p (determinant T₀ h) + g) t e gain hp hTH.andE₁ hD_nz hB_nz hV_nz
    hIntProd hg' ht' he'
  ipra_zle [two] zsl hFloor with -ZT.toZ_eq hGram.andE₂

theorem val_algNorm_traceForm_pullback_floor (p E uAlg C H D B V v h : PTm n)
    (g t e gain : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hT₀ : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hH_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h H)
    (hD_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h D)
    (hB_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h B)
    (hV_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h V)
    (hH_nz : Γ ⊢[PRAAx] nonzero (determinant H (v * h)))
    (hD_nz : Γ ⊢[PRAAx] nonzero (determinant D (v * h)))
    (hB_nz : Γ ⊢[PRAAx] nonzero (determinant B (v * h)))
    (hV_nz : Γ ⊢[PRAAx] nonzero (determinant V (v * h)))
    (hInt : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul D B (v * h) (v * h) (v * h)) V (v * h) (v * h) (v * h)) (v * h) (v * h))
    (hg : Γ ⊢[PRAAx] zle g (value p (algNorm E h (blockAlgDetCoords uAlg H v h))))
    (ht : Γ ⊢[PRAAx] zle (value p (algNorm E h (blockAlgDetCoords uAlg D v h))) t)
    (he : Γ ⊢[PRAAx] zle (value p (algNorm E h (blockAlgDetCoords uAlg V v h))) (e - gain)) :
    let T₀ := basisTraceGram E C h
    let P_B := matMul (starAdjoint T₀ B v v h) (matMul H B (v * h) (v * h) (v * h)) (v * h) (v * h) (v * h)
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (gain - e - t))
      (value p (algNorm E h (blockAlgDetCoords uAlg P_B v h))) := by
  intro T₀ P_B
  let m := v * h
  have hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h := hS.andE₁.andE₁
  have hP_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h P_B :=
    isBlockAlgMat_matMul hAlg (isBlockAlgMat_starAdjoint hS hT₀ hB_alg)
      (isBlockAlgMat_matMul hAlg hH_alg hB_alg)
  have hP_eq : Γ ⊢[PRAAx] rationalEq (determinant P_B m)
      (multiply (determinant H m) (multiply (determinant B m) (determinant B m))) := by
    have p1 : Γ ⊢[PRAAx] _ := determinant_matMul (starAdjoint T₀ B v v h) (matMul H B m m m) m
    have p2 := rationalEq_multiply_congr (RationalBlockAlgebraDeterminant.determinant_starAdjoint T₀ B v h hT₀)
      (determinant_matMul H B m)
    exact rationalEq_trans p1 (rationalEq_trans p2
      (rationalEq_trans (rationalEq_of_eq (multiply_associative (determinant B m) (determinant H m) (determinant B m)).eqSymm)
        (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq (multiply_commutative (determinant B m) (determinant H m)))
            (rationalEq_refl (determinant B m)))
          (rationalEq_of_eq (multiply_associative (determinant H m) (determinant B m) (determinant B m))))))
  have hP_nz : Γ ⊢[PRAAx] nonzero (determinant P_B m) :=
    nonzero_of_rationalEq (nonzero_multiply hH_nz (nonzero_multiply hB_nz hB_nz)) hP_eq
  have hBv := val_determinant_eq_val_algNorm p E uAlg B v h hp hF hh hB_alg hB_nz
  have hHv := val_determinant_eq_val_algNorm p E uAlg H v h hp hF hh hH_alg hH_nz
  have hPv := val_determinant_eq_val_algNorm p E uAlg P_B v h hp hF hh hP_alg hP_nz
  have hValP_mul := value_multiply p (determinant H m) (multiply (determinant B m) (determinant B m)) hp
    hH_nz (nonzero_multiply hB_nz hB_nz)
  have hValB2 := value_multiply p (determinant B m) (determinant B m) hp hB_nz hB_nz
  have hCongP := congr_value p (determinant P_B m) _ hp hValP_mul.andE₁ hP_eq
  have hFloor := val_algNorm_traceForm_gram_floor p E uAlg T₀ H D B V v h g t e gain hp hF hh
    hT₀ hH_alg hD_alg hB_alg hV_alg hH_nz hD_nz hB_nz hV_nz hInt hg ht he
  ipra_zle [two] zsl hFloor with
    -ZT.toZ_eq hPv.andE₂ + ZT.toZ_eq hCongP.andE₂ + ZT.toZ_eq hValP_mul.andE₂ +
      ZT.toZ_eq hValB2.andE₂ + ZT.toZ_eq hHv.andE₂ + 2 * ZT.toZ_eq hBv.andE₂

theorem val_algNorm_traceForm_ge_two_rowLatticeVal (p E uAlg C G B v w h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hwv : Γ ⊢[PRAAx] le w v)
    (hT₀_nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hT₀_int : Γ ⊢[PRAAx] integralRect p (basisTraceGram E C h) h h)
    (hG_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h G)
    (hG_int : Γ ⊢[PRAAx] integralRect p G (v * h) (v * h))
    (hB_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v w h B)
    (hP_nz : Γ ⊢[PRAAx] nonzero (determinant
      (matMul (starAdjoint (basisTraceGram E C h) B v w h)
        (matMul G B (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) (w * h))) :
    let T₀ := basisTraceGram E C h
    let P_B := matMul (starAdjoint T₀ B v w h) (matMul G B (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)
    Γ ⊢[PRAAx] hasFullColRank p B (v * h) (w * h) ⋏
      zle (ZT.ofNat two * rowLatticeVal p B (v * h) (w * h) - ZT.ofNat w * value p (determinant T₀ h))
        (value p (algNorm E h (blockAlgDetCoords uAlg P_B w h))) := by
  intro T₀ P_B
  have hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h := hS.andE₁.andE₁
  have hwh : Γ ⊢[PRAAx] le (w * h) (v * h) := mul_le_mul_right h hwv
  have hIntTF : Γ ⊢[PRAAx] integralRect p (traceForm T₀ G v h) (v * h) (v * h) :=
    integralRect_traceForm p T₀ G v h hp hT₀_int hG_int
  have hPull : Γ ⊢[PRAAx] matEq (metricGram (traceForm T₀ G v h) B (v * h) (w * h))
      (traceForm T₀ P_B w h) (w * h) (w * h) :=
    traceForm_pullback_starAdjoint T₀ G B v w h hT₀_nz
  have hP_alg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg w w h P_B :=
    isBlockAlgMat_matMul hAlg (isBlockAlgMat_starAdjoint hS hT₀_nz hB_alg)
      (isBlockAlgMat_matMul hAlg hG_alg hB_alg)
  have hValTF := val_determinant_traceForm_blockAlgMat p E uAlg T₀ P_B w h hp hF hh hT₀_nz hP_alg hP_nz
  have hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram (traceForm T₀ G v h) B (v * h) (w * h)) (w * h)) :=
    nonzero_of_rationalEq hValTF.andE₁
      (determinant_congr_matEq (metricGram (traceForm T₀ G v h) B (v * h) (w * h))
        (traceForm T₀ P_B w h) (w * h) hPull)
  have hLat := determinant_quadForm_ge_two_rowLatticeVal p (traceForm T₀ G v h) B (v * h) (w * h)
    hp hwh hIntTF hGramNZ
  have hCong := congr_value p (determinant (metricGram (traceForm T₀ G v h) B (v * h) (w * h)) (w * h))
    (determinant (traceForm T₀ P_B w h) (w * h)) hp hValTF.andE₁
    (determinant_congr_matEq (metricGram (traceForm T₀ G v h) B (v * h) (w * h))
      (traceForm T₀ P_B w h) (w * h) hPull)
  refine .andI hLat.andE₁ ?_
  ipra_zle [metricGram] zsl hLat.andE₂ with -ZT.toZ_eq hCong.andE₂ - ZT.toZ_eq hValTF.andE₂

end LeanProofs.IPRA.Analysis.RationalBlockAlgebraLiftExchange
