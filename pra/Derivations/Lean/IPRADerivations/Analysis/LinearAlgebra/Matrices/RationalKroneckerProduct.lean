import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-!
# Rational Kronecker Products, Commutation Permutation, Determinant Law, and Unimodularity

General rational linear algebra module (outside `GRH/`):

1. **Euclidean block indexing & matrix/determinant helpers**:
   `lt_factor_left`, `lt_factor_right`, `kron_lt_mul`, `kron_quo_lt`, `qmul_middle_swap`,
   `matMul_congr_matEq`, and `determinant_zero`.
2. **Rational Kronecker product (`matKron`) & algebraic laws**:
   defines `matKron A B m₁ n₁ m₂ n₂` of shape `(m₁ * m₂) × (n₁ * n₂)`, proves
   `matKron_at`, `matKron_read`, congruence, transpose compatibility, identity
   `I_{m₁} ⊗ I_{m₂} = I_{m₁ m₂}`, scaling and addition/subtraction bilinearity,
   rectangular mixed-product law `(A₁ ⊗ B₁)(A₂ ⊗ B₂) = (A₁ A₂) ⊗ (B₁ B₂)` (`matMul_matKron`),
   symmetry preservation (`symmetric_matKron`), rectangular and square Gram compatibility
   (`metricGram_matKron`, `gramMatrix_matKron`), and metric-isometry closure.
3. **Stride/commutation permutation (`commPermMat`) & Kronecker commutation**:
   defines `commPermMat m₁ m₂`, proves left/right index-permutation formulas,
   inverse identity `commPermMat m₁ m₂ · commPermMat m₂ m₁ = I_{m₁ m₂}`, and rectangular
   commutation `commPermMat m₁ m₂ · (B ⊗ A) · commPermMat n₂ n₁ = A ⊗ B`.
4. **Kronecker determinant, valuation, and inverse laws**:
   proves `det(I_{m₁} ⊗ B) = (det B)^{m₁}`, `det(A ⊗ I_{m₂}) = (det A)^{m₂}`,
   `det(A ⊗ B) = (det A)^{m₂} (det B)^{m₁}` (`determinant_matKron`), exact `p`-valuation
   and nonvanishing (`val_determinant_matKron`, `nonzero_determinant_matKron`), and
   inverse multiplicativity `(A ⊗ B)⁻¹ = A⁻¹ ⊗ B⁻¹` (`ratInv_matKron`).
5. **Trace, metric adjoint, orthogonal projectors, and Hilbert–Schmidt multiplicativity**:
   proves `tr(A ⊗ B) = tr(A) tr(B)` (`matTrace_matKron`), rectangular metric adjoint
   compatibility `(A ⊗ B)* = A* ⊗ B*` (`rectMetricAdjoint_matKron`), self-adjoint and
   orthogonal-projector closure (`selfAdjoint_matKron`, `orthProjector_matKron`),
   explicit projector factorization `metricProjector_matKron`, and
   `hsInner_matKron` / `hsNormSq_matKron`.
6. **`p`-Local integrality & unimodularity**:
   proves `integralRect_matKron`, `unimodular_matKron`, `commPermMat_integral`, and
   `commPermMat_unimodular`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalKroneckerProduct

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open GaussianRationalMatrixFiniteSums
  (scalarDot subst_scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalHorner (qzero subst_qzero qadd qmul subst_qmul canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalFiniteSum
  (sum subst_sum sum_congr_bounded sum_index_congr multiplyBody multiply_body_at sum_multiply)
open GaussianRationalBlockSums (blockBody blockTotal block_body_at sum_blocks)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalGaussianEmbedding
  (scalarZero scalarOne embed subst_embed subst_scalarZero subst_scalarOne
    embed_congr embed_equal embed_eq_iff embed_zero embed_one embed_multiply embed_canonical)
open RationalArithmetic
  (add multiply negative recode subst_add subst_multiply subst_negative multiply_guard)
open RationalAlgebra
  (add_congr multiply_congr negative_congr add_commutative add_associative
    multiply_commutative multiply_associative multiply_add multiply_negative negative_involution)
open RationalArgmin (rationalLE rationalEq subst_rationalEq denominator_positive reflexive transitive antisymm)
open RationalDivision
  (divide subtract subst_subtract rationalEq_of_eq rationalEq_refl rationalEq_symm
    rationalEq_trans rationalEq_recode recode_eq_of_rationalEq
    rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr
    add_zero_left add_zero_right multiply_zero_left multiply_zero_right
    multiply_one_left multiply_one_right)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalLocalExceptional (matMul_add_right matMul_add_left matNeg_eq_scaleMat matInv_unique)
open RationalLocalInversion
  (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalMatrixAlgebra
  (isEq subst_isEq condVal subst_condVal isEq_of_eq isEq_of_ne eq_of_isEq_one
    condVal_one condVal_zero condVal_congr isEq_congr cell_congr
    identityMat subst_identityMat identityMat_diag identityMat_off
    matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
    matMul subst_matMul matMul_cell matMul_cell_embedding matMul_congr_left matMul_congr_right
    matMul_assoc matMul_id_left matMul_id_right
    determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat
    determinant_conj_inv qsum_single_term matEq_matMul_product
    unimodular subst_unimodular integralRect subst_integralRect integralRect_intro
    integralRect_at integralRect_matMul integral_congr integral_zero integral_one)
open RationalBlockTriangular (zeroMat subst_zeroMat matNeg subst_matNeg matNeg_at matNeg_congr_matEq
  matAdd subst_matAdd matAdd_at matAdd_congr_matEq matMul_zero_left matMul_zero_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalBlockMatrices
  (blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br
    determinant_blockDiag)
open RationalPositiveDefiniteInverse
  (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right ratInv_congr_matEq
    symmetric_to_matEq_transpose symmetric_of_matEq_transpose)
open RationalSymmetricFactorization (symmetric)
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matSub_at matSub_congr_matEq matTrace subst_matTrace
    matTrace_well_formed matTrace_congr_matEq diagSumBody inst2_diagSumBody
    metricGram subst_metricGram metricProjector subst_metricProjector)
open RationalMetricTraceInequalities
  (rectMetricAdjoint subst_rectMetricAdjoint hsInner subst_hsInner hsNormSq subst_hsNormSq
    isMetricIsometry selfAdjoint orthProjector)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix)
open RationalPrimeValuation (nonzero value value_multiply congr_value value_power powerLaw)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Euclidean Block Indexing & Basic Matrix/Scalar Helpers -/

private theorem ipra_le_add_right (a c : PTm n) : Γ ⊢[PRAAx] le a (a + c) :=
  LeanProofs.IPRA.le_add_right a c

private theorem ipra_add_le_add_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (c + a) (c + b) :=
  LeanProofs.IPRA.add_le_add_left c h

private theorem ipra_add_lt_add_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (c + a) (c + b) :=
  le_congr (add_succ c a) (.eqRefl (c + b)) (ipra_add_le_add_left c h)

private theorem ipra_le_of_add_le_add_right {a b c : PTm n}
    (h : Γ ⊢[PRAAx] le (a + c) (b + c)) : Γ ⊢[PRAAx] le a b :=
  LeanProofs.IPRA.le_of_add_le_add_right h

private theorem ipra_lt_of_add_lt_add_left {a b c : PTm n}
    (h : Γ ⊢[PRAAx] lt (c + a) (c + b)) : Γ ⊢[PRAAx] lt a b :=
  ipra_le_of_add_le_add_right (le_congr ((add_succ c a).eqSymm.eqTrans (add_comm c (succ a)))
    (add_comm c b) h)

private theorem ipra_add_monus_lt {p q j : PTm n} (hpj : Γ ⊢[PRAAx] le p j)
    (hj : Γ ⊢[PRAAx] lt j (p + q)) : Γ ⊢[PRAAx] lt (monus j p) q :=
  ipra_lt_of_add_lt_add_left (lt_congr (eq_add_of_le hpj) (.eqRefl (p + q)) hj)

private theorem eq_of_rationalEq_wellFormed {a b : PTm n}
    (ha : Γ ⊢[PRAAx] wellFormed a) (hb : Γ ⊢[PRAAx] wellFormed b)
    (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] a ≐ b :=
  (normalize_fixed_point a ha).eqSymm.eqTrans
    ((recode_eq_of_rationalEq h).eqTrans (normalize_fixed_point b hb))

theorem lt_factor_right {r m₁ m₂ : PTm n} (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) :
    Γ ⊢[PRAAx] m₂ ≐ succ (pred m₂) := by
  refine .orE (zero_or_succ m₂) ?_ Prf.hyp0
  have hm0 : (m₂ ≐ zero) :: Γ ⊢[PRAAx] lt r zero :=
    lt_congr (.eqRefl r)
      ((by ipra_congr (var 0 * var 1 : PTm 2) with [.eqRefl m₁, Prf.hyp0] :
        (m₂ ≐ zero) :: Γ ⊢[PRAAx] m₁ * m₂ ≐ m₁ * zero).eqTrans (mul_zero m₁))
      hr.wk
  exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le r) hm0))

theorem lt_factor_left {r m₁ m₂ : PTm n} (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) :
    Γ ⊢[PRAAx] m₁ ≐ succ (pred m₁) :=
  lt_factor_right (lt_congr (.eqRefl r) (mul_comm m₁ m₂) hr)

private theorem succ_pred_of_lt {x y : PTm n} (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] y ≐ succ (pred y) := by
  refine .orE (zero_or_succ y) ?_ Prf.hyp0
  exact .botE _ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le x) (lt_congr (.eqRefl x) Prf.hyp0 h.wk)))

theorem kron_lt_mul {i₁ m₁ i₂ m₂ : PTm n}
    (hi₁ : Γ ⊢[PRAAx] lt i₁ m₁) (hi₂ : Γ ⊢[PRAAx] lt i₂ m₂) :
    Γ ⊢[PRAAx] lt (m₂ * i₁ + i₂) (m₁ * m₂) := by
  let d₁ := monus m₁ (succ i₁)
  let d₂ := monus m₂ (succ i₂)
  have h₁ := eq_add_of_le hi₁
  have h₂ := eq_add_of_le hi₂
  have hStep1 : Γ ⊢[PRAAx] m₁ * m₂ ≐ (m₂ * i₁ + m₂) + m₂ * d₁ :=
    (congrMul h₁ (.eqRefl m₂)).eqTrans
      ((congrMul (congrAdd (succ_eq_add_one i₁) (.eqRefl d₁)) (.eqRefl m₂)).eqTrans (by ipra_ring))
  have hStep2 : Γ ⊢[PRAAx] (m₂ * i₁ + m₂) + m₂ * d₁ ≐
      (m₂ * i₁ + ((i₂ + one) + d₂)) + m₂ * d₁ :=
    congrAdd (congrAdd (.eqRefl _) (h₂.eqTrans (congrAdd (succ_eq_add_one i₂) (.eqRefl d₂)))) (.eqRefl _)
  have hStep3 : Γ ⊢[PRAAx] (m₂ * i₁ + ((i₂ + one) + d₂)) + m₂ * d₁ ≐
      succ (m₂ * i₁ + i₂) + (d₂ + m₂ * d₁) :=
    (by ipra_ring : Γ ⊢[PRAAx] (m₂ * i₁ + ((i₂ + one) + d₂)) + m₂ * d₁ ≐
        ((m₂ * i₁ + i₂) + one) + (d₂ + m₂ * d₁)).eqTrans
      (congrAdd (succ_eq_add_one _).eqSymm (.eqRefl _))
  exact le_of_eq_add (hStep1.eqTrans (hStep2.eqTrans hStep3))

theorem kron_quo_lt {r m₁ m₂ : PTm n} (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) :
    Γ ⊢[PRAAx] lt (quo r m₂) m₁ :=
  Division.quo_lt_of_lt_mul (lt_factor_right hr) (lt_congr (.eqRefl r) (mul_comm m₁ m₂) hr)

theorem qmul_middle_swap (a b c d : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a b) (qmul c d) ≐ qmul (qmul a c) (qmul b d) := by
  have h1 : Γ ⊢[PRAAx] qmul b (qmul c d) ≐ qmul c (qmul b d) :=
    (qmul_associative b c d).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative b c) (.eqRefl d)).eqTrans (qmul_associative c b d))
  exact (qmul_associative a b (qmul c d)).eqTrans
    ((qmul_congr (.eqRefl a) h1).eqTrans (qmul_associative a c (qmul b d)).eqSymm)

theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

theorem determinant_zero (A : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant A zero) scalarOne := by
  have hZ : Γ ⊢[PRAAx] matEq A (identityMat zero) zero zero := by
    refine matEq_intro A (identityMat zero) zero zero ?_
    have h0 : Syn.shift (Syn.shift (zero : PTm n)) = zero := by simp [Syn.shift]
    have hz : (lt (var 0) (Syn.shift (Syn.shift (zero : PTm n))) ::
        lt (var 1) (Syn.shift (Syn.shift (zero : PTm n))) :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
        lt (var 0) zero := by
      rw [← h0]
      exact Prf.hyp0
    exact .botE _ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le (var 0)) hz))
  exact rationalEq_trans (determinant_congr_matEq A (identityMat zero) zero hZ)
    (determinant_identityMat zero)

/-! ## Section 1: Rational Kronecker Product `matKron` & Algebraic Laws -/

private def kronEntry (A B m₂ n₂ r c : PTm n) : PTm n :=
  multiply (cell A (quo r m₂) (quo c n₂)) (cell B (rem r m₂) (rem c n₂))

private def kronBody : PTm 3 :=
  kronEntry (fstT (fstT (var 2))) (sndT (fstT (var 2)))
    (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

/-- Rational Kronecker product `A ⊗ B : (m₁ * m₂) × (n₁ * n₂)` for `A : m₁ × n₁` and
`B : m₂ × n₂`, indexing rows by `m₂ * i₁ + i₂` and columns by `n₂ * j₁ + j₂`. -/
def matKron (A B m₁ n₁ m₂ n₂ : PTm n) : PTm n :=
  table kronBody (m₁ * m₂) (n₁ * n₂) (pairT (pairT A B) (pairT m₂ n₂))

ipra_subst kronEntry [subst_multiply, subst_cell, subst_ap2]
ipra_subst matKron [subst_table, subst_pairT, PTm.subst_mul]

theorem matKron_congr {A A' B B' m₁ m₁' n₁ n₁' m₂ m₂' n₂ n₂' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hm₁ : Γ ⊢[PRAAx] m₁ ≐ m₁') (hn₁ : Γ ⊢[PRAAx] n₁ ≐ n₁')
    (hm₂ : Γ ⊢[PRAAx] m₂ ≐ m₂') (hn₂ : Γ ⊢[PRAAx] n₂ ≐ n₂') :
    Γ ⊢[PRAAx] matKron A B m₁ n₁ m₂ n₂ ≐ matKron A' B' m₁' n₁' m₂' n₂' := by
  ipra_congr (matKron (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hA, hB, hm₁, hn₁, hm₂, hn₂] using [subst_matKron]

private theorem kronBody_at (A B m₂ n₂ r c : PTm n) :
    Γ ⊢[PRAAx] inst3 kronBody r c (pairT (pairT A B) (pairT m₂ n₂)) ≐ kronEntry A B m₂ n₂ r c := by
  have h1 := fst_pair (Γ := Γ) (pairT A B) (pairT m₂ n₂)
  have h2 := snd_pair (Γ := Γ) (pairT A B) (pairT m₂ n₂)
  have hA := (congrFst h1).eqTrans (fst_pair A B)
  have hB := (congrSnd h1).eqTrans (snd_pair A B)
  have hm₂ := (congrFst h2).eqTrans (fst_pair m₂ n₂)
  have hn₂ := (congrSnd h2).eqTrans (snd_pair m₂ n₂)
  simp only [inst3, kronBody, subst_kronEntry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact multiply_congr
    (cell_congr hA (congrAp2 quoF (.eqRefl r) hm₂) (congrAp2 quoF (.eqRefl c) hn₂))
    (cell_congr hB (congrAp2 remF (.eqRefl r) hm₂) (congrAp2 remF (.eqRefl c) hn₂))

theorem matKron_at (A B m₁ n₁ m₂ n₂ r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) (hc : Γ ⊢[PRAAx] lt c (n₁ * n₂)) :
    Γ ⊢[PRAAx] cell (matKron A B m₁ n₁ m₂ n₂) r c ≐
      multiply (cell A (quo r m₂) (quo c n₂)) (cell B (rem r m₂) (rem c n₂)) :=
  (table_lookup kronBody (m₁ * m₂) (n₁ * n₂) (pairT (pairT A B) (pairT m₂ n₂)) r c hr hc).eqTrans
    (kronBody_at A B m₂ n₂ r c)

theorem matKron_read (A B m₁ n₁ m₂ n₂ i₁ i₂ j₁ j₂ : PTm n)
    (hi₁ : Γ ⊢[PRAAx] lt i₁ m₁) (hi₂ : Γ ⊢[PRAAx] lt i₂ m₂)
    (hj₁ : Γ ⊢[PRAAx] lt j₁ n₁) (hj₂ : Γ ⊢[PRAAx] lt j₂ n₂) :
    Γ ⊢[PRAAx] cell (matKron A B m₁ n₁ m₂ n₂) (m₂ * i₁ + i₂) (n₂ * j₁ + j₂) ≐
      multiply (cell A i₁ j₁) (cell B i₂ j₂) := by
  have hr := kron_lt_mul hi₁ hi₂
  have hc := kron_lt_mul hj₁ hj₂
  have hQR := div_mod_unique_at (succ_pred_of_lt hi₂) (.eqRefl (m₂ * i₁ + i₂)) hi₂
  have hQC := div_mod_unique_at (succ_pred_of_lt hj₂) (.eqRefl (n₂ * j₁ + j₂)) hj₂
  exact (matKron_at A B m₁ n₁ m₂ n₂ _ _ hr hc).eqTrans
    (multiply_congr
      (cell_congr (.eqRefl A) hQR.andE₁ hQC.andE₁)
      (cell_congr (.eqRefl B) hQR.andE₂ hQC.andE₂))

theorem matKron_congr_matEq {A A' B B' m₁ n₁ m₂ n₂ : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' m₁ n₁) (hB : Γ ⊢[PRAAx] matEq B B' m₂ n₂) :
    Γ ⊢[PRAAx] matEq (matKron A B m₁ n₁ m₂ n₂) (matKron A' B' m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matKron, PTm.subst_mul]
  let A₂ := Syn.shift (Syn.shift A)
  let A₂' := Syn.shift (Syn.shift A')
  let B₂ := Syn.shift (Syn.shift B)
  let B₂' := Syn.shift (Syn.shift B')
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (n₁₂ * n₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] matEq A₂ A₂' m₁₂ n₁₂ := by
    simpa only [Δ, A₂, A₂', m₁₂, n₁₂, Fm.shift, Function.comp_apply, List.map_map, subst_matEq, Syn.shift]
      using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] matEq B₂ B₂' m₂₂ n₂₂ := by
    simpa only [Δ, B₂, B₂', m₂₂, n₂₂, Fm.shift, Function.comp_apply, List.map_map, subst_matEq, Syn.shift]
      using hB.shift.shift.wk.wk
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (n₁₂ * n₂₂) := Prf.hyp0
  have hL := matKron_at A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have hR := matKron_at A₂' B₂' m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have hCA := matEq_at hA₂ (kron_quo_lt hr) (kron_quo_lt hc)
  have hCB := matEq_at hB₂ (div_mod_at (x := r) (lt_factor_right hr)).andE₂
    (div_mod_at (x := c) (lt_factor_right hc)).andE₂
  exact rationalEq_trans (rationalEq_of_eq hL)
    (rationalEq_trans (rationalEq_multiply_congr hCA hCB) (rationalEq_of_eq hR.eqSymm))

theorem transpose_matKron (A B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))
      (matKron (transpose A m₁ n₁) (transpose B m₂ n₂) n₁ m₁ n₂ m₂) (n₁ * n₂) (m₁ * m₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_transpose, subst_matKron, PTm.subst_mul]
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (m₁₂ * m₂₂) :: lt r (n₁₂ * n₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (n₁₂ * n₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (m₁₂ * m₂₂) := Prf.hyp0
  have hqr := kron_quo_lt hr
  have hqc := kron_quo_lt hc
  have hrr := (div_mod_at (x := r) (lt_factor_right hr)).andE₂
  have hrc := (div_mod_at (x := c) (lt_factor_right hc)).andE₂
  have hT := transpose_lookup (matKron A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂) (m₁₂ * m₂₂) (n₁₂ * n₂₂) r c hr hc
  have hKron1 := matKron_at A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂ c r hc hr
  have hTA := transpose_lookup A₂ m₁₂ n₁₂ (quo r n₂₂) (quo c m₂₂) hqr hqc
  have hTB := transpose_lookup B₂ m₂₂ n₂₂ (rem r n₂₂) (rem c m₂₂) hrr hrc
  have hKron2 := matKron_at (transpose A₂ m₁₂ n₁₂) (transpose B₂ m₂₂ n₂₂) n₁₂ m₁₂ n₂₂ m₂₂ r c hr hc
  exact rationalEq_of_eq ((hT.eqTrans hKron1).eqTrans
    ((multiply_congr hTA.eqSymm hTB.eqSymm).eqTrans hKron2.eqSymm))

theorem matKron_id (m₁ m₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (identityMat m₁) (identityMat m₂) m₁ m₁ m₂ m₂)
      (identityMat (m₁ * m₂)) (m₁ * m₂) (m₁ * m₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matKron, subst_identityMat, PTm.subst_mul]
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (m₁₂ * m₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (m₁₂ * m₂₂) := Prf.hyp0
  have hm₂ := lt_factor_right hr
  have hqr := kron_quo_lt hr
  have hqc := kron_quo_lt hc
  have hdr := div_mod_at (x := r) hm₂
  have hdc := div_mod_at (x := c) hm₂
  have hKron := matKron_at (identityMat m₁₂) (identityMat m₂₂) m₁₂ m₁₂ m₂₂ m₂₂ r c hr hc
  refine .orE (eq_or_ne r c) ?_ ?_
  · have hr' : ((r ≐ c) :: Δ) ⊢[PRAAx] lt r (m₁₂ * m₂₂) := hr.wk
    have hc' : ((r ≐ c) :: Δ) ⊢[PRAAx] lt c (m₁₂ * m₂₂) := hc.wk
    have hqeq : ((r ≐ c) :: Δ) ⊢[PRAAx] quo r m₂₂ ≐ quo c m₂₂ := congrAp2 quoF Prf.hyp0 (.eqRefl m₂₂)
    have hreq : ((r ≐ c) :: Δ) ⊢[PRAAx] rem r m₂₂ ≐ rem c m₂₂ := congrAp2 remF Prf.hyp0 (.eqRefl m₂₂)
    have hI₁ := identityMat_diag m₁₂ (quo r m₂₂) (quo c m₂₂) hqr.wk hqc.wk hqeq
    have hI₂ := identityMat_diag m₂₂ (rem r m₂₂) (rem c m₂₂) hdr.andE₂.wk hdc.andE₂.wk hreq
    have hId := identityMat_diag (m₁₂ * m₂₂) r c hr' hc' Prf.hyp0
    have hMul := (multiply_congr hI₁ hI₂).eqTrans (multiply_one_left scalarOne)
    have hOne := rationalEq_trans (rationalEq_of_eq (hKron.wk.eqTrans hMul))
      (rationalEq_trans (rationalEq_recode scalarOne) (rationalEq_of_eq hId.eqSymm))
    exact hOne
  · refine .orE (eq_or_ne (quo r m₂₂) (quo c m₂₂)) ?_ ?_
    · refine .orE (eq_or_ne (rem r m₂₂) (rem c m₂₂)) ?_ ?_
      · have heq : ((rem r m₂₂ ≐ rem c m₂₂) :: (quo r m₂₂ ≐ quo c m₂₂) :: neg (r ≐ c) :: Δ) ⊢[PRAAx]
            r ≐ c :=
          hdr.andE₁.wk.wk.wk.eqTrans
            ((congrAdd (congrMul (.eqRefl m₂₂) Prf.hyp1) Prf.hyp0).eqTrans hdc.andE₁.wk.wk.wk.eqSymm)
        exact .botE _ (.impE Prf.hyp2 heq)
      · let Δ₁ := neg (rem r m₂₂ ≐ rem c m₂₂) :: (quo r m₂₂ ≐ quo c m₂₂) :: neg (r ≐ c) :: Δ
        have hI₂ := identityMat_off (Γ := Δ₁) m₂₂ (rem r m₂₂) (rem c m₂₂)
          hdr.andE₂.wk.wk.wk hdc.andE₂.wk.wk.wk Prf.hyp0
        have hId := identityMat_off (Γ := Δ₁) (m₁₂ * m₂₂) r c hr.wk.wk.wk hc.wk.wk.wk Prf.hyp2
        have hMul := (multiply_congr (.eqRefl (cell (identityMat m₁₂) (quo r m₂₂) (quo c m₂₂))) hI₂).eqTrans
          (multiply_zero_right _)
        exact rationalEq_of_eq ((hKron.wk.wk.wk.eqTrans hMul).eqTrans hId.eqSymm)
    · let Δ₂ := neg (quo r m₂₂ ≐ quo c m₂₂) :: neg (r ≐ c) :: Δ
      have hI₁ := identityMat_off (Γ := Δ₂) m₁₂ (quo r m₂₂) (quo c m₂₂) hqr.wk.wk hqc.wk.wk Prf.hyp0
      have hId := identityMat_off (Γ := Δ₂) (m₁₂ * m₂₂) r c hr.wk.wk hc.wk.wk Prf.hyp1
      have hMul := (multiply_congr hI₁ (.eqRefl (cell (identityMat m₂₂) (rem r m₂₂) (rem c m₂₂)))).eqTrans
        (multiply_zero_left _)
      exact rationalEq_of_eq ((hKron.wk.wk.eqTrans hMul).eqTrans hId.eqSymm)

theorem matKron_scale_left (s A B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (scaleMat s A m₁ n₁) B m₁ n₁ m₂ n₂)
      (scaleMat s (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂)) (m₁ * m₂) (n₁ * n₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matKron, subst_scaleMat, PTm.subst_mul]
  let s₂ := Syn.shift (Syn.shift s)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (n₁₂ * n₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (n₁₂ * n₂₂) := Prf.hyp0
  have h1 := matKron_at (scaleMat s₂ A₂ m₁₂ n₁₂) B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have h2 := scaleMat_at s₂ A₂ m₁₂ n₁₂ (quo r m₂₂) (quo c n₂₂) (kron_quo_lt hr) (kron_quo_lt hc)
  have h3 := multiply_congr h2 (.eqRefl (cell B₂ (rem r m₂₂) (rem c n₂₂)))
  have h4 := multiply_associative (Γ := Δ) s₂ (cell A₂ (quo r m₂₂) (quo c n₂₂)) (cell B₂ (rem r m₂₂) (rem c n₂₂))
  have h5 := matKron_at A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have h6 := scaleMat_at s₂ (matKron A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂) (m₁₂ * m₂₂) (n₁₂ * n₂₂) r c hr hc
  exact rationalEq_of_eq (((h1.eqTrans h3).eqTrans h4).eqTrans ((multiply_congr (.eqRefl s₂) h5.eqSymm).eqTrans h6.eqSymm))

theorem matKron_scale_right (s A B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron A (scaleMat s B m₂ n₂) m₁ n₁ m₂ n₂)
      (scaleMat s (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂)) (m₁ * m₂) (n₁ * n₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matKron, subst_scaleMat, PTm.subst_mul]
  let s₂ := Syn.shift (Syn.shift s)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (n₁₂ * n₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (n₁₂ * n₂₂) := Prf.hyp0
  let x := cell A₂ (quo r m₂₂) (quo c n₂₂)
  let y := cell B₂ (rem r m₂₂) (rem c n₂₂)
  have h1 := matKron_at A₂ (scaleMat s₂ B₂ m₂₂ n₂₂) m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have h2 := scaleMat_at s₂ B₂ m₂₂ n₂₂ (rem r m₂₂) (rem c n₂₂)
    (div_mod_at (x := r) (lt_factor_right hr)).andE₂ (div_mod_at (x := c) (lt_factor_right hc)).andE₂
  have h3 := multiply_congr (.eqRefl x) h2
  have h4 : Δ ⊢[PRAAx] multiply x (multiply s₂ y) ≐ multiply s₂ (multiply x y) :=
    (multiply_associative x s₂ y).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative x s₂) (.eqRefl y)).eqTrans (multiply_associative s₂ x y))
  have h5 := matKron_at A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have h6 := scaleMat_at s₂ (matKron A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂) (m₁₂ * m₂₂) (n₁₂ * n₂₂) r c hr hc
  exact rationalEq_of_eq (((h1.eqTrans h3).eqTrans h4).eqTrans ((multiply_congr (.eqRefl s₂) h5.eqSymm).eqTrans h6.eqSymm))

theorem matKron_add_left (A₁ A₂ B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (matAdd A₁ A₂ m₁ n₁) B m₁ n₁ m₂ n₂)
      (matAdd (matKron A₁ B m₁ n₁ m₂ n₂) (matKron A₂ B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))
      (m₁ * m₂) (n₁ * n₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matKron, subst_matAdd, PTm.subst_mul]
  let A₁₂ := Syn.shift (Syn.shift A₁)
  let A₂₂ := Syn.shift (Syn.shift A₂)
  let B₂ := Syn.shift (Syn.shift B)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (n₁₂ * n₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (n₁₂ * n₂₂) := Prf.hyp0
  let b := cell B₂ (rem r m₂₂) (rem c n₂₂)
  have h1 := matKron_at (matAdd A₁₂ A₂₂ m₁₂ n₁₂) B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have h2 := matAdd_at A₁₂ A₂₂ m₁₂ n₁₂ (quo r m₂₂) (quo c n₂₂) (kron_quo_lt hr) (kron_quo_lt hc)
  have h3 := multiply_congr h2 (.eqRefl b)
  have hDist : Δ ⊢[PRAAx] multiply (add (cell A₁₂ (quo r m₂₂) (quo c n₂₂)) (cell A₂₂ (quo r m₂₂) (quo c n₂₂))) b ≐
      add (multiply (cell A₁₂ (quo r m₂₂) (quo c n₂₂)) b) (multiply (cell A₂₂ (quo r m₂₂) (quo c n₂₂)) b) :=
    (multiply_commutative _ b).eqTrans ((multiply_add b _ _).eqTrans
      (add_congr (multiply_commutative b _) (multiply_commutative b _)))
  have hK1 := matKron_at A₁₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have hK2 := matKron_at A₂₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have hAdd := matAdd_at (matKron A₁₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂) (matKron A₂₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂)
    (m₁₂ * m₂₂) (n₁₂ * n₂₂) r c hr hc
  exact rationalEq_of_eq (((h1.eqTrans h3).eqTrans hDist).eqTrans
    ((add_congr hK1.eqSymm hK2.eqSymm).eqTrans hAdd.eqSymm))

theorem matKron_add_right (A B₁ B₂ m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron A (matAdd B₁ B₂ m₂ n₂) m₁ n₁ m₂ n₂)
      (matAdd (matKron A B₁ m₁ n₁ m₂ n₂) (matKron A B₂ m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))
      (m₁ * m₂) (n₁ * n₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matKron, subst_matAdd, PTm.subst_mul]
  let A₂ := Syn.shift (Syn.shift A)
  let B₁₂ := Syn.shift (Syn.shift B₁)
  let B₂₂ := Syn.shift (Syn.shift B₂)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (n₁₂ * n₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (n₁₂ * n₂₂) := Prf.hyp0
  let a := cell A₂ (quo r m₂₂) (quo c n₂₂)
  have h1 := matKron_at A₂ (matAdd B₁₂ B₂₂ m₂₂ n₂₂) m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have h2 := matAdd_at B₁₂ B₂₂ m₂₂ n₂₂ (rem r m₂₂) (rem c n₂₂)
    (div_mod_at (x := r) (lt_factor_right hr)).andE₂ (div_mod_at (x := c) (lt_factor_right hc)).andE₂
  have h3 := multiply_congr (.eqRefl a) h2
  have hDist := multiply_add (Γ := Δ) a (cell B₁₂ (rem r m₂₂) (rem c n₂₂)) (cell B₂₂ (rem r m₂₂) (rem c n₂₂))
  have hK1 := matKron_at A₂ B₁₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have hK2 := matKron_at A₂ B₂₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have hAdd := matAdd_at (matKron A₂ B₁₂ m₁₂ n₁₂ m₂₂ n₂₂) (matKron A₂ B₂₂ m₁₂ n₁₂ m₂₂ n₂₂)
    (m₁₂ * m₂₂) (n₁₂ * n₂₂) r c hr hc
  exact rationalEq_of_eq (((h1.eqTrans h3).eqTrans hDist).eqTrans
    ((add_congr hK1.eqSymm hK2.eqSymm).eqTrans hAdd.eqSymm))

theorem matKron_neg_left (A B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (matNeg A m₁ n₁) B m₁ n₁ m₂ n₂)
      (matNeg (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂)) (m₁ * m₂) (n₁ * n₂) :=
  matEq_trans (matKron_congr_matEq (matNeg_eq_scaleMat A m₁ n₁) (matEq_refl B m₂ n₂))
    (matEq_trans (matKron_scale_left (negative scalarOne) A B m₁ n₁ m₂ n₂)
      (matEq_symm (matNeg_eq_scaleMat (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))))

theorem matKron_neg_right (A B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron A (matNeg B m₂ n₂) m₁ n₁ m₂ n₂)
      (matNeg (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂)) (m₁ * m₂) (n₁ * n₂) :=
  matEq_trans (matKron_congr_matEq (matEq_refl A m₁ n₁) (matNeg_eq_scaleMat B m₂ n₂))
    (matEq_trans (matKron_scale_right (negative scalarOne) A B m₁ n₁ m₂ n₂)
      (matEq_symm (matNeg_eq_scaleMat (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))))

theorem matKron_sub_left (A₁ A₂ B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (matSub A₁ A₂ m₁ n₁) B m₁ n₁ m₂ n₂)
      (matSub (matKron A₁ B m₁ n₁ m₂ n₂) (matKron A₂ B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))
      (m₁ * m₂) (n₁ * n₂) :=
  matEq_trans (matKron_add_left A₁ (matNeg A₂ m₁ n₁) B m₁ n₁ m₂ n₂)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matKron_neg_left A₂ B m₁ n₁ m₂ n₂))

theorem matKron_sub_right (A B₁ B₂ m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron A (matSub B₁ B₂ m₂ n₂) m₁ n₁ m₂ n₂)
      (matSub (matKron A B₁ m₁ n₁ m₂ n₂) (matKron A B₂ m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))
      (m₁ * m₂) (n₁ * n₂) :=
  matEq_trans (matKron_add_right A B₁ (matNeg B₂ m₂ n₂) m₁ n₁ m₂ n₂)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matKron_neg_right A B₂ m₁ n₁ m₂ n₂))

theorem matMul_matKron (A₁ B₁ A₂ B₂ m₁ k₁ n₁ m₂ k₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (matKron A₁ B₁ m₁ k₁ m₂ k₂) (matKron A₂ B₂ k₁ n₁ k₂ n₂) (m₁ * m₂) (k₁ * k₂) (n₁ * n₂))
      (matKron (matMul A₁ A₂ m₁ k₁ n₁) (matMul B₁ B₂ m₂ k₂ n₂) m₁ n₁ m₂ n₂)
      (m₁ * m₂) (n₁ * n₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_matKron, PTm.subst_mul]
  let A₁₂ := Syn.shift (Syn.shift A₁)
  let B₁₂ := Syn.shift (Syn.shift B₁)
  let A₂₂ := Syn.shift (Syn.shift A₂)
  let B₂₂ := Syn.shift (Syn.shift B₂)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let k₁₂ := Syn.shift (Syn.shift k₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let k₂₂ := Syn.shift (Syn.shift k₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (n₁₂ * n₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (n₁₂ * n₂₂) := Prf.hyp0
  let K₁ := matKron A₁₂ B₁₂ m₁₂ k₁₂ m₂₂ k₂₂
  let K₂ := matKron A₂₂ B₂₂ k₁₂ n₁₂ k₂₂ n₂₂
  let r₁ := quo r m₂₂
  let r₂ := rem r m₂₂
  let c₁ := quo c n₂₂
  let c₂ := rem c n₂₂
  have hm₂ := lt_factor_right hr
  have hn₂ := lt_factor_right hc
  have hr₁ : Δ ⊢[PRAAx] lt r₁ m₁₂ := kron_quo_lt hr
  have hc₁ : Δ ⊢[PRAAx] lt c₁ n₁₂ := kron_quo_lt hc
  have hdr := div_mod_at (x := r) hm₂
  have hdc := div_mod_at (x := c) hn₂
  have hr₂ : Δ ⊢[PRAAx] lt r₂ m₂₂ := hdr.andE₂
  have hc₂ : Δ ⊢[PRAAx] lt c₂ n₂₂ := hdc.andE₂
  let dataK := scalarData (matrix K₁ (m₁₂ * m₂₂) (k₁₂ * k₂₂)) (matrix K₂ (k₁₂ * k₂₂) (n₁₂ * n₂₂)) r c
  let dataA := scalarData (matrix A₁₂ m₁₂ k₁₂) (matrix A₂₂ k₁₂ n₁₂) r₁ c₁
  let dataB := scalarData (matrix B₁₂ m₂₂ k₂₂) (matrix B₂₂ k₂₂ n₂₂) r₂ c₂
  let SB := sum scalarBody k₂₂ dataB
  have hL : Δ ⊢[PRAAx] embed (cell (matMul K₁ K₂ (m₁₂ * m₂₂) (k₁₂ * k₂₂) (n₁₂ * n₂₂)) r c) ≐
      blockTotal scalarBody k₂₂ k₁₂ dataK :=
    (matMul_cell_embedding K₁ K₂ (m₁₂ * m₂₂) (k₁₂ * k₂₂) (n₁₂ * n₂₂) r c hr hc).eqTrans
      ((sum_index_congr scalarBody (mul_comm k₁₂ k₂₂) (.eqRefl dataK)).eqTrans
        (sum_blocks scalarBody k₂₂ k₁₂ dataK))
  have hR : Δ ⊢[PRAAx] embed (cell (matKron (matMul A₁₂ A₂₂ m₁₂ k₁₂ n₁₂) (matMul B₁₂ B₂₂ m₂₂ k₂₂ n₂₂)
      m₁₂ n₁₂ m₂₂ n₂₂) r c) ≐ sum (multiplyBody scalarBody) k₁₂ (pairT SB dataA) :=
    (embed_congr (matKron_at _ _ _ _ _ _ r c hr hc)).eqTrans
      ((embed_multiply _ _).eqTrans
        ((qmul_congr (matMul_cell_embedding A₁₂ A₂₂ m₁₂ k₁₂ n₁₂ r₁ c₁ hr₁ hc₁)
            (matMul_cell_embedding B₁₂ B₂₂ m₂₂ k₂₂ n₂₂ r₂ c₂ hr₂ hc₂)).eqTrans
          ((qmul_commutative (sum scalarBody k₁₂ dataA) SB).eqTrans
            (sum_multiply scalarBody SB k₁₂ dataA).eqSymm)))
  have hMid : Δ ⊢[PRAAx] blockTotal scalarBody k₂₂ k₁₂ dataK ≐
      sum (multiplyBody scalarBody) k₁₂ (pairT SB dataA) := by
    unfold blockTotal
    refine GaussianRationalFiniteSum.sum_congr_bounded (blockBody scalarBody) (multiplyBody scalarBody) k₁₂
      (pairT k₂₂ dataK) (pairT SB dataA) (.allI (.impI ?_))
    let j₁ : PTm (n + 3) := var 0
    let A₁₃ := Syn.shift A₁₂
    let B₁₃ := Syn.shift B₁₂
    let A₂₃ := Syn.shift A₂₂
    let B₂₃ := Syn.shift B₂₂
    let m₁₃ := Syn.shift m₁₂
    let k₁₃ := Syn.shift k₁₂
    let n₁₃ := Syn.shift n₁₂
    let m₂₃ := Syn.shift m₂₂
    let k₂₃ := Syn.shift k₂₂
    let n₂₃ := Syn.shift n₂₂
    let r₃ := Syn.shift r
    let c₃ := Syn.shift c
    let r₁₃ := Syn.shift r₁
    let r₂₃ := Syn.shift r₂
    let c₁₃ := Syn.shift c₁
    let c₂₃ := Syn.shift c₂
    let K₁₃ := Syn.shift K₁
    let K₂₃ := Syn.shift K₂
    let dataK₃ := Syn.shift dataK
    let dataA₃ := Syn.shift dataA
    let dataB₃ := Syn.shift dataB
    let SB₃ := Syn.shift SB
    let Δ' := lt j₁ k₁₃ :: Δ.map Fm.shift
    have hj₁ : Δ' ⊢[PRAAx] lt j₁ k₁₃ := Prf.hyp0
    have hr₁₃ : Δ' ⊢[PRAAx] lt r₁₃ m₁₃ := (Order.shift_lt hr₁).wk
    have hc₁₃ : Δ' ⊢[PRAAx] lt c₁₃ n₁₃ := (Order.shift_lt hc₁).wk
    have hr₂₃ : Δ' ⊢[PRAAx] lt r₂₃ m₂₃ := (Order.shift_lt hr₂).wk
    have hc₂₃ : Δ' ⊢[PRAAx] lt c₂₃ n₂₃ := (Order.shift_lt hc₂).wk
    have hdr₃ : Δ' ⊢[PRAAx] r₃ ≐ m₂₃ * r₁₃ + r₂₃ := by
      simpa only [Δ', r₃, m₂₃, r₁₃, r₂₃, Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
        Syn.shift] using hdr.andE₁.shift.wk
    have hdc₃ : Δ' ⊢[PRAAx] c₃ ≐ n₂₃ * c₁₃ + c₂₃ := by
      simpa only [Δ', c₃, n₂₃, c₁₃, c₂₃, Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
        Syn.shift] using hdc.andE₁.shift.wk
    have hShift1 : Syn.shift (pairT k₂₂ dataK) = pairT k₂₃ dataK₃ := by
      simp only [k₂₃, dataK₃, Syn.shift, subst_pairT]
    have hShift2 : Syn.shift (pairT SB dataA) = pairT SB₃ dataA₃ := by
      simp only [SB₃, dataA₃, Syn.shift, subst_pairT]
    rw [hShift1, hShift2]
    let fac := qmul (cell (matrix A₁₃ m₁₃ k₁₃) r₁₃ j₁) (cell (matrix A₂₃ k₁₃ n₁₃) j₁ c₁₃)
    have hBlock : Δ' ⊢[PRAAx] inst2 (blockBody scalarBody) j₁ (pairT k₂₃ dataK₃) ≐
        sum (offB scalarBody) k₂₃ (pairT (k₂₃ * j₁) dataK₃) :=
      block_body_at scalarBody k₂₃ j₁ dataK₃
    have hdataA : dataA₃ = scalarData (matrix A₁₃ m₁₃ k₁₃) (matrix A₂₃ k₁₃ n₁₃) r₁₃ c₁₃ := by
      simp only [dataA₃, dataA, A₁₃, A₂₃, m₁₃, k₁₃, n₁₃, r₁₃, c₁₃, Syn.shift, subst_scalarData, subst_matrix]
    have hSB : SB₃ = sum scalarBody k₂₃ dataB₃ := by
      simp only [SB₃, SB, k₂₃, dataB₃, Syn.shift, subst_sum]
    have hMul : Δ' ⊢[PRAAx] inst2 (multiplyBody scalarBody) j₁ (pairT SB₃ dataA₃) ≐
        sum (multiplyBody scalarBody) k₂₃ (pairT fac dataB₃) := by
      rw [hdataA, hSB]
      exact (GaussianRationalFiniteSum.multiply_body_at scalarBody (sum scalarBody k₂₃ dataB₃) j₁ _).eqTrans
        ((qmul_congr (.eqRefl _) (scalar_body_at (matrix A₁₃ m₁₃ k₁₃) (matrix A₂₃ k₁₃ n₁₃) r₁₃ c₁₃ j₁)).eqTrans
          ((qmul_commutative (sum scalarBody k₂₃ dataB₃) fac).eqTrans
            (sum_multiply scalarBody fac k₂₃ dataB₃).eqSymm))
    refine hBlock.eqTrans (Prf.eqTrans ?_ hMul.eqSymm)
    refine GaussianRationalFiniteSum.sum_congr_bounded (offB scalarBody) (multiplyBody scalarBody) k₂₃
      (pairT (k₂₃ * j₁) dataK₃) (pairT fac dataB₃) (.allI (.impI ?_))
    let j₂ : PTm (n + 4) := var 0
    let A₁₄ := Syn.shift A₁₃
    let B₁₄ := Syn.shift B₁₃
    let A₂₄ := Syn.shift A₂₃
    let B₂₄ := Syn.shift B₂₃
    let m₁₄ := Syn.shift m₁₃
    let k₁₄ := Syn.shift k₁₃
    let n₁₄ := Syn.shift n₁₃
    let m₂₄ := Syn.shift m₂₃
    let k₂₄ := Syn.shift k₂₃
    let n₂₄ := Syn.shift n₂₃
    let j₁₄ := Syn.shift j₁
    let r₄ := Syn.shift r₃
    let c₄ := Syn.shift c₃
    let r₁₄ := Syn.shift r₁₃
    let r₂₄ := Syn.shift r₂₃
    let c₁₄ := Syn.shift c₁₃
    let c₂₄ := Syn.shift c₂₃
    let K₁₄ := Syn.shift K₁₃
    let K₂₄ := Syn.shift K₂₃
    let dataK₄ := Syn.shift dataK₃
    let dataB₄ := Syn.shift dataB₃
    let fac₄ := Syn.shift fac
    let Δ'' := lt j₂ k₂₄ :: Δ'.map Fm.shift
    have hj₁₄ : Δ'' ⊢[PRAAx] lt j₁₄ k₁₄ := (Order.shift_lt hj₁).wk
    have hj₂ : Δ'' ⊢[PRAAx] lt j₂ k₂₄ := Prf.hyp0
    have hr₁₄ : Δ'' ⊢[PRAAx] lt r₁₄ m₁₄ := (Order.shift_lt hr₁₃).wk
    have hc₁₄ : Δ'' ⊢[PRAAx] lt c₁₄ n₁₄ := (Order.shift_lt hc₁₃).wk
    have hr₂₄ : Δ'' ⊢[PRAAx] lt r₂₄ m₂₄ := (Order.shift_lt hr₂₃).wk
    have hc₂₄ : Δ'' ⊢[PRAAx] lt c₂₄ n₂₄ := (Order.shift_lt hc₂₃).wk
    have hdr₄ : Δ'' ⊢[PRAAx] r₄ ≐ m₂₄ * r₁₄ + r₂₄ := by
      simpa only [Δ'', r₄, m₂₄, r₁₄, r₂₄, Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
        Syn.shift] using hdr₃.shift.wk
    have hdc₄ : Δ'' ⊢[PRAAx] c₄ ≐ n₂₄ * c₁₄ + c₂₄ := by
      simpa only [Δ'', c₄, n₂₄, c₁₄, c₂₄, Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
        Syn.shift] using hdc₃.shift.wk
    have hk_row : Δ'' ⊢[PRAAx] lt (k₂₄ * j₁₄ + j₂) (k₁₄ * k₂₄) := kron_lt_mul hj₁₄ hj₂
    have hr_row : Δ'' ⊢[PRAAx] lt r₄ (m₁₄ * m₂₄) :=
      lt_congr hdr₄.eqSymm (.eqRefl _) (kron_lt_mul hr₁₄ hr₂₄)
    have hc_col : Δ'' ⊢[PRAAx] lt c₄ (n₁₄ * n₂₄) :=
      lt_congr hdc₄.eqSymm (.eqRefl _) (kron_lt_mul hc₁₄ hc₂₄)
    have hShift3 : Syn.shift (pairT (k₂₃ * j₁) dataK₃) = pairT (k₂₄ * j₁₄) dataK₄ := by
      simp only [k₂₄, j₁₄, dataK₄, Syn.shift, subst_pairT, PTm.subst_mul]
    have hShift4 : Syn.shift (pairT fac dataB₃) = pairT fac₄ dataB₄ := by
      simp only [fac₄, dataB₄, Syn.shift, subst_pairT]
    have hdataK : dataK₄ = scalarData (matrix K₁₄ (m₁₄ * m₂₄) (k₁₄ * k₂₄))
        (matrix K₂₄ (k₁₄ * k₂₄) (n₁₄ * n₂₄)) r₄ c₄ := by
      simp only [dataK₄, dataK₃, dataK, K₁₄, K₁₃, K₂₄, K₂₃, m₁₄, m₁₃, m₂₄, m₂₃,
        k₁₄, k₁₃, k₂₄, k₂₃, n₁₄, n₁₃, n₂₄, n₂₃, r₄, r₃, c₄, c₃,
        Syn.shift, subst_scalarData, subst_matrix, PTm.subst_mul]
    have hdataB : dataB₄ = scalarData (matrix B₁₄ m₂₄ k₂₄) (matrix B₂₄ k₂₄ n₂₄) r₂₄ c₂₄ := by
      simp only [dataB₄, dataB₃, dataB, B₁₄, B₁₃, B₂₄, B₂₃, m₂₄, m₂₃, k₂₄, k₂₃, n₂₄, n₂₃,
        r₂₄, r₂₃, c₂₄, c₂₃, Syn.shift, subst_scalarData, subst_matrix]
    have hfac : fac₄ = qmul (cell (matrix A₁₄ m₁₄ k₁₄) r₁₄ j₁₄) (cell (matrix A₂₄ k₁₄ n₁₄) j₁₄ c₁₄) := by
      simp only [fac₄, fac, A₁₄, A₂₄, m₁₄, k₁₄, n₁₄, r₁₄, c₁₄, j₁₄,
        Syn.shift, subst_qmul, subst_cell, subst_matrix]
    rw [hShift3, hShift4]
    have hLHS_in : Δ'' ⊢[PRAAx] inst2 (offB scalarBody) j₂ (pairT (k₂₄ * j₁₄) dataK₄) ≐
        qmul (qmul (embed (cell A₁₄ r₁₄ j₁₄)) (embed (cell B₁₄ r₂₄ j₂)))
             (qmul (embed (cell A₂₄ j₁₄ c₁₄)) (embed (cell B₂₄ j₂ c₂₄))) := by
      rw [hdataK]
      have hK14 : K₁₄ = matKron A₁₄ B₁₄ m₁₄ k₁₄ m₂₄ k₂₄ := by
        simp only [K₁₄, K₁₃, K₁, A₁₄, A₁₃, B₁₄, B₁₃, m₁₄, m₁₃, k₁₄, k₁₃, m₂₄, m₂₃, k₂₄, k₂₃,
          Syn.shift, subst_matKron]
      have hK24 : K₂₄ = matKron A₂₄ B₂₄ k₁₄ n₁₄ k₂₄ n₂₄ := by
        simp only [K₂₄, K₂₃, K₂, A₂₄, A₂₃, B₂₄, B₂₃, k₁₄, k₁₃, n₁₄, n₁₃, k₂₄, k₂₃, n₂₄, n₂₃,
          Syn.shift, subst_matKron]
      have s1 := (LeanProofs.IPRA.inst2_offB_pair (Γ := Δ'') scalarBody j₂ (k₂₄ * j₁₄)
        (scalarData (matrix K₁₄ (m₁₄ * m₂₄) (k₁₄ * k₂₄))
          (matrix K₂₄ (k₁₄ * k₂₄) (n₁₄ * n₂₄)) r₄ c₄)).eqTrans
        (scalar_body_at (matrix K₁₄ (m₁₄ * m₂₄) (k₁₄ * k₂₄))
          (matrix K₂₄ (k₁₄ * k₂₄) (n₁₄ * n₂₄)) r₄ c₄ (k₂₄ * j₁₄ + j₂))
      have hcK1 : Δ'' ⊢[PRAAx] cell K₁₄ r₄ (k₂₄ * j₁₄ + j₂) ≐
          multiply (cell A₁₄ r₁₄ j₁₄) (cell B₁₄ r₂₄ j₂) := by
        rw [hK14]
        exact (cell_congr (.eqRefl _) hdr₄ (.eqRefl _)).eqTrans
          (matKron_read A₁₄ B₁₄ m₁₄ k₁₄ m₂₄ k₂₄ r₁₄ r₂₄ j₁₄ j₂ hr₁₄ hr₂₄ hj₁₄ hj₂)
      have sK1 : Δ'' ⊢[PRAAx] cell (matrix K₁₄ (m₁₄ * m₂₄) (k₁₄ * k₂₄)) r₄ (k₂₄ * j₁₄ + j₂) ≐
          qmul (embed (cell A₁₄ r₁₄ j₁₄)) (embed (cell B₁₄ r₂₄ j₂)) :=
        (RationalRowSpanGaussianEmbedding.matrix_lookup K₁₄ (m₁₄ * m₂₄) (k₁₄ * k₂₄) r₄ (k₂₄ * j₁₄ + j₂)
          hr_row hk_row).eqTrans ((embed_congr hcK1).eqTrans (embed_multiply _ _))
      have hcK2 : Δ'' ⊢[PRAAx] cell K₂₄ (k₂₄ * j₁₄ + j₂) c₄ ≐
          multiply (cell A₂₄ j₁₄ c₁₄) (cell B₂₄ j₂ c₂₄) := by
        rw [hK24]
        exact (cell_congr (.eqRefl _) (.eqRefl _) hdc₄).eqTrans
          (matKron_read A₂₄ B₂₄ k₁₄ n₁₄ k₂₄ n₂₄ j₁₄ j₂ c₁₄ c₂₄ hj₁₄ hj₂ hc₁₄ hc₂₄)
      have sK2 : Δ'' ⊢[PRAAx] cell (matrix K₂₄ (k₁₄ * k₂₄) (n₁₄ * n₂₄)) (k₂₄ * j₁₄ + j₂) c₄ ≐
          qmul (embed (cell A₂₄ j₁₄ c₁₄)) (embed (cell B₂₄ j₂ c₂₄)) :=
        (RationalRowSpanGaussianEmbedding.matrix_lookup K₂₄ (k₁₄ * k₂₄) (n₁₄ * n₂₄) (k₂₄ * j₁₄ + j₂) c₄
          hk_row hc_col).eqTrans ((embed_congr hcK2).eqTrans (embed_multiply _ _))
      exact s1.eqTrans (qmul_congr sK1 sK2)
    have hRHS_in : Δ'' ⊢[PRAAx] inst2 (multiplyBody scalarBody) j₂ (pairT fac₄ dataB₄) ≐
        qmul (qmul (embed (cell A₁₄ r₁₄ j₁₄)) (embed (cell A₂₄ j₁₄ c₁₄)))
             (qmul (embed (cell B₁₄ r₂₄ j₂)) (embed (cell B₂₄ j₂ c₂₄))) := by
      rw [hdataB, hfac]
      have sA1 := RationalRowSpanGaussianEmbedding.matrix_lookup (Γ := Δ'') A₁₄ m₁₄ k₁₄ r₁₄ j₁₄ hr₁₄ hj₁₄
      have sA2 := RationalRowSpanGaussianEmbedding.matrix_lookup (Γ := Δ'') A₂₄ k₁₄ n₁₄ j₁₄ c₁₄ hj₁₄ hc₁₄
      have sB1 := RationalRowSpanGaussianEmbedding.matrix_lookup (Γ := Δ'') B₁₄ m₂₄ k₂₄ r₂₄ j₂ hr₂₄ hj₂
      have sB2 := RationalRowSpanGaussianEmbedding.matrix_lookup (Γ := Δ'') B₂₄ k₂₄ n₂₄ j₂ c₂₄ hj₂ hc₂₄
      exact (GaussianRationalFiniteSum.multiply_body_at scalarBody
          (qmul (cell (matrix A₁₄ m₁₄ k₁₄) r₁₄ j₁₄) (cell (matrix A₂₄ k₁₄ n₁₄) j₁₄ c₁₄)) j₂
          (scalarData (matrix B₁₄ m₂₄ k₂₄) (matrix B₂₄ k₂₄ n₂₄) r₂₄ c₂₄)).eqTrans
        (qmul_congr (qmul_congr sA1 sA2)
          ((scalar_body_at (matrix B₁₄ m₂₄ k₂₄) (matrix B₂₄ k₂₄ n₂₄) r₂₄ c₂₄ j₂).eqTrans
            (qmul_congr sB1 sB2)))
    exact hLHS_in.eqTrans ((qmul_middle_swap _ _ _ _).eqTrans hRHS_in.eqSymm)
  exact (embed_eq_iff _ _).iffMp (hL.eqTrans (hMid.eqTrans hR.eqSymm))

theorem symmetric_matKron (A B m₁ m₂ : PTm n)
    (hA : Γ ⊢[PRAAx] symmetric A m₁) (hB : Γ ⊢[PRAAx] symmetric B m₂) :
    Γ ⊢[PRAAx] symmetric (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) :=
  symmetric_of_matEq_transpose
    (matEq_trans (transpose_matKron A B m₁ m₁ m₂ m₂)
      (matKron_congr_matEq (symmetric_to_matEq_transpose hA) (symmetric_to_matEq_transpose hB)))

theorem metricGram_matKron (G₁ G₂ V₁ V₂ m₁ r₁ m₂ r₂ : PTm n) :
    Γ ⊢[PRAAx] matEq
      (metricGram (matKron G₁ G₂ m₁ m₁ m₂ m₂) (matKron V₁ V₂ m₁ r₁ m₂ r₂) (m₁ * m₂) (r₁ * r₂))
      (matKron (metricGram G₁ V₁ m₁ r₁) (metricGram G₂ V₂ m₂ r₂) r₁ r₁ r₂ r₂)
      (r₁ * r₂) (r₁ * r₂) := by
  have p1 : Γ ⊢[PRAAx] matEq
      (matMul (transpose (matKron V₁ V₂ m₁ r₁ m₂ r₂) (m₁ * m₂) (r₁ * r₂))
        (matKron G₁ G₂ m₁ m₁ m₂ m₂) (r₁ * r₂) (m₁ * m₂) (m₁ * m₂))
      (matKron (matMul (transpose V₁ m₁ r₁) G₁ r₁ m₁ m₁) (matMul (transpose V₂ m₂ r₂) G₂ r₂ m₂ m₂) r₁ m₁ r₂ m₂)
      (r₁ * r₂) (m₁ * m₂) :=
    matEq_trans (matMul_congr_left (matKron G₁ G₂ m₁ m₁ m₂ m₂) (r₁ * r₂) (m₁ * m₂) (m₁ * m₂)
        (transpose_matKron V₁ V₂ m₁ r₁ m₂ r₂))
      (matMul_matKron (transpose V₁ m₁ r₁) (transpose V₂ m₂ r₂) G₁ G₂ r₁ m₁ m₁ r₂ m₂ m₂)
  exact matEq_trans (matMul_congr_left (matKron V₁ V₂ m₁ r₁ m₂ r₂) (r₁ * r₂) (m₁ * m₂) (r₁ * r₂) p1)
    (matMul_matKron (matMul (transpose V₁ m₁ r₁) G₁ r₁ m₁ m₁) (matMul (transpose V₂ m₂ r₂) G₂ r₂ m₂ m₂)
      V₁ V₂ r₁ m₁ r₁ r₂ m₂ r₂)

theorem gramMatrix_matKron (G₁ G₂ Y₁ Y₂ m₁ m₂ : PTm n) :
    Γ ⊢[PRAAx] matEq
      (gramMatrix (matKron G₁ G₂ m₁ m₁ m₂ m₂) (matKron Y₁ Y₂ m₁ m₁ m₂ m₂) (m₁ * m₂))
      (matKron (gramMatrix G₁ Y₁ m₁) (gramMatrix G₂ Y₂ m₂) m₁ m₁ m₂ m₂)
      (m₁ * m₂) (m₁ * m₂) := by
  have gL : ∀ (G Y m : PTm n), Γ ⊢[PRAAx] matEq (gramMatrix G Y m) (metricGram G Y m m) m m := by
    intro G Y m
    unfold gramMatrix metricGram
    exact matEq_symm (matEq_trans
      (matMul_congr_left Y m m m (matEq_matMul_product (transpose Y m m) G m))
      (matEq_matMul_product (RationalMatrixProductDeterminant.product (transpose Y m m) G m) Y m))
  exact matEq_trans (gL (matKron G₁ G₂ m₁ m₁ m₂ m₂) (matKron Y₁ Y₂ m₁ m₁ m₂ m₂) (m₁ * m₂))
    (matEq_trans (metricGram_matKron G₁ G₂ Y₁ Y₂ m₁ m₁ m₂ m₂)
      (matKron_congr_matEq (matEq_symm (gL G₁ Y₁ m₁)) (matEq_symm (gL G₂ Y₂ m₂))))

theorem isMetricIsometry_matKron (G₁ G₂ U₁ U₂ m₁ m₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] isMetricIsometry G₁ U₁ m₁) (h₂ : Γ ⊢[PRAAx] isMetricIsometry G₂ U₂ m₂) :
    Γ ⊢[PRAAx] isMetricIsometry (matKron G₁ G₂ m₁ m₁ m₂ m₂) (matKron U₁ U₂ m₁ m₁ m₂ m₂) (m₁ * m₂) :=
  matEq_trans (metricGram_matKron G₁ G₂ U₁ U₂ m₁ m₁ m₂ m₂) (matKron_congr_matEq h₁ h₂)

/-! ## Section 2: Commutation Permutation Matrix `commPermMat` -/

private def commPermEntry (m₁ m₂ r c : PTm n) : PTm n :=
  condVal (isEq (quo r m₂) (rem c m₁))
    (condVal (isEq (rem r m₂) (quo c m₁)) scalarOne scalarZero)
    scalarZero

private def commPermBody : PTm 3 :=
  commPermEntry (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

/-- Stride-reversal permutation matrix `P(m₁, m₂) : (m₁ * m₂) × (m₁ * m₂)` sending
Kronecker index `m₁ * i₂ + i₁` to `m₂ * i₁ + i₂`. -/
def commPermMat (m₁ m₂ : PTm n) : PTm n :=
  table commPermBody (m₁ * m₂) (m₁ * m₂) (pairT m₁ m₂)

ipra_subst commPermEntry [subst_condVal, subst_isEq, subst_scalarOne, subst_scalarZero, subst_ap2]
ipra_subst commPermMat [subst_table, subst_pairT, PTm.subst_mul]

private theorem commPermBody_at (m₁ m₂ r c : PTm n) :
    Γ ⊢[PRAAx] inst3 commPermBody r c (pairT m₁ m₂) ≐ commPermEntry m₁ m₂ r c := by
  have h1 := fst_pair (Γ := Γ) m₁ m₂
  have h2 := snd_pair (Γ := Γ) m₁ m₂
  simp only [inst3, commPermBody, subst_commPermEntry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact condVal_congr
    (isEq_congr (congrAp2 quoF (.eqRefl r) h2) (congrAp2 remF (.eqRefl c) h1))
    (condVal_congr
      (isEq_congr (congrAp2 remF (.eqRefl r) h2) (congrAp2 quoF (.eqRefl c) h1))
      (.eqRefl scalarOne) (.eqRefl scalarZero))
    (.eqRefl scalarZero)

theorem commPermMat_at (m₁ m₂ r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) (hc : Γ ⊢[PRAAx] lt c (m₁ * m₂)) :
    Γ ⊢[PRAAx] cell (commPermMat m₁ m₂) r c ≐ commPermEntry m₁ m₂ r c :=
  (table_lookup commPermBody (m₁ * m₂) (m₁ * m₂) (pairT m₁ m₂) r c hr hc).eqTrans
    (commPermBody_at m₁ m₂ r c)

private theorem commPermMat_hit_lt (m₁ m₂ r : PTm n) (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) :
    Γ ⊢[PRAAx] lt (m₁ * rem r m₂ + quo r m₂) (m₁ * m₂) := by
  have hm₂ := lt_factor_right hr
  have hqr := kron_quo_lt hr
  have hrr := (div_mod_at (x := r) hm₂).andE₂
  exact lt_congr (.eqRefl _) (mul_comm m₂ m₁) (kron_lt_mul hrr hqr)

theorem commPermMat_hit (m₁ m₂ r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) (hc : Γ ⊢[PRAAx] lt c (m₁ * m₂))
    (heq : Γ ⊢[PRAAx] c ≐ m₁ * rem r m₂ + quo r m₂) :
    Γ ⊢[PRAAx] cell (commPermMat m₁ m₂) r c ≐ scalarOne := by
  have hqr := kron_quo_lt hr
  have hdm := div_mod_unique_at (lt_factor_left hr) heq hqr
  exact (commPermMat_at m₁ m₂ r c hr hc).eqTrans
    ((condVal_one (isEq_of_eq hdm.andE₂.eqSymm)).eqTrans
      (condVal_one (isEq_of_eq hdm.andE₁.eqSymm)))

theorem commPermMat_miss (m₁ m₂ r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) (hc : Γ ⊢[PRAAx] lt c (m₁ * m₂))
    (hne : Γ ⊢[PRAAx] neg (c ≐ m₁ * rem r m₂ + quo r m₂)) :
    Γ ⊢[PRAAx] cell (commPermMat m₁ m₂) r c ≐ scalarZero := by
  refine (commPermMat_at m₁ m₂ r c hr hc).eqTrans ?_
  have hm₁ := lt_factor_left hr
  have hdc := div_mod_at (x := c) hm₁
  refine .orE (eq_or_ne (quo r m₂) (rem c m₁)) ?_ ?_
  · refine .orE (eq_or_ne (rem r m₂) (quo c m₁)) ?_ ?_
    · have hcEq : ((rem r m₂ ≐ quo c m₁) :: (quo r m₂ ≐ rem c m₁) :: Γ) ⊢[PRAAx]
          c ≐ m₁ * rem r m₂ + quo r m₂ :=
        hdc.andE₁.wk.wk.eqTrans
          (congrAdd (congrMul (.eqRefl m₁) Prf.hyp0.eqSymm) Prf.hyp1.eqSymm)
      exact .botE _ (.impE hne.wk.wk hcEq)
    · exact (condVal_one (isEq_of_eq Prf.hyp1)).eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))
  · exact condVal_zero (isEq_of_ne Prf.hyp0)

theorem commPermMat_mul_left (m₁ m₂ N X r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (m₁ * m₂)) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (commPermMat m₁ m₂) X (m₁ * m₂) (m₁ * m₂) N) r c)
      (cell X (m₁ * rem r m₂ + quo r m₂) c) := by
  let P := commPermMat m₁ m₂
  let k₀ := m₁ * rem r m₂ + quo r m₂
  have hk₀ : Γ ⊢[PRAAx] lt k₀ (m₁ * m₂) := commPermMat_hit_lt m₁ m₂ r hr
  have hit : Γ ⊢[PRAAx] inst2 scalarBody k₀ (scalarData (matrix P (m₁ * m₂) (m₁ * m₂))
      (matrix X (m₁ * m₂) N) r c) ≐ embed (cell X k₀ c) := by
    have hb := scalar_body_at (Γ := Γ) (matrix P (m₁ * m₂) (m₁ * m₂)) (matrix X (m₁ * m₂) N) r c k₀
    have hP := (RationalRowSpanGaussianEmbedding.matrix_lookup P (m₁ * m₂) (m₁ * m₂) r k₀ hr hk₀).eqTrans
      ((embed_congr (commPermMat_hit m₁ m₂ r k₀ hr hk₀ (.eqRefl k₀))).eqTrans embed_one)
    have hX := RationalRowSpanGaussianEmbedding.matrix_lookup X (m₁ * m₂) N k₀ c hk₀ hc
    exact hb.eqTrans ((qmul_congr hP hX).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (m₁ * m₂)) ⟶ neg (var 0 ≐ Syn.shift k₀) ⟶
      inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix P (m₁ * m₂) (m₁ * m₂))
        (matrix X (m₁ * m₂) N) r c)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let m₁₁ := Syn.shift m₁
    let m₂₁ := Syn.shift m₂
    let N₁ := Syn.shift N
    let X₁ := Syn.shift X
    let P₁ := commPermMat m₁₁ m₂₁
    let r₁ := Syn.shift r
    let c₁ := Syn.shift c
    let k₀₁ := Syn.shift k₀
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ k₀₁) :: lt k (m₁₁ * m₂₁) :: Γ.map Fm.shift
    have hr₁ : Δ ⊢[PRAAx] lt r₁ (m₁₁ * m₂₁) := by
      simpa only [Δ, r₁, m₁₁, m₂₁, Fm.shift, subst_lt, PTm.subst_mul, Syn.shift] using hr.shift.wk.wk
    have hk₁ : Δ ⊢[PRAAx] lt k (m₁₁ * m₂₁) := Prf.hyp1
    have hk0def : k₀₁ = m₁₁ * rem r₁ m₂₁ + quo r₁ m₂₁ := by
      simp only [k₀₁, k₀, m₁₁, m₂₁, r₁, quo, rem, Syn.shift, PTm.subst_add, PTm.subst_mul, subst_ap2]
    have hne : Δ ⊢[PRAAx] neg (k ≐ m₁₁ * rem r₁ m₂₁ + quo r₁ m₂₁) := by
      rw [← hk0def]
      exact Prf.hyp0
    have hPzero : Δ ⊢[PRAAx] cell (matrix P₁ (m₁₁ * m₂₁) (m₁₁ * m₂₁)) r₁ k ≐ qzero :=
      (RationalRowSpanGaussianEmbedding.matrix_lookup P₁ (m₁₁ * m₂₁) (m₁₁ * m₂₁) r₁ k hr₁ hk₁).eqTrans
        ((embed_congr (commPermMat_miss m₁₁ m₂₁ r₁ k hr₁ hk₁ hne)).eqTrans embed_zero)
    have hShiftP : Syn.shift P = P₁ := by
      simp only [P₁, P, m₁₁, m₂₁, Syn.shift, subst_commPermMat, PTm.subst_mul]
    change Δ ⊢[PRAAx] inst2 scalarBody k
      (scalarData (matrix (Syn.shift P) (m₁₁ * m₂₁) (m₁₁ * m₂₁)) (matrix X₁ (m₁₁ * m₂₁) N₁) r₁ c₁) ≐ qzero
    rw [hShiftP]
    exact (scalar_body_at (matrix P₁ (m₁₁ * m₂₁) (m₁₁ * m₂₁))
        (matrix X₁ (m₁₁ * m₂₁) N₁) r₁ c₁ k).eqTrans
      ((qmul_congr hPzero (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix P (m₁ * m₂) (m₁ * m₂)) (matrix X (m₁ * m₂) N)
      (m₁ * m₂) r c ≐ embed (cell X k₀ c) :=
    qsum_single_term scalarBody (m₁ * m₂) k₀
      (scalarData (matrix P (m₁ * m₂) (m₁ * m₂)) (matrix X (m₁ * m₂) N) r c)
      (embed (cell X k₀ c)) hk₀ (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding P X (m₁ * m₂) (m₁ * m₂) N r c hr hc).eqTrans hsum)

theorem mul_commPermMat_right (M n₁ n₂ Y r c : PTm n)
    (hr : Γ ⊢[PRAAx] lt r M) (hc : Γ ⊢[PRAAx] lt c (n₁ * n₂)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul Y (commPermMat n₂ n₁) M (n₁ * n₂) (n₁ * n₂)) r c)
      (cell Y r (n₁ * rem c n₂ + quo c n₂)) := by
  let P := commPermMat n₂ n₁
  let k₀ := n₁ * rem c n₂ + quo c n₂
  have hk₀ : Γ ⊢[PRAAx] lt k₀ (n₁ * n₂) := commPermMat_hit_lt n₁ n₂ c hc
  have hk₀_rev : Γ ⊢[PRAAx] lt k₀ (n₂ * n₁) := lt_congr (.eqRefl k₀) (mul_comm n₁ n₂) hk₀
  have hc_rev : Γ ⊢[PRAAx] lt c (n₂ * n₁) := lt_congr (.eqRefl c) (mul_comm n₁ n₂) hc
  have hm₁ := lt_factor_left hc
  have hit : Γ ⊢[PRAAx] inst2 scalarBody k₀ (scalarData (matrix Y M (n₁ * n₂))
      (matrix P (n₁ * n₂) (n₁ * n₂)) r c) ≐ embed (cell Y r k₀) := by
    have hb := scalar_body_at (Γ := Γ) (matrix Y M (n₁ * n₂)) (matrix P (n₁ * n₂) (n₁ * n₂)) r c k₀
    have hY := RationalRowSpanGaussianEmbedding.matrix_lookup Y M (n₁ * n₂) r k₀ hr hk₀
    have hP1 : Γ ⊢[PRAAx] cell P k₀ c ≐ scalarOne := by
      have hdm := div_mod_unique_at hm₁ (.eqRefl k₀) (kron_quo_lt hc)
      refine (commPermMat_at n₂ n₁ k₀ c hk₀_rev hc_rev).eqTrans ?_
      exact (condVal_one (isEq_of_eq hdm.andE₁)).eqTrans (condVal_one (isEq_of_eq hdm.andE₂))
    have hP := (RationalRowSpanGaussianEmbedding.matrix_lookup P (n₁ * n₂) (n₁ * n₂) k₀ c hk₀ hc).eqTrans
      ((embed_congr hP1).eqTrans embed_one)
    exact hb.eqTrans ((qmul_congr hY hP).eqTrans (qmul_one_right _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (n₁ * n₂)) ⟶ neg (var 0 ≐ Syn.shift k₀) ⟶
      inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix Y M (n₁ * n₂))
        (matrix P (n₁ * n₂) (n₁ * n₂)) r c)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let n₁₁ := Syn.shift n₁
    let n₂₁ := Syn.shift n₂
    let M₁ := Syn.shift M
    let Y₁ := Syn.shift Y
    let P₁ := commPermMat n₂₁ n₁₁
    let r₁ := Syn.shift r
    let c₁ := Syn.shift c
    let k₀₁ := Syn.shift k₀
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ k₀₁) :: lt k (n₁₁ * n₂₁) :: Γ.map Fm.shift
    have hk₁ : Δ ⊢[PRAAx] lt k (n₁₁ * n₂₁) := Prf.hyp1
    have hk_rev : Δ ⊢[PRAAx] lt k (n₂₁ * n₁₁) := lt_congr (.eqRefl k) (mul_comm n₁₁ n₂₁) hk₁
    have hc₁ : Δ ⊢[PRAAx] lt c₁ (n₁₁ * n₂₁) := by
      simpa only [Δ, c₁, n₁₁, n₂₁, Fm.shift, subst_lt, PTm.subst_mul, Syn.shift] using hc.shift.wk.wk
    have hc_rev₁ : Δ ⊢[PRAAx] lt c₁ (n₂₁ * n₁₁) := lt_congr (.eqRefl c₁) (mul_comm n₁₁ n₂₁) hc₁
    have hne : Δ ⊢[PRAAx] neg (k ≐ k₀₁) := Prf.hyp0
    have hP0 : Δ ⊢[PRAAx] cell P₁ k c₁ ≐ scalarZero := by
      refine (commPermMat_at n₂₁ n₁₁ k c₁ hk_rev hc_rev₁).eqTrans ?_
      have hdc₁ := div_mod_at (x := k) (lt_factor_left hc₁)
      refine .orE (eq_or_ne (quo k n₁₁) (rem c₁ n₂₁)) ?_ ?_
      · refine .orE (eq_or_ne (rem k n₁₁) (quo c₁ n₂₁)) ?_ ?_
        · have hEq : ((rem k n₁₁ ≐ quo c₁ n₂₁) :: (quo k n₁₁ ≐ rem c₁ n₂₁) :: Δ) ⊢[PRAAx] k ≐ k₀₁ := by
            have hk0def : k₀₁ = n₁₁ * rem c₁ n₂₁ + quo c₁ n₂₁ := by
              simp only [k₀₁, k₀, n₁₁, n₂₁, c₁, quo, rem, Syn.shift, PTm.subst_add, PTm.subst_mul, subst_ap2]
            rw [hk0def]
            exact hdc₁.andE₁.wk.wk.eqTrans (congrAdd (congrMul (.eqRefl n₁₁) Prf.hyp1) Prf.hyp0)
          exact .botE _ (.impE hne.wk.wk hEq)
        · exact (condVal_one (isEq_of_eq Prf.hyp1)).eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))
      · exact condVal_zero (isEq_of_ne Prf.hyp0)
    have hPzero : Δ ⊢[PRAAx] cell (matrix P₁ (n₁₁ * n₂₁) (n₁₁ * n₂₁)) k c₁ ≐ qzero :=
      (RationalRowSpanGaussianEmbedding.matrix_lookup P₁ (n₁₁ * n₂₁) (n₁₁ * n₂₁) k c₁ hk₁ hc₁).eqTrans
        ((embed_congr hP0).eqTrans embed_zero)
    have hShiftP : Syn.shift P = P₁ := by
      simp only [P₁, P, n₁₁, n₂₁, Syn.shift, subst_commPermMat, PTm.subst_mul]
    change Δ ⊢[PRAAx] inst2 scalarBody k
      (scalarData (matrix Y₁ M₁ (n₁₁ * n₂₁)) (matrix (Syn.shift P) (n₁₁ * n₂₁) (n₁₁ * n₂₁)) r₁ c₁) ≐ qzero
    rw [hShiftP]
    exact (scalar_body_at (matrix Y₁ M₁ (n₁₁ * n₂₁))
        (matrix P₁ (n₁₁ * n₂₁) (n₁₁ * n₂₁)) r₁ c₁ k).eqTrans
      ((qmul_congr (.eqRefl _) hPzero).eqTrans (qmul_zero_right _))
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix Y M (n₁ * n₂)) (matrix P (n₁ * n₂) (n₁ * n₂))
      (n₁ * n₂) r c ≐ embed (cell Y r k₀) :=
    qsum_single_term scalarBody (n₁ * n₂) k₀
      (scalarData (matrix Y M (n₁ * n₂)) (matrix P (n₁ * n₂) (n₁ * n₂)) r c)
      (embed (cell Y r k₀)) hk₀ (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding Y P M (n₁ * n₂) (n₁ * n₂) r c hr hc).eqTrans hsum)

theorem commPermMat_mul_inv (m₁ m₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (commPermMat m₁ m₂) (commPermMat m₂ m₁) (m₁ * m₂) (m₁ * m₂) (m₁ * m₂))
      (identityMat (m₁ * m₂)) (m₁ * m₂) (m₁ * m₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_commPermMat, subst_identityMat, PTm.subst_mul]
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (m₁₂ * m₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (m₁₂ * m₂₂) := Prf.hyp0
  let k := m₁₂ * rem r m₂₂ + quo r m₂₂
  have hk_rev : Δ ⊢[PRAAx] lt k (m₂₂ * m₁₂) :=
    lt_congr (.eqRefl k) (mul_comm m₁₂ m₂₂) (commPermMat_hit_lt m₁₂ m₂₂ r hr)
  have hc_rev : Δ ⊢[PRAAx] lt c (m₂₂ * m₁₂) := lt_congr (.eqRefl c) (mul_comm m₁₂ m₂₂) hc
  have hStep := commPermMat_mul_left m₁₂ m₂₂ (m₁₂ * m₂₂) (commPermMat m₂₂ m₁₂) r c hr hc
  have hm₁ := lt_factor_left hr
  have hm₂ := lt_factor_right hr
  have hqr := kron_quo_lt hr
  have hdr := div_mod_at (x := r) hm₂
  have hdc := div_mod_at (x := c) hm₂
  have hdmK := div_mod_unique_at hm₁ (.eqRefl k) hqr
  have hAt : Δ ⊢[PRAAx] cell (commPermMat m₂₂ m₁₂) k c ≐ commPermEntry m₂₂ m₁₂ k c :=
    commPermMat_at m₂₂ m₁₂ k c hk_rev hc_rev
  refine .orE (eq_or_ne r c) ?_ ?_
  · have hqeq : ((r ≐ c) :: Δ) ⊢[PRAAx] quo r m₂₂ ≐ quo c m₂₂ := congrAp2 quoF Prf.hyp0 (.eqRefl m₂₂)
    have hreq : ((r ≐ c) :: Δ) ⊢[PRAAx] rem r m₂₂ ≐ rem c m₂₂ := congrAp2 remF Prf.hyp0 (.eqRefl m₂₂)
    have h1 : ((r ≐ c) :: Δ) ⊢[PRAAx] commPermEntry m₂₂ m₁₂ k c ≐
        condVal (isEq (rem k m₁₂) (quo c m₂₂)) scalarOne scalarZero :=
      condVal_one (isEq_of_eq (hdmK.andE₁.wk.eqTrans hreq))
    have h2 : ((r ≐ c) :: Δ) ⊢[PRAAx]
        condVal (isEq (rem k m₁₂) (quo c m₂₂)) scalarOne scalarZero ≐ scalarOne :=
      condVal_one (isEq_of_eq (hdmK.andE₂.wk.eqTrans hqeq))
    have hId := identityMat_diag (m₁₂ * m₂₂) r c hr.wk hc.wk Prf.hyp0
    exact rationalEq_trans hStep.wk (rationalEq_of_eq ((hAt.wk.eqTrans (h1.eqTrans h2)).eqTrans hId.eqSymm))
  · refine .orE (eq_or_ne (rem r m₂₂) (rem c m₂₂)) ?_ ?_
    · refine .orE (eq_or_ne (quo r m₂₂) (quo c m₂₂)) ?_ ?_
      · have hrEq : ((quo r m₂₂ ≐ quo c m₂₂) :: (rem r m₂₂ ≐ rem c m₂₂) :: neg (r ≐ c) :: Δ) ⊢[PRAAx] r ≐ c :=
          hdr.andE₁.wk.wk.wk.eqTrans
            ((congrAdd (congrMul (.eqRefl m₂₂) Prf.hyp0) Prf.hyp1).eqTrans hdc.andE₁.wk.wk.wk.eqSymm)
        exact .botE _ (.impE Prf.hyp2 hrEq)
      · let Δ₁ := (neg (quo r m₂₂ ≐ quo c m₂₂)) :: (rem r m₂₂ ≐ rem c m₂₂) :: neg (r ≐ c) :: Δ
        have h1 : Δ₁ ⊢[PRAAx] commPermEntry m₂₂ m₁₂ k c ≐
            condVal (isEq (rem k m₁₂) (quo c m₂₂)) scalarOne scalarZero :=
          condVal_one (isEq_of_eq (hdmK.andE₁.wk.wk.wk.eqTrans Prf.hyp1))
        have hne : Δ₁ ⊢[PRAAx] neg (rem k m₁₂ ≐ quo c m₂₂) :=
          .impI (.impE Prf.hyp0.wk (hdmK.andE₂.wk.wk.wk.wk.eqSymm.eqTrans Prf.hyp0))
        have h2 : Δ₁ ⊢[PRAAx]
            condVal (isEq (rem k m₁₂) (quo c m₂₂)) scalarOne scalarZero ≐ scalarZero :=
          condVal_zero (isEq_of_ne hne)
        have hId := identityMat_off (Γ := Δ₁) (m₁₂ * m₂₂) r c hr.wk.wk.wk hc.wk.wk.wk Prf.hyp2
        exact rationalEq_trans hStep.wk.wk.wk
          (rationalEq_of_eq ((hAt.wk.wk.wk.eqTrans (h1.eqTrans h2)).eqTrans hId.eqSymm))
    · let Δ₂ := (neg (rem r m₂₂ ≐ rem c m₂₂)) :: neg (r ≐ c) :: Δ
      have hne : Δ₂ ⊢[PRAAx] neg (quo k m₁₂ ≐ rem c m₂₂) :=
        .impI (.impE Prf.hyp0.wk (hdmK.andE₁.wk.wk.wk.eqSymm.eqTrans Prf.hyp0))
      have h0 : Δ₂ ⊢[PRAAx] commPermEntry m₂₂ m₁₂ k c ≐ scalarZero :=
        condVal_zero (isEq_of_ne hne)
      have hId := identityMat_off (Γ := Δ₂) (m₁₂ * m₂₂) r c hr.wk.wk hc.wk.wk Prf.hyp1
      exact rationalEq_trans hStep.wk.wk (rationalEq_of_eq ((hAt.wk.wk.eqTrans h0).eqTrans hId.eqSymm))

theorem commPermMat_conj_matKron (A B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul
        (matMul (commPermMat m₁ m₂) (matKron B A m₂ n₂ m₁ n₁) (m₁ * m₂) (m₁ * m₂) (n₁ * n₂))
        (commPermMat n₂ n₁) (m₁ * m₂) (n₁ * n₂) (n₁ * n₂))
      (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_commPermMat, subst_matKron, PTm.subst_mul]
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (n₁₂ * n₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (n₁₂ * n₂₂) := Prf.hyp0
  let M := matMul (commPermMat m₁₂ m₂₂) (matKron B₂ A₂ m₂₂ n₂₂ m₁₂ n₁₂)
    (m₁₂ * m₂₂) (m₁₂ * m₂₂) (n₁₂ * n₂₂)
  let r' := m₁₂ * rem r m₂₂ + quo r m₂₂
  let c' := n₁₂ * rem c n₂₂ + quo c n₂₂
  have hc' : Δ ⊢[PRAAx] lt c' (n₁₂ * n₂₂) := commPermMat_hit_lt n₁₂ n₂₂ c hc
  have h1 := mul_commPermMat_right (m₁₂ * m₂₂) n₁₂ n₂₂ M r c hr hc
  have h2 := commPermMat_mul_left m₁₂ m₂₂ (n₁₂ * n₂₂) (matKron B₂ A₂ m₂₂ n₂₂ m₁₂ n₁₂) r c' hr hc'
  have hr₁ : Δ ⊢[PRAAx] lt (quo r m₂₂) m₁₂ := kron_quo_lt hr
  have hc₁ : Δ ⊢[PRAAx] lt (quo c n₂₂) n₁₂ := kron_quo_lt hc
  have hr₂ : Δ ⊢[PRAAx] lt (rem r m₂₂) m₂₂ := (div_mod_at (x := r) (lt_factor_right hr)).andE₂
  have hc₂ : Δ ⊢[PRAAx] lt (rem c n₂₂) n₂₂ := (div_mod_at (x := c) (lt_factor_right hc)).andE₂
  have hKronBA := matKron_read B₂ A₂ m₂₂ n₂₂ m₁₂ n₁₂ (rem r m₂₂) (quo r m₂₂) (rem c n₂₂) (quo c n₂₂)
    hr₂ hr₁ hc₂ hc₁
  have hKronAB := matKron_at A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  have hSwap := hKronBA.eqTrans ((multiply_commutative _ _).eqTrans hKronAB.eqSymm)
  exact rationalEq_trans h1 (rationalEq_trans h2 (rationalEq_of_eq hSwap))

/-! ## Section 3: Kronecker Determinant Identity, Valuation, and Inverse -/

private theorem matKron_id_succ_blockDiag (B k m₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (identityMat (succ k)) B (succ k) (succ k) m₂ m₂)
      (blockDiagMat (matKron (identityMat k) B k k m₂ m₂) B (k * m₂) m₂)
      (k * m₂ + m₂) (k * m₂ + m₂) := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matKron, subst_blockDiagMat, subst_identityMat,
    PTm.subst_succ, PTm.subst_add, PTm.subst_mul]
  let B₂ := Syn.shift (Syn.shift B)
  let k₂ := Syn.shift (Syn.shift k)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (k₂ * m₂₂ + m₂₂) :: lt r (k₂ * m₂₂ + m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (k₂ * m₂₂ + m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (k₂ * m₂₂ + m₂₂) := Prf.hyp0
  have hrMul : Δ ⊢[PRAAx] lt r (succ k₂ * m₂₂) := lt_congr (.eqRefl r) (succ_mul k₂ m₂₂).eqSymm hr
  have hcMul : Δ ⊢[PRAAx] lt c (succ k₂ * m₂₂) := lt_congr (.eqRefl c) (succ_mul k₂ m₂₂).eqSymm hc
  have hm₂ := lt_factor_right hrMul
  have hqr := kron_quo_lt hrMul
  have hqc := kron_quo_lt hcMul
  have hdr := div_mod_at (x := r) hm₂
  have hdc := div_mod_at (x := c) hm₂
  have hKronSucc := matKron_at (identityMat (succ k₂)) B₂ (succ k₂) (succ k₂) m₂₂ m₂₂ r c hrMul hcMul
  refine .orE (lt_or_le r (k₂ * m₂₂)) ?_ ?_
  · have hqrk : (lt r (k₂ * m₂₂) :: Δ) ⊢[PRAAx] lt (quo r m₂₂) k₂ := kron_quo_lt Prf.hyp0
    refine .orE (lt_or_le c (k₂ * m₂₂)) ?_ ?_
    · let Δ' := lt c (k₂ * m₂₂) :: lt r (k₂ * m₂₂) :: Δ
      have hqck : Δ' ⊢[PRAAx] lt (quo c m₂₂) k₂ := kron_quo_lt Prf.hyp0
      have hBD := blockDiagMat_tl (Γ := Δ') (matKron (identityMat k₂) B₂ k₂ k₂ m₂₂ m₂₂) B₂ (k₂ * m₂₂) m₂₂
        r c Prf.hyp1 Prf.hyp0
      have hKronK := matKron_at (Γ := Δ') (identityMat k₂) B₂ k₂ k₂ m₂₂ m₂₂ r c Prf.hyp1 Prf.hyp0
      refine .orE (eq_or_ne (quo r m₂₂) (quo c m₂₂)) ?_ ?_
      · have hI₁ := identityMat_diag (Γ := ((quo r m₂₂ ≐ quo c m₂₂) :: Δ')) (succ k₂) (quo r m₂₂) (quo c m₂₂)
          hqr.wk.wk.wk hqc.wk.wk.wk Prf.hyp0
        have hI₂ := identityMat_diag k₂ (quo r m₂₂) (quo c m₂₂)
          hqrk.wk.wk hqck.wk Prf.hyp0
        have hCell : ((quo r m₂₂ ≐ quo c m₂₂) :: Δ') ⊢[PRAAx]
            multiply (cell (identityMat (succ k₂)) (quo r m₂₂) (quo c m₂₂)) (cell B₂ (rem r m₂₂) (rem c m₂₂)) ≐
            multiply (cell (identityMat k₂) (quo r m₂₂) (quo c m₂₂)) (cell B₂ (rem r m₂₂) (rem c m₂₂)) :=
          multiply_congr (hI₁.eqTrans hI₂.eqSymm) (.eqRefl _)
        exact rationalEq_of_eq ((hKronSucc.wk.wk.wk.eqTrans hCell).eqTrans
          (hKronK.wk.eqSymm.eqTrans hBD.wk.eqSymm))
      · have hI₁ := identityMat_off (Γ := (neg (quo r m₂₂ ≐ quo c m₂₂) :: Δ')) (succ k₂) (quo r m₂₂) (quo c m₂₂)
          hqr.wk.wk.wk hqc.wk.wk.wk Prf.hyp0
        have hI₂ := identityMat_off k₂ (quo r m₂₂) (quo c m₂₂)
          hqrk.wk.wk hqck.wk Prf.hyp0
        have hCell : (neg (quo r m₂₂ ≐ quo c m₂₂) :: Δ') ⊢[PRAAx]
            multiply (cell (identityMat (succ k₂)) (quo r m₂₂) (quo c m₂₂)) (cell B₂ (rem r m₂₂) (rem c m₂₂)) ≐
            multiply (cell (identityMat k₂) (quo r m₂₂) (quo c m₂₂)) (cell B₂ (rem r m₂₂) (rem c m₂₂)) :=
          multiply_congr (hI₁.eqTrans hI₂.eqSymm) (.eqRefl _)
        exact rationalEq_of_eq ((hKronSucc.wk.wk.wk.eqTrans hCell).eqTrans
          (hKronK.wk.eqSymm.eqTrans hBD.wk.eqSymm))
    · have hqck : (le (k₂ * m₂₂) c :: lt r (k₂ * m₂₂) :: Δ) ⊢[PRAAx] quo c m₂₂ ≐ k₂ := by
        have hklt : (le (k₂ * m₂₂) c :: lt r (k₂ * m₂₂) :: Δ) ⊢[PRAAx] lt (quo c m₂₂) k₂.succ :=
          hqc.wk.wk
        have hk_gt : (le (k₂ * m₂₂) c :: lt r (k₂ * m₂₂) :: Δ) ⊢[PRAAx] neg (lt (quo c m₂₂) k₂) := by
          refine .impI ?_
          have hm1 : (lt (quo c m₂₂) k₂ :: le (k₂ * m₂₂) c :: lt r (k₂ * m₂₂) :: Δ) ⊢[PRAAx]
              lt c (k₂ * m₂₂) :=
            lt_congr hdc.andE₁.wk.wk.wk.eqSymm (.eqRefl (k₂ * m₂₂))
              (kron_lt_mul Prf.hyp0 hdc.andE₂.wk.wk.wk)
          exact lt_irrefl _ _ (lt_of_le_of_lt Prf.hyp1 hm1)
        exact le_antisymm (Common.le_of_lt_succ hklt) (.orE (lt_or_le (quo c m₂₂) k₂)
          (.botE _ (.impE hk_gt.wk Prf.hyp0)) Prf.hyp0)
      have hne : (le (k₂ * m₂₂) c :: lt r (k₂ * m₂₂) :: Δ) ⊢[PRAAx] neg (quo r m₂₂ ≐ quo c m₂₂) :=
        .impI (lt_irrefl k₂ _ (lt_congr (Prf.hyp0.eqTrans hqck.wk) (.eqRefl k₂) hqrk.wk.wk))
      have hI₁ := identityMat_off (succ k₂) (quo r m₂₂) (quo c m₂₂) hqr.wk.wk hqc.wk.wk hne
      have hBD := blockDiagMat_tr (Γ := (le (k₂ * m₂₂) c :: lt r (k₂ * m₂₂) :: Δ))
        (matKron (identityMat k₂) B₂ k₂ k₂ m₂₂ m₂₂) B₂ (k₂ * m₂₂) m₂₂
        r c Prf.hyp1 Prf.hyp0 hc.wk.wk
      exact rationalEq_of_eq ((hKronSucc.wk.wk.eqTrans ((multiply_congr hI₁ (.eqRefl _)).eqTrans
        (multiply_zero_left _))).eqTrans hBD.eqSymm)
  · have hqrk : (le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] quo r m₂₂ ≐ k₂ := by
      have hklt : (le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] lt (quo r m₂₂) k₂.succ := hqr.wk
      have hk_gt : (le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] neg (lt (quo r m₂₂) k₂) := by
        refine .impI ?_
        have hm1 : (lt (quo r m₂₂) k₂ :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] lt r (k₂ * m₂₂) :=
          lt_congr hdr.andE₁.wk.wk.eqSymm (.eqRefl (k₂ * m₂₂))
            (kron_lt_mul Prf.hyp0 hdr.andE₂.wk.wk)
        exact lt_irrefl _ _ (lt_of_le_of_lt Prf.hyp1 hm1)
      exact le_antisymm (Common.le_of_lt_succ hklt) (.orE (lt_or_le (quo r m₂₂) k₂)
        (.botE _ (.impE hk_gt.wk Prf.hyp0)) Prf.hyp0)
    have hrmr : (le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] monus r (k₂ * m₂₂) ≐ rem r m₂₂ := by
      have hSub : (le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] k₂ * m₂₂ + rem r m₂₂ ≐ r :=
        (congrAdd ((mul_comm k₂ m₂₂).eqTrans (congrMul (.eqRefl m₂₂) hqrk.eqSymm)) (.eqRefl _)).eqTrans
          hdr.andE₁.wk.eqSymm
      exact (congrMonus hSub.eqSymm (.eqRefl _)).eqTrans
        ((congrMonus (add_comm (k₂ * m₂₂) (rem r m₂₂)) (.eqRefl _)).eqTrans
          (add_monus (rem r m₂₂) (k₂ * m₂₂)))
    refine .orE (lt_or_le c (k₂ * m₂₂)) ?_ ?_
    · have hqck : (lt c (k₂ * m₂₂) :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] lt (quo c m₂₂) k₂ :=
        kron_quo_lt Prf.hyp0
      have hne : (lt c (k₂ * m₂₂) :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] neg (quo r m₂₂ ≐ quo c m₂₂) :=
        .impI (lt_irrefl k₂ _ (lt_congr (Prf.hyp0.eqSymm.eqTrans hqrk.wk.wk) (.eqRefl k₂) hqck.wk))
      have hI₁ := identityMat_off (succ k₂) (quo r m₂₂) (quo c m₂₂) hqr.wk.wk hqc.wk.wk hne
      have hBD := blockDiagMat_bl (Γ := (lt c (k₂ * m₂₂) :: le (k₂ * m₂₂) r :: Δ))
        (matKron (identityMat k₂) B₂ k₂ k₂ m₂₂ m₂₂) B₂ (k₂ * m₂₂) m₂₂
        r c Prf.hyp1 hr.wk.wk Prf.hyp0
      exact rationalEq_of_eq ((hKronSucc.wk.wk.eqTrans ((multiply_congr hI₁ (.eqRefl _)).eqTrans
        (multiply_zero_left _))).eqTrans hBD.eqSymm)
    · have hqck : (le (k₂ * m₂₂) c :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] quo c m₂₂ ≐ k₂ := by
        have hklt : (le (k₂ * m₂₂) c :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] lt (quo c m₂₂) k₂.succ :=
          hqc.wk.wk
        have hk_gt : (le (k₂ * m₂₂) c :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] neg (lt (quo c m₂₂) k₂) := by
          refine .impI ?_
          have hm1 : (lt (quo c m₂₂) k₂ :: le (k₂ * m₂₂) c :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx]
              lt c (k₂ * m₂₂) :=
            lt_congr hdc.andE₁.wk.wk.wk.eqSymm (.eqRefl (k₂ * m₂₂))
              (kron_lt_mul Prf.hyp0 hdc.andE₂.wk.wk.wk)
          exact lt_irrefl _ _ (lt_of_le_of_lt Prf.hyp1 hm1)
        exact le_antisymm (Common.le_of_lt_succ hklt) (.orE (lt_or_le (quo c m₂₂) k₂)
          (.botE _ (.impE hk_gt.wk Prf.hyp0)) Prf.hyp0)
      have hrmc : (le (k₂ * m₂₂) c :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] monus c (k₂ * m₂₂) ≐ rem c m₂₂ := by
        have hSub : (le (k₂ * m₂₂) c :: le (k₂ * m₂₂) r :: Δ) ⊢[PRAAx] k₂ * m₂₂ + rem c m₂₂ ≐ c :=
          (congrAdd ((mul_comm k₂ m₂₂).eqTrans (congrMul (.eqRefl m₂₂) hqck.eqSymm)) (.eqRefl _)).eqTrans
            hdc.andE₁.wk.wk.eqSymm
        exact (congrMonus hSub.eqSymm (.eqRefl _)).eqTrans
          ((congrMonus (add_comm (k₂ * m₂₂) (rem c m₂₂)) (.eqRefl _)).eqTrans
            (add_monus (rem c m₂₂) (k₂ * m₂₂)))
      have hI₁ := identityMat_diag (succ k₂) (quo r m₂₂) (quo c m₂₂)
        hqr.wk.wk hqc.wk.wk (hqrk.wk.eqTrans hqck.eqSymm)
      have hBD := blockDiagMat_br (Γ := (le (k₂ * m₂₂) c :: le (k₂ * m₂₂) r :: Δ))
        (matKron (identityMat k₂) B₂ k₂ k₂ m₂₂ m₂₂) B₂ (k₂ * m₂₂) m₂₂
        r c Prf.hyp1 hr.wk.wk Prf.hyp0 hc.wk.wk
      have hRec := (multiply_congr hI₁ (.eqRefl _)).eqTrans
        (multiply_one_left (cell B₂ (rem r m₂₂) (rem c m₂₂)))
      have hBcongr := cell_congr (.eqRefl B₂) hrmr.wk hrmc
      exact rationalEq_trans (rationalEq_of_eq (hKronSucc.wk.wk.eqTrans hRec))
        (rationalEq_trans (rationalEq_recode _) (rationalEq_of_eq (hBcongr.eqSymm.eqTrans hBD.eqSymm)))

private def kronIdLeftLaw (B m₂ m₁ : PTm n) : Fm PTm n :=
  embed (determinant (matKron (identityMat m₁) B m₁ m₁ m₂ m₂) (m₁ * m₂)) ≐
    embed (power (determinant B m₂) m₁)

ipra_subst kronIdLeftLaw [subst_embed, subst_determinant, subst_matKron, subst_identityMat,
  PTm.subst_mul, RationalScalarPowerGaussianEmbedding.subst_power]

theorem determinant_matKron_id_left (B m₁ m₂ : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matKron (identityMat m₁) B m₁ m₁ m₂ m₂) (m₁ * m₂))
      (power (determinant B m₂) m₁) := by
  let B' := Syn.shift B
  let m₂' := Syn.shift m₂
  have all : Γ ⊢[PRAAx] .all (kronIdLeftLaw B' m₂' (var 0)) := by
    ipra_qfind [B', m₂', subst_kronIdLeftLaw]
    · have h0 : Γ ⊢[PRAAx] rationalEq
          (determinant (matKron (identityMat zero) B zero zero m₂ m₂) (zero * m₂)) scalarOne :=
        rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) (zero_mul m₂)))
          (determinant_zero _)
      exact embed_equal _ _ (rationalEq_trans h0 (rationalEq_of_eq (power_zero (determinant B m₂)).eqSymm))
    · let k : PTm (n + 1) := var 0
      let Δ := kronIdLeftLaw B' m₂' k :: Γ.map Fm.shift
      have hIH : Δ ⊢[PRAAx] embed (determinant (matKron (identityMat k) B' k k m₂' m₂') (k * m₂')) ≐
          embed (power (determinant B' m₂') k) := Prf.hyp0
      have hSize : Δ ⊢[PRAAx] determinant (matKron (identityMat (succ k)) B' (succ k) (succ k) m₂' m₂')
          (succ k * m₂') ≐
          determinant (matKron (identityMat (succ k)) B' (succ k) (succ k) m₂' m₂') (k * m₂' + m₂') :=
        determinant_congr (.eqRefl _) (succ_mul k m₂')
      have hDet : Δ ⊢[PRAAx] rationalEq
          (determinant (matKron (identityMat (succ k)) B' (succ k) (succ k) m₂' m₂') (k * m₂' + m₂'))
          (multiply (determinant (matKron (identityMat k) B' k k m₂' m₂') (k * m₂')) (determinant B' m₂')) :=
        rationalEq_trans
          (determinant_congr_matEq _ _ (k * m₂' + m₂') (matKron_id_succ_blockDiag B' k m₂'))
          (determinant_blockDiag (matKron (identityMat k) B' k k m₂' m₂') B' (k * m₂') m₂')
      have hEmb := (embed_congr hSize).eqTrans
        ((embed_equal _ _ hDet).eqTrans (embed_multiply _ _))
      have hStep := hEmb.eqTrans
        ((qmul_congr hIH (.eqRefl (embed (determinant B' m₂')))).eqTrans
          ((embed_multiply (power (determinant B' m₂') k) (determinant B' m₂')).eqSymm.eqTrans
            (embed_congr (power_succ (determinant B' m₂') k).eqSymm)))
      exact hStep
  have inst : Γ ⊢[PRAAx] kronIdLeftLaw B m₂ m₁ := by
    simpa only [B', m₂', subst_kronIdLeftLaw, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using all.allE m₁
  exact (embed_eq_iff _ _).iffMp inst

theorem determinant_matKron_id_right (A m₁ m₂ : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matKron A (identityMat m₂) m₁ m₁ m₂ m₂) (m₁ * m₂))
      (power (determinant A m₁) m₂) := by
  have hConj := commPermMat_conj_matKron (Γ := Γ) A (identityMat m₂) m₁ m₁ m₂ m₂
  have hDet1 := rationalEq_trans
    (rationalEq_symm (determinant_congr_matEq _ _ (m₁ * m₂) hConj))
    (determinant_conj_inv (commPermMat m₁ m₂) (commPermMat m₂ m₁)
      (matKron (identityMat m₂) A m₂ m₂ m₁ m₁) (m₁ * m₂) (commPermMat_mul_inv m₁ m₂))
  have hDet2 := rationalEq_of_eq (Γ := Γ) (determinant_congr (.eqRefl (matKron (identityMat m₂) A m₂ m₂ m₁ m₁))
    (mul_comm m₁ m₂))
  exact rationalEq_trans hDet1 (rationalEq_trans hDet2 (determinant_matKron_id_left A m₂ m₁))

theorem determinant_matKron (A B m₁ m₂ : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂))
      (multiply (power (determinant A m₁) m₂) (power (determinant B m₂) m₁)) := by
  have hSplit : Γ ⊢[PRAAx] matEq
      (matMul (matKron A (identityMat m₂) m₁ m₁ m₂ m₂)
        (matKron (identityMat m₁) B m₁ m₁ m₂ m₂) (m₁ * m₂) (m₁ * m₂) (m₁ * m₂))
      (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) (m₁ * m₂) :=
    matEq_trans (matMul_matKron A (identityMat m₂) (identityMat m₁) B m₁ m₁ m₁ m₂ m₂ m₂)
      (matKron_congr_matEq (matMul_id_right A m₁ m₁) (matMul_id_left B m₂ m₂))
  have hDet1 := rationalEq_trans (rationalEq_symm (determinant_congr_matEq _ _ (m₁ * m₂) hSplit))
    (determinant_matMul (matKron A (identityMat m₂) m₁ m₁ m₂ m₂)
      (matKron (identityMat m₁) B m₁ m₁ m₂ m₂) (m₁ * m₂))
  exact rationalEq_trans hDet1
    (rationalEq_multiply_congr (determinant_matKron_id_right A m₁ m₂) (determinant_matKron_id_left B m₁ m₂))

theorem val_determinant_matKron (p A B m₁ m₂ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m₁))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m₂)) :
    Γ ⊢[PRAAx] nonzero (determinant (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂)) ⋏
      ZT.eq (value p (determinant (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂)))
        (ZT.ofNat m₂ * value p (determinant A m₁) + ZT.ofNat m₁ * value p (determinant B m₂)) := by
  have hpA := value_power p (determinant A m₁) m₂ hp hA
  have hpB := value_power p (determinant B m₂) m₁ hp hB
  have hm := value_multiply p (power (determinant A m₁) m₂) (power (determinant B m₂) m₁)
    hp hpA.andE₁ hpB.andE₁
  have hc := congr_value p (determinant (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂))
    (multiply (power (determinant A m₁) m₂) (power (determinant B m₂) m₁))
    hp hm.andE₁ (determinant_matKron A B m₁ m₂)
  refine .andI hc.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq hc.andE₂, ZT.toZ_eq hm.andE₂]
  simp only [ZT.toZ_add]
  rw [ZT.toZ_eq hpA.andE₂, ZT.toZ_eq hpB.andE₂]

theorem nonzero_determinant_matKron (A B m₁ m₂ : PTm n)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m₁))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m₂)) :
    Γ ⊢[PRAAx] nonzero (determinant (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂)) :=
  (val_determinant_matKron two A B m₁ m₂ prime_two hA hB).andE₁

theorem ratInv_matKron (A B m₁ m₂ : PTm n)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m₁))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m₂)) :
    Γ ⊢[PRAAx] matEq (ratInv (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂))
      (matKron (ratInv A m₁) (ratInv B m₂) m₁ m₁ m₂ m₂) (m₁ * m₂) (m₁ * m₂) := by
  have hDetNZ := nonzero_determinant_matKron A B m₁ m₂ hA hB
  have hLeft := ratInv_mul_left (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) hDetNZ
  have hRight : Γ ⊢[PRAAx] matEq
      (matMul (matKron A B m₁ m₁ m₂ m₂) (matKron (ratInv A m₁) (ratInv B m₂) m₁ m₁ m₂ m₂)
        (m₁ * m₂) (m₁ * m₂) (m₁ * m₂))
      (identityMat (m₁ * m₂)) (m₁ * m₂) (m₁ * m₂) :=
    matEq_trans (matMul_matKron A B (ratInv A m₁) (ratInv B m₂) m₁ m₁ m₁ m₂ m₂ m₂)
      (matEq_trans (matKron_congr_matEq (ratInv_mul_right A m₁ hA) (ratInv_mul_right B m₂ hB))
        (matKron_id m₁ m₂))
  exact matInv_unique (matKron A B m₁ m₁ m₂ m₂)
    (ratInv (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂))
    (matKron (ratInv A m₁) (ratInv B m₂) m₁ m₁ m₂ m₂) (m₁ * m₂) hLeft hRight

/-! ## Section 4: Trace, Metric Adjoint, Projectors & Hilbert–Schmidt Multiplicativity -/

theorem matTrace_matKron (A B m₁ m₂ : PTm n) :
    Γ ⊢[PRAAx] matTrace (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) ≐
      multiply (matTrace A m₁) (matTrace B m₂) := by
  let embSum : PTm n := GaussianRationalFiniteSum.sum (embedBody diagSumBody) m₂ B
  have hL : Γ ⊢[PRAAx] embed (matTrace (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂)) ≐
      blockTotal (embedBody diagSumBody) m₂ m₁ (matKron A B m₁ m₁ m₂ m₂) :=
    (embed_sum diagSumBody (m₁ * m₂) (matKron A B m₁ m₁ m₂ m₂)).eqTrans
      ((sum_index_congr (embedBody diagSumBody) (mul_comm m₁ m₂) (.eqRefl (matKron A B m₁ m₁ m₂ m₂))).eqTrans
        (sum_blocks (embedBody diagSumBody) m₂ m₁ (matKron A B m₁ m₁ m₂ m₂)))
  have hR : Γ ⊢[PRAAx] embed (multiply (matTrace A m₁) (matTrace B m₂)) ≐
      GaussianRationalFiniteSum.sum (multiplyBody (embedBody diagSumBody)) m₁ (pairT embSum A) :=
    (embed_multiply (matTrace A m₁) (matTrace B m₂)).eqTrans
      ((qmul_congr (embed_sum diagSumBody m₁ A) (embed_sum diagSumBody m₂ B)).eqTrans
        ((qmul_commutative (GaussianRationalFiniteSum.sum (embedBody diagSumBody) m₁ A) embSum).eqTrans
          (sum_multiply (embedBody diagSumBody) embSum m₁ A).eqSymm))
  have hMid : Γ ⊢[PRAAx] blockTotal (embedBody diagSumBody) m₂ m₁ (matKron A B m₁ m₁ m₂ m₂) ≐
      GaussianRationalFiniteSum.sum (multiplyBody (embedBody diagSumBody)) m₁ (pairT embSum A) := by
    unfold blockTotal
    refine GaussianRationalFiniteSum.sum_congr_bounded (blockBody (embedBody diagSumBody))
      (multiplyBody (embedBody diagSumBody)) m₁ (pairT m₂ (matKron A B m₁ m₁ m₂ m₂))
      (pairT embSum A) (.allI (.impI ?_))
    let i₁ : PTm (n + 1) := var 0
    let A₁ := Syn.shift A
    let B₁ := Syn.shift B
    let m₁₁ := Syn.shift m₁
    let m₂₁ := Syn.shift m₂
    let embSum₁ := GaussianRationalFiniteSum.sum (embedBody diagSumBody) m₂₁ B₁
    let Δ := lt i₁ m₁₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ m₁₁ := Prf.hyp0
    have hShift1 : Syn.shift (pairT m₂ (matKron A B m₁ m₁ m₂ m₂)) =
        pairT m₂₁ (matKron A₁ B₁ m₁₁ m₁₁ m₂₁ m₂₁) := by
      simp only [A₁, B₁, m₁₁, m₂₁, Syn.shift, subst_pairT, subst_matKron, PTm.subst_mul]
    have hShift2 : Syn.shift (pairT embSum A) = pairT embSum₁ A₁ := by
      simp only [embSum₁, embSum, A₁, B₁, m₂₁, Syn.shift, subst_pairT, subst_sum]
    rw [hShift1, hShift2]
    let fac := embed (cell A₁ i₁ i₁)
    have hBlk := block_body_at (Γ := Δ) (embedBody diagSumBody) m₂₁ i₁ (matKron A₁ B₁ m₁₁ m₁₁ m₂₁ m₂₁)
    have hFac : Δ ⊢[PRAAx] inst2 (embedBody diagSumBody) i₁ A₁ ≐ fac := by
      have ht : Δ ⊢[PRAAx] RationalFiniteSum.term diagSumBody i₁ A₁ ≐ cell A₁ i₁ i₁ := by
        rw [RationalFiniteSum.term, inst2_diagSumBody]
        exact .eqRefl _
      simpa only [embedBody, inst2, subst_embed, RationalFiniteSum.term] using embed_congr ht
    have hMul : Δ ⊢[PRAAx] inst2 (multiplyBody (embedBody diagSumBody)) i₁ (pairT embSum₁ A₁) ≐
        GaussianRationalFiniteSum.sum (multiplyBody (embedBody diagSumBody)) m₂₁ (pairT fac B₁) :=
      (GaussianRationalFiniteSum.multiply_body_at (embedBody diagSumBody) embSum₁ i₁ A₁).eqTrans
        ((qmul_congr (.eqRefl embSum₁) hFac).eqTrans
          ((qmul_commutative embSum₁ fac).eqTrans
            (sum_multiply (embedBody diagSumBody) fac m₂₁ B₁).eqSymm))
    refine hBlk.eqTrans (Prf.eqTrans ?_ hMul.eqSymm)
    refine GaussianRationalFiniteSum.sum_congr_bounded (offB (embedBody diagSumBody)) (multiplyBody (embedBody diagSumBody))
      m₂₁ (pairT (m₂₁ * i₁) (matKron A₁ B₁ m₁₁ m₁₁ m₂₁ m₂₁)) (pairT fac B₁) (.allI (.impI ?_))
    let i₂ : PTm (n + 2) := var 0
    let A₂ := Syn.shift A₁
    let B₂ := Syn.shift B₁
    let m₁₂ := Syn.shift m₁₁
    let m₂₂ := Syn.shift m₂₁
    let i₁₂ := Syn.shift i₁
    let fac₂ := Syn.shift fac
    let Δ' := lt i₂ m₂₂ :: Δ.map Fm.shift
    have hi₁₂ : Δ' ⊢[PRAAx] lt i₁₂ m₁₂ := (Order.shift_lt hi₁).wk
    have hi₂ : Δ' ⊢[PRAAx] lt i₂ m₂₂ := Prf.hyp0
    have hShift3 : Syn.shift (pairT (m₂₁ * i₁) (matKron A₁ B₁ m₁₁ m₁₁ m₂₁ m₂₁)) =
        pairT (m₂₂ * i₁₂) (matKron A₂ B₂ m₁₂ m₁₂ m₂₂ m₂₂) := by
      simp only [A₂, B₂, m₁₂, m₂₂, i₁₂, Syn.shift, subst_pairT, PTm.subst_mul, subst_matKron]
    have hShift4 : Syn.shift (pairT fac B₁) = pairT fac₂ B₂ := by
      simp only [fac₂, B₂, Syn.shift, subst_pairT]
    have hfac2 : fac₂ = embed (cell A₂ i₁₂ i₁₂) := by
      simp only [fac₂, fac, A₂, i₁₂, Syn.shift, subst_embed, subst_cell]
    rw [hShift3, hShift4, hfac2]
    have hInL : Δ' ⊢[PRAAx] inst2 (offB (embedBody diagSumBody)) i₂
          (pairT (m₂₂ * i₁₂) (matKron A₂ B₂ m₁₂ m₁₂ m₂₂ m₂₂)) ≐
        qmul (embed (cell A₂ i₁₂ i₁₂)) (embed (cell B₂ i₂ i₂)) := by
      have s1 := LeanProofs.IPRA.inst2_offB_pair (Γ := Δ') (embedBody diagSumBody) i₂ (m₂₂ * i₁₂)
        (matKron A₂ B₂ m₁₂ m₁₂ m₂₂ m₂₂)
      have s2 : Δ' ⊢[PRAAx] inst2 (embedBody diagSumBody) (m₂₂ * i₁₂ + i₂)
            (matKron A₂ B₂ m₁₂ m₁₂ m₂₂ m₂₂) ≐
          embed (cell (matKron A₂ B₂ m₁₂ m₁₂ m₂₂ m₂₂) (m₂₂ * i₁₂ + i₂) (m₂₂ * i₁₂ + i₂)) := by
        have ht : Δ' ⊢[PRAAx] RationalFiniteSum.term diagSumBody (m₂₂ * i₁₂ + i₂)
              (matKron A₂ B₂ m₁₂ m₁₂ m₂₂ m₂₂) ≐
            cell (matKron A₂ B₂ m₁₂ m₁₂ m₂₂ m₂₂) (m₂₂ * i₁₂ + i₂) (m₂₂ * i₁₂ + i₂) := by
          rw [RationalFiniteSum.term, inst2_diagSumBody]
          exact .eqRefl _
        simpa only [embedBody, inst2, subst_embed, RationalFiniteSum.term] using embed_congr ht
      have s3 := embed_congr (matKron_read A₂ B₂ m₁₂ m₁₂ m₂₂ m₂₂ i₁₂ i₂ i₁₂ i₂ hi₁₂ hi₂ hi₁₂ hi₂)
      exact s1.eqTrans (s2.eqTrans (s3.eqTrans (embed_multiply _ _)))
    have hInR : Δ' ⊢[PRAAx] inst2 (multiplyBody (embedBody diagSumBody)) i₂
          (pairT (embed (cell A₂ i₁₂ i₁₂)) B₂) ≐
        qmul (embed (cell A₂ i₁₂ i₁₂)) (embed (cell B₂ i₂ i₂)) := by
      have hBcell : Δ' ⊢[PRAAx] inst2 (embedBody diagSumBody) i₂ B₂ ≐ embed (cell B₂ i₂ i₂) := by
        have ht : Δ' ⊢[PRAAx] RationalFiniteSum.term diagSumBody i₂ B₂ ≐ cell B₂ i₂ i₂ := by
          rw [RationalFiniteSum.term, inst2_diagSumBody]
          exact .eqRefl _
        simpa only [embedBody, inst2, subst_embed, RationalFiniteSum.term] using embed_congr ht
      exact (GaussianRationalFiniteSum.multiply_body_at (embedBody diagSumBody)
          (embed (cell A₂ i₁₂ i₁₂)) i₂ B₂).eqTrans (qmul_congr (.eqRefl _) hBcell)
    exact hInL.eqTrans hInR.eqSymm
  have hRat : Γ ⊢[PRAAx] rationalEq (matTrace (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂))
      (multiply (matTrace A m₁) (matTrace B m₂)) :=
    (embed_eq_iff _ _).iffMp (hL.eqTrans (hMid.eqTrans hR.eqSymm))
  exact eq_of_rationalEq_wellFormed (matTrace_well_formed _ _) (multiply_guard _ _) hRat

theorem rectMetricAdjoint_matKron (G₁ H₁ G₂ H₂ A B M₁ N₁ M₂ N₂ : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N₁))
    (hH₂nz : Γ ⊢[PRAAx] nonzero (determinant H₂ N₂)) :
    Γ ⊢[PRAAx] matEq
      (rectMetricAdjoint (matKron G₁ H₁ M₁ M₁ M₂ M₂) (matKron G₂ H₂ N₁ N₁ N₂ N₂)
        (matKron A B M₁ N₁ M₂ N₂) (M₁ * M₂) (N₁ * N₂))
      (matKron (rectMetricAdjoint G₁ G₂ A M₁ N₁) (rectMetricAdjoint H₁ H₂ B M₂ N₂) N₁ M₁ N₂ M₂)
      (N₁ * N₂) (M₁ * M₂) := by
  have pInv := ratInv_matKron G₂ H₂ N₁ N₂ hG₂nz hH₂nz
  have pTr := transpose_matKron (Γ := Γ) A B M₁ N₁ M₂ N₂
  have p1 : Γ ⊢[PRAAx] matEq
      (matMul (ratInv (matKron G₂ H₂ N₁ N₁ N₂ N₂) (N₁ * N₂))
        (transpose (matKron A B M₁ N₁ M₂ N₂) (M₁ * M₂) (N₁ * N₂)) (N₁ * N₂) (N₁ * N₂) (M₁ * M₂))
      (matKron (matMul (ratInv G₂ N₁) (transpose A M₁ N₁) N₁ N₁ M₁)
        (matMul (ratInv H₂ N₂) (transpose B M₂ N₂) N₂ N₂ M₂) N₁ M₁ N₂ M₂)
      (N₁ * N₂) (M₁ * M₂) :=
    matEq_trans (matMul_congr_matEq pInv pTr)
      (matMul_matKron (ratInv G₂ N₁) (ratInv H₂ N₂) (transpose A M₁ N₁) (transpose B M₂ N₂)
        N₁ N₁ M₁ N₂ N₂ M₂)
  exact matEq_trans (matMul_congr_left (matKron G₁ H₁ M₁ M₁ M₂ M₂) (N₁ * N₂) (M₁ * M₂) (M₁ * M₂) p1)
    (matMul_matKron (matMul (ratInv G₂ N₁) (transpose A M₁ N₁) N₁ N₁ M₁)
      (matMul (ratInv H₂ N₂) (transpose B M₂ N₂) N₂ N₂ M₂) G₁ H₁ N₁ M₁ M₁ N₂ M₂ M₂)

theorem selfAdjoint_matKron (G₁ G₂ A B m₁ m₂ : PTm n)
    (hA : Γ ⊢[PRAAx] selfAdjoint G₁ A m₁) (hB : Γ ⊢[PRAAx] selfAdjoint G₂ B m₂) :
    Γ ⊢[PRAAx] selfAdjoint (matKron G₁ G₂ m₁ m₁ m₂ m₂) (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  have hL := matMul_matKron (Γ := Γ) G₁ G₂ A B m₁ m₁ m₁ m₂ m₂ m₂
  have hC := matKron_congr_matEq hA hB
  have hR := matEq_trans (Γ := Γ)
    (matMul_congr_left (matKron G₁ G₂ m₁ m₁ m₂ m₂) (m₁ * m₂) (m₁ * m₂) (m₁ * m₂)
      (transpose_matKron A B m₁ m₁ m₂ m₂))
    (matMul_matKron (transpose A m₁ m₁) (transpose B m₂ m₂) G₁ G₂ m₁ m₁ m₁ m₂ m₂ m₂)
  exact matEq_trans hL (matEq_trans hC (matEq_symm hR))

theorem orthProjector_matKron (G₁ G₂ P₁ P₂ m₁ m₂ : PTm n)
    (hP₁ : Γ ⊢[PRAAx] orthProjector G₁ P₁ m₁) (hP₂ : Γ ⊢[PRAAx] orthProjector G₂ P₂ m₂) :
    Γ ⊢[PRAAx] orthProjector (matKron G₁ G₂ m₁ m₁ m₂ m₂) (matKron P₁ P₂ m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  have hSq : Γ ⊢[PRAAx] matEq
      (matMul (matKron P₁ P₂ m₁ m₁ m₂ m₂) (matKron P₁ P₂ m₁ m₁ m₂ m₂) (m₁ * m₂) (m₁ * m₂) (m₁ * m₂))
      (matKron P₁ P₂ m₁ m₁ m₂ m₂) (m₁ * m₂) (m₁ * m₂) :=
    matEq_trans (matMul_matKron P₁ P₂ P₁ P₂ m₁ m₁ m₁ m₂ m₂ m₂)
      (matKron_congr_matEq hP₁.andE₁ hP₂.andE₁)
  exact .andI hSq (selfAdjoint_matKron G₁ G₂ P₁ P₂ m₁ m₂ hP₁.andE₂ hP₂.andE₂)

theorem metricProjector_matKron (G₁ G₂ V₁ V₂ m₁ r₁ m₂ r₂ : PTm n)
    (hK₁ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G₁ V₁ m₁ r₁) r₁))
    (hK₂ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G₂ V₂ m₂ r₂) r₂)) :
    Γ ⊢[PRAAx] matEq
      (metricProjector (matKron G₁ G₂ m₁ m₁ m₂ m₂) (matKron V₁ V₂ m₁ r₁ m₂ r₂) (m₁ * m₂) (r₁ * r₂))
      (matKron (metricProjector G₁ V₁ m₁ r₁) (metricProjector G₂ V₂ m₂ r₂) m₁ m₁ m₂ m₂)
      (m₁ * m₂) (m₁ * m₂) := by
  let G := matKron G₁ G₂ m₁ m₁ m₂ m₂
  let V := matKron V₁ V₂ m₁ r₁ m₂ r₂
  let K₁ := metricGram G₁ V₁ m₁ r₁
  let K₂ := metricGram G₂ V₂ m₂ r₂
  have hGramEq : Γ ⊢[PRAAx] matEq (metricGram G V (m₁ * m₂) (r₁ * r₂))
      (matKron K₁ K₂ r₁ r₁ r₂ r₂) (r₁ * r₂) (r₁ * r₂) :=
    metricGram_matKron G₁ G₂ V₁ V₂ m₁ r₁ m₂ r₂
  have hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V (m₁ * m₂) (r₁ * r₂)) (r₁ * r₂)) :=
    nonzero_of_rationalEq (nonzero_determinant_matKron K₁ K₂ r₁ r₂ hK₁ hK₂)
      (determinant_congr_matEq _ _ (r₁ * r₂) hGramEq)
  have hInv : Γ ⊢[PRAAx] matEq (ratInv (metricGram G V (m₁ * m₂) (r₁ * r₂)) (r₁ * r₂))
      (matKron (ratInv K₁ r₁) (ratInv K₂ r₂) r₁ r₁ r₂ r₂) (r₁ * r₂) (r₁ * r₂) :=
    matEq_trans (ratInv_congr_matEq hGramEq hGramNZ) (ratInv_matKron K₁ K₂ r₁ r₂ hK₁ hK₂)
  have p1 : Γ ⊢[PRAAx] matEq
      (matMul V (ratInv (metricGram G V (m₁ * m₂) (r₁ * r₂)) (r₁ * r₂)) (m₁ * m₂) (r₁ * r₂) (r₁ * r₂))
      (matKron (matMul V₁ (ratInv K₁ r₁) m₁ r₁ r₁) (matMul V₂ (ratInv K₂ r₂) m₂ r₂ r₂) m₁ r₁ m₂ r₂)
      (m₁ * m₂) (r₁ * r₂) :=
    matEq_trans (matMul_congr_right V (m₁ * m₂) (r₁ * r₂) (r₁ * r₂) hInv)
      (matMul_matKron V₁ V₂ (ratInv K₁ r₁) (ratInv K₂ r₂) m₁ r₁ r₁ m₂ r₂ r₂)
  have p2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul V (ratInv (metricGram G V (m₁ * m₂) (r₁ * r₂)) (r₁ * r₂)) (m₁ * m₂) (r₁ * r₂) (r₁ * r₂))
        (transpose V (m₁ * m₂) (r₁ * r₂)) (m₁ * m₂) (r₁ * r₂) (m₁ * m₂))
      (matKron (matMul (matMul V₁ (ratInv K₁ r₁) m₁ r₁ r₁) (transpose V₁ m₁ r₁) m₁ r₁ m₁)
        (matMul (matMul V₂ (ratInv K₂ r₂) m₂ r₂ r₂) (transpose V₂ m₂ r₂) m₂ r₂ m₂) m₁ m₁ m₂ m₂)
      (m₁ * m₂) (m₁ * m₂) :=
    matEq_trans (matMul_congr_matEq p1 (transpose_matKron V₁ V₂ m₁ r₁ m₂ r₂))
      (matMul_matKron (matMul V₁ (ratInv K₁ r₁) m₁ r₁ r₁) (matMul V₂ (ratInv K₂ r₂) m₂ r₂ r₂)
        (transpose V₁ m₁ r₁) (transpose V₂ m₂ r₂) m₁ r₁ m₁ m₂ r₂ m₂)
  exact matEq_trans (matMul_congr_left G (m₁ * m₂) (m₁ * m₂) (m₁ * m₂) p2)
    (matMul_matKron (matMul (matMul V₁ (ratInv K₁ r₁) m₁ r₁ r₁) (transpose V₁ m₁ r₁) m₁ r₁ m₁)
      (matMul (matMul V₂ (ratInv K₂ r₂) m₂ r₂ r₂) (transpose V₂ m₂ r₂) m₂ r₂ m₂)
      G₁ G₂ m₁ m₁ m₁ m₂ m₂ m₂)

theorem hsInner_matKron (G₁ H₁ G₂ H₂ A B C D M₁ N₁ M₂ N₂ : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N₁))
    (hH₂nz : Γ ⊢[PRAAx] nonzero (determinant H₂ N₂)) :
    Γ ⊢[PRAAx]
      hsInner (matKron G₁ H₁ M₁ M₁ M₂ M₂) (matKron G₂ H₂ N₁ N₁ N₂ N₂)
        (matKron A B M₁ N₁ M₂ N₂) (matKron C D M₁ N₁ M₂ N₂) (M₁ * M₂) (N₁ * N₂) ≐
      multiply (hsInner G₁ G₂ A C M₁ N₁) (hsInner H₁ H₂ B D M₂ N₂) := by
  have hAdj := rectMetricAdjoint_matKron G₁ H₁ G₂ H₂ A B M₁ N₁ M₂ N₂ hG₂nz hH₂nz
  have hMul : Γ ⊢[PRAAx] matEq
      (matMul (rectMetricAdjoint (matKron G₁ H₁ M₁ M₁ M₂ M₂) (matKron G₂ H₂ N₁ N₁ N₂ N₂)
          (matKron A B M₁ N₁ M₂ N₂) (M₁ * M₂) (N₁ * N₂))
        (matKron C D M₁ N₁ M₂ N₂) (N₁ * N₂) (M₁ * M₂) (N₁ * N₂))
      (matKron (matMul (rectMetricAdjoint G₁ G₂ A M₁ N₁) C N₁ M₁ N₁)
        (matMul (rectMetricAdjoint H₁ H₂ B M₂ N₂) D N₂ M₂ N₂) N₁ N₁ N₂ N₂)
      (N₁ * N₂) (N₁ * N₂) :=
    matEq_trans (matMul_congr_left (matKron C D M₁ N₁ M₂ N₂) (N₁ * N₂) (M₁ * M₂) (N₁ * N₂) hAdj)
      (matMul_matKron (rectMetricAdjoint G₁ G₂ A M₁ N₁) (rectMetricAdjoint H₁ H₂ B M₂ N₂)
        C D N₁ M₁ N₁ N₂ M₂ N₂)
  exact (matTrace_congr_matEq hMul).eqTrans (matTrace_matKron _ _ N₁ N₂)

theorem hsNormSq_matKron (G₁ H₁ G₂ H₂ A B M₁ N₁ M₂ N₂ : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N₁))
    (hH₂nz : Γ ⊢[PRAAx] nonzero (determinant H₂ N₂)) :
    Γ ⊢[PRAAx]
      hsNormSq (matKron G₁ H₁ M₁ M₁ M₂ M₂) (matKron G₂ H₂ N₁ N₁ N₂ N₂)
        (matKron A B M₁ N₁ M₂ N₂) (M₁ * M₂) (N₁ * N₂) ≐
      multiply (hsNormSq G₁ G₂ A M₁ N₁) (hsNormSq H₁ H₂ B M₂ N₂) :=
  hsInner_matKron G₁ H₁ G₂ H₂ A B A B M₁ N₁ M₂ N₂ hG₂nz hH₂nz

/-! ## Section 5: `p`-Local Integrality and Unimodularity -/

theorem integralRect_matKron (p A B m₁ n₁ m₂ n₂ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A m₁ n₁) (hB : Γ ⊢[PRAAx] integralRect p B m₂ n₂) :
    Γ ⊢[PRAAx] integralRect p (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂) := by
  refine integralRect_intro p (matKron A B m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂) ?_
  simp only [Syn.shift, subst_matKron, PTm.subst_mul]
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let n₁₂ := Syn.shift (Syn.shift n₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let n₂₂ := Syn.shift (Syn.shift n₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (n₁₂ * n₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map, subst_prime, Syn.shift]
      using hp.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ m₁₂ n₁₂ := by
    simpa only [Δ, p₂, A₂, m₁₂, n₁₂, Fm.shift, Function.comp_apply, List.map_map, subst_integralRect,
      Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] integralRect p₂ B₂ m₂₂ n₂₂ := by
    simpa only [Δ, p₂, B₂, m₂₂, n₂₂, Fm.shift, Function.comp_apply, List.map_map, subst_integralRect,
      Syn.shift] using hB.shift.shift.wk.wk
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (n₁₂ * n₂₂) := Prf.hyp0
  have hCellA := integralRect_at hA₂ (kron_quo_lt hr) (kron_quo_lt hc)
  have hCellB := integralRect_at hB₂ (div_mod_at (x := r) (lt_factor_right hr)).andE₂
    (div_mod_at (x := c) (lt_factor_right hc)).andE₂
  have hKron := matKron_at A₂ B₂ m₁₂ n₁₂ m₂₂ n₂₂ r c hr hc
  exact integral_congr (.eqRefl p₂) hKron.eqSymm (integral_multiply p₂ _ _ hp₂ hCellA hCellB)

theorem unimodular_matKron (p A Ainv B Binv m₁ m₂ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] unimodular p A Ainv m₁)
    (hB : Γ ⊢[PRAAx] unimodular p B Binv m₂) :
    Γ ⊢[PRAAx] unimodular p (matKron A B m₁ m₁ m₂ m₂)
      (matKron Ainv Binv m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  have hInt1 := integralRect_matKron p A B m₁ m₁ m₂ m₂ hp hA.andE₁ hB.andE₁
  have hInt2 := integralRect_matKron p Ainv Binv m₁ m₁ m₂ m₂ hp hA.andE₂.andE₁ hB.andE₂.andE₁
  have hLR := matEq_trans (matMul_matKron A B Ainv Binv m₁ m₁ m₁ m₂ m₂ m₂)
    (matEq_trans (matKron_congr_matEq hA.andE₂.andE₂.andE₁ hB.andE₂.andE₂.andE₁) (matKron_id m₁ m₂))
  have hRL := matEq_trans (matMul_matKron Ainv Binv A B m₁ m₁ m₁ m₂ m₂ m₂)
    (matEq_trans (matKron_congr_matEq hA.andE₂.andE₂.andE₂ hB.andE₂.andE₂.andE₂) (matKron_id m₁ m₂))
  exact .andI hInt1 (.andI hInt2 (.andI hLR hRL))

theorem commPermMat_integral (p m₁ m₂ : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (commPermMat m₁ m₂) (m₁ * m₂) (m₁ * m₂) := by
  refine integralRect_intro p (commPermMat m₁ m₂) (m₁ * m₂) (m₁ * m₂) ?_
  simp only [Syn.shift, subst_commPermMat, PTm.subst_mul]
  let p₂ := Syn.shift (Syn.shift p)
  let m₁₂ := Syn.shift (Syn.shift m₁)
  let m₂₂ := Syn.shift (Syn.shift m₂)
  let r : PTm (n + 2) := var 1
  let c : PTm (n + 2) := var 0
  let Δ := lt c (m₁₂ * m₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map, subst_prime, Syn.shift]
      using hp.shift.shift.wk.wk
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c (m₁₂ * m₂₂) := Prf.hyp0
  refine .orE (eq_or_ne c (m₁₂ * rem r m₂₂ + quo r m₂₂)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (commPermMat_hit m₁₂ m₂₂ r c hr.wk hc.wk Prf.hyp0).eqSymm (integral_one p₂ hp₂.wk)
  · exact integral_congr (.eqRefl p₂)
      (commPermMat_miss m₁₂ m₂₂ r c hr.wk hc.wk Prf.hyp0).eqSymm (integral_zero p₂ hp₂.wk)

theorem commPermMat_unimodular (p m₁ m₂ : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] unimodular p (commPermMat m₁ m₂) (commPermMat m₂ m₁) (m₁ * m₂) := by
  have hInt1 := commPermMat_integral p m₁ m₂ hp
  have hInt2 := RationalMatrixAlgebra.integralRect_congr (.eqRefl p) (.eqRefl (commPermMat m₂ m₁))
    (mul_comm m₂ m₁) (mul_comm m₂ m₁) (commPermMat_integral p m₂ m₁ hp)
  have hLR := commPermMat_mul_inv (Γ := Γ) m₁ m₂
  have hMatMulEq : Γ ⊢[PRAAx]
      matMul (commPermMat m₂ m₁) (commPermMat m₁ m₂) (m₂ * m₁) (m₂ * m₁) (m₂ * m₁) ≐
      matMul (commPermMat m₂ m₁) (commPermMat m₁ m₂) (m₁ * m₂) (m₁ * m₂) (m₁ * m₂) := by
    ipra_congr (matMul (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl (commPermMat m₂ m₁), .eqRefl (commPermMat m₁ m₂),
        mul_comm m₂ m₁, mul_comm m₂ m₁, mul_comm m₂ m₁] using [subst_matMul]
  have hIdEq : Γ ⊢[PRAAx] identityMat (m₂ * m₁) ≐ identityMat (m₁ * m₂) := by
    ipra_congr (identityMat (var 0) : PTm 1) with [mul_comm m₂ m₁] using [subst_identityMat]
  have hRL := RationalMatrixAlgebra.matEq_congr hMatMulEq hIdEq (mul_comm m₂ m₁) (mul_comm m₂ m₁)
    (commPermMat_mul_inv m₂ m₁)
  exact .andI hInt1 (.andI hInt2 (.andI hLR hRL))

end LeanProofs.IPRA.Analysis.RationalKroneckerProduct

-- Axiom audits
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.matMul_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.commPermMat_conj_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.determinant_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.val_determinant_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.ratInv_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.matTrace_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.rectMetricAdjoint_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.orthProjector_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.metricProjector_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.hsNormSq_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.unimodular_matKron
#print axioms LeanProofs.IPRA.Analysis.RationalKroneckerProduct.commPermMat_unimodular
