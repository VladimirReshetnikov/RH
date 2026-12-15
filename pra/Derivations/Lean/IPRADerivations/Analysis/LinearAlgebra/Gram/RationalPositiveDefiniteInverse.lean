import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-!
# Positive-Definite Rational Matrix Inverse, Metric Cauchy–Schwarz, and Short-Vector Box Bound

General rational linear algebra module (outside `GRH/`) providing:

1. **Universal rational matrix inverse (`ratInv`)**:
   wraps `ratSmithInv two A m` so any `m × m` rational matrix `A` with
   `nonzero (determinant A m)` has explicit two-sided rational inverse `A⁻¹`,
   preserving symmetry, transposes, products `(AB)⁻¹ = B⁻¹ A⁻¹`, and `matEq`.
2. **Positive-definite inverse factorization (`H⁻¹ = L⁻¹ D⁻¹ (L⁻¹)ᵀ`)**:
   combines `RationalSymmetricFactorization` (`H = Lᵀ D L`) with `diagInvMat`
   and `matInv_unique` to obtain `pd_factor_matEq` and `pd_inv_factor_matEq`.
3. **Root-free signed rational weighted Cauchy–Schwarz**:
   proves `(∑_{k<m} a_k b_k)² ≤ (∑_{k<m} w_k a_k²) · (∑_{k<m} b_k² / w_k)` for
   arbitrary signed rational sequences and positive weights `w_k > 0` without roots.
4. **Metric Cauchy–Schwarz & Short-Vector Dual-Coordinate Box Bound**:
   proves `quadForm_nonneg`, `inv_quadForm_nonneg`, `metric_cauchy_schwarz`,
   `dual_metric_cauchy_schwarz`, `short_vector_coord_box_bound`
   (`v_i² ≤ (vᵀ H v) · (H⁻¹)_{i,i}`), and positivity of the diagonal entries of
   `H` and `H⁻¹` (`pd_diag_positive`, `pd_inv_diag_positive`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalHorner (qzero qmul scalar_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody subst_scalarData scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_nonnegative
  add_monotone)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative add_associative
  multiply_commutative multiply_associative multiply_add multiply_negative negative_involution
  multiply_monotone_right multiply_monotone₂ positive_product)
open RationalArgmin (left rationalLE rationalEq subst_rationalLE subst_rationalEq
  denominator_positive reflexive antisymm transitive eq_le to_zle of_zle
  rationalLE_congr rationalEq_congr)
open RationalArithmetic (add multiply negative recode represents add_value multiply_value
  negative_value order_of_representations multiply_monotone add_guard multiply_guard
  product_denominator_positive subst_add subst_multiply subst_negative)
open RationalRepresentations (represents_self represents_add represents_multiply)
open RationalBlockTriangular (determinant_transpose transpose_identityMat)
open RationalDivision (divide subtract reciprocal positive
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  recode_eq_of_rationalEq rationalEq_add_congr rationalEq_multiply_congr
  negative_rationalEq_congr subtract_rationalEq_congr
  add_zero_left add_zero_right add_subtract_cancel add_subtract_cancel_left
  subtract_self multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
  multiply_recode_left multiply_recode_right add_recode_left add_recode_right
  multiply_reciprocal_right multiply_reciprocal_left divide_self divide_zero_left
  multiply_divide_cancel divide_multiply_right reciprocal_represents reciprocal_nonzero
  positive_nonzero positive_represents subst_divide subst_subtract subst_reciprocal subst_positive)
open RationalFiniteSum (sum subst_sum term sum_ext canonical_equal termwiseEq)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_congr embed_equal embed_eq_iff
  embed_zero embed_one embed_multiply embed_canonical subst_scalarZero subst_scalarOne subst_embed)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalGramCertificate (sameCells cell_at)
open RationalGramDiagonal (metric positiveWeights weightList weight_read certified
  subst_metric subst_weightList subst_certified)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalLocalExceptional (matInv_unique)
open RationalLocalInversion (diagInvVec diagInvVec_at diagInvMat subst_diagInvMat
  matMul_diag_diagInv_right matMul_diag_diagInv_left ratSmithInv subst_ratSmithInv
  ratSmithInv_mul_right ratSmithInv_mul_left)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalSmith (isDiagMat isDiagMat_intro isDiagMat_at nonzero_multiply_iff)
open RationalMatrixAlgebra (isEq isEq_of_eq isEq_of_ne subst_isEq
  condVal condVal_one condVal_zero subst_condVal cell_congr
  identityMat subst_identityMat identityMat_diag identityMat_off
  diagMat subst_diagMat diagMat_diag diagMat_off matMul_diag_left matMul_diag_right
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
  matMul subst_matMul matMul_cell matMul_cell_embedding matMul_congr matMul_congr_left
  matMul_congr_right matMul_assoc matMul_id_left matMul_id_right matEq_matMul_product
  determinant_congr_matEq determinant_matMul determinant_identityMat qsum_single_term)
open RationalNonnegativeFiniteSums (sum_nonnegative product_nonnegative)
open RationalPrimeValuation (nonzero subst_nonzero value_of_representation congr_value)
open RationalPrimeValuationOrder (nonzero_of_rationalEq not_nonzero_of_rationalEq_zero)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalSymmetricFactorization (symmetric symmetric_at symmetricRow subst_symmetric
  positivePivots positive_pivot_at scaledFactor subst_scaledFactor pivotWeight
  positive_pivots_weights positive_pivots_factor_nonzero symmetric_positive_certificate
  symmetric_positive_nonzero)

open private diagonalEntry diagonal_cell from
  IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (value_of_representation two scalarOne one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl _) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one) (normalize_preserves_value (ZT.ofNat one) one (le_refl one))).andE₁

private theorem scalarZero_nonneg_num :
    Γ ⊢[PRAAx] le (numeratorOf (scalarZero : PTm n)).neg (numeratorOf (scalarZero : PTm n)).pos :=
  GaussianRationalL1.nonnegative_of_representation scalarZero zero one (le_refl one)
    (natCode_represents zero)

private theorem nonneg_num_of_rationalLE_zero {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE scalarZero a) :
    Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos :=
  GaussianRationalL1.nonnegative_of_lower scalarZero a scalarZero_nonneg_num h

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

/-! ## Section 1: Universal Rational Matrix Inverse (`ratInv`) -/

/-- Canonical two-sided rational matrix inverse for any nonsingular `m × m` matrix `A`,
implemented via `ratSmithInv two A m`. -/
def ratInv (A m : PTm n) : PTm n := ratSmithInv two A m

@[simp] theorem subst_ratInv {l : ℕ} (σ : Fin n → PTm l) (A m : PTm n) :
    Syn.subst σ (ratInv A m) = ratInv (Syn.subst σ A) (Syn.subst σ m) := by
  simp only [ratInv, subst_ratSmithInv, subst_two']

theorem ratInv_congr {A A' m m' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] ratInv A m ≐ ratInv A' m' := by
  ipra_congr (ratInv (var 0) (var 1) : PTm 2) with [hA, hm] using [subst_ratInv]

theorem ratInv_mul_right (A m : PTm n) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul A (ratInv A m) m m m) (identityMat m) m m :=
  ratSmithInv_mul_right two A m prime_two hdet

theorem ratInv_mul_left (A m : PTm n) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul (ratInv A m) A m m m) (identityMat m) m m :=
  ratSmithInv_mul_left two A m prime_two hdet

theorem ratInv_nonzero_det (A m : PTm n) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] nonzero (determinant (ratInv A m) m) := by
  have hEq : Γ ⊢[PRAAx]
      rationalEq (multiply (determinant A m) (determinant (ratInv A m) m)) scalarOne :=
    rationalEq_trans (rationalEq_symm (determinant_matMul A (ratInv A m) m))
      (rationalEq_trans (determinant_congr_matEq _ _ m (ratInv_mul_right A m hdet))
        (determinant_identityMat m))
  have hNZ : Γ ⊢[PRAAx] nonzero (multiply (determinant A m) (determinant (ratInv A m) m)) :=
    nonzero_of_rationalEq scalar_one_nonzero hEq
  exact ((nonzero_multiply_iff (determinant A m) (determinant (ratInv A m) m)).iffMp hNZ).andE₂

theorem ratInv_congr_matEq {A B m : PTm n} (hAB : Γ ⊢[PRAAx] matEq A B m m)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (ratInv A m) (ratInv B m) m m := by
  have hdetB : Γ ⊢[PRAAx] nonzero (determinant B m) :=
    nonzero_of_rationalEq hdet (rationalEq_symm (determinant_congr_matEq A B m hAB))
  have hRight : Γ ⊢[PRAAx] matEq (matMul A (ratInv B m) m m m) (identityMat m) m m :=
    matEq_trans (matMul_congr_left (ratInv B m) m m m hAB) (ratInv_mul_right B m hdetB)
  exact matInv_unique A (ratInv A m) (ratInv B m) m (ratInv_mul_left A m hdet) hRight

theorem ratInv_transpose (A m : PTm n) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (transpose (ratInv A m) m m) (ratInv (transpose A m m) m) m m := by
  let AT := transpose A m m
  have hdetAT : Γ ⊢[PRAAx] nonzero (determinant AT m) :=
    nonzero_of_rationalEq hdet (determinant_transpose A m)
  have hRight : Γ ⊢[PRAAx]
      matEq (matMul AT (transpose (ratInv A m) m m) m m m) (identityMat m) m m :=
    matEq_trans (matEq_symm (transpose_matMul (ratInv A m) A m m m))
      (matEq_trans (transpose_congr_matEq (ratInv_mul_left A m hdet)) (transpose_identityMat m))
  exact matEq_symm (matInv_unique AT (ratInv AT m) (transpose (ratInv A m) m m) m
    (ratInv_mul_left AT m hdetAT) hRight)

theorem symmetric_to_matEq_transpose {H m : PTm n} (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] matEq (transpose H m m) H m m := by
  refine matEq_intro (transpose H m m) H m m ?_
  let H₂ := Syn.shift (Syn.shift H)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSym₂ : Δ ⊢[PRAAx] symmetric H₂ m₂ := by
    simpa only [Δ, H₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_symmetric,
      Syn.shift] using hSym.shift.shift.wk.wk
  have hT := transpose_lookup (Γ := Δ) H₂ m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hS := symmetric_at hSym₂ Prf.hyp0 Prf.hyp1
  simpa only [Δ, H₂, m₂, Syn.shift, subst_transpose] using rationalEq_trans (rationalEq_of_eq hT) hS

theorem symmetric_of_matEq_transpose {H m : PTm n}
    (h : Γ ⊢[PRAAx] matEq (transpose H m m) H m m) :
    Γ ⊢[PRAAx] symmetric H m := by
  unfold symmetric symmetricRow
  ipra_enter [hi, hj] with [h' := h] using [subst_matEq, subst_transpose, subst_rationalEq, subst_cell]
  let H₂ := Syn.shift (Syn.shift H)
  let m₂ := Syn.shift (Syn.shift m)
  have hT := transpose_lookup H₂ m₂ m₂ (var 1) (var 0) hi hj
  exact rationalEq_trans (rationalEq_symm (matEq_at h' hi hj)) (rationalEq_of_eq hT)

theorem ratInv_symmetric (H m : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant H m)) :
    Γ ⊢[PRAAx] symmetric (ratInv H m) m := by
  have hdetT : Γ ⊢[PRAAx] nonzero (determinant (transpose H m m) m) :=
    nonzero_of_rationalEq hdet (determinant_transpose H m)
  have hEq := matEq_trans (ratInv_transpose H m hdet)
    (ratInv_congr_matEq (symmetric_to_matEq_transpose hSym) hdetT)
  exact symmetric_of_matEq_transpose hEq

theorem ratInv_matMul (A B m : PTm n) (hA : Γ ⊢[PRAAx] nonzero (determinant A m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] matEq (ratInv (matMul A B m m m) m)
      (matMul (ratInv B m) (ratInv A m) m m m) m m := by
  let AB := matMul A B m m m
  have hAB : Γ ⊢[PRAAx] nonzero (determinant AB m) :=
    nonzero_of_rationalEq
      ((nonzero_multiply_iff (determinant A m) (determinant B m)).iffMpr (.andI hA hB))
      (determinant_matMul A B m)
  have hMid : Γ ⊢[PRAAx] matEq
      (matMul A (matMul (matMul B (ratInv B m) m m m) (ratInv A m) m m m) m m m)
      (identityMat m) m m := by
    have p1 := matMul_congr_right A m m m
      (matMul_congr_left (ratInv A m) m m m (ratInv_mul_right B m hB))
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right A m m m (matMul_id_left (ratInv A m) m m)
    exact matEq_trans p1 (matEq_trans p2 (ratInv_mul_right A m hA))
  have hRight : Γ ⊢[PRAAx]
      matEq (matMul AB (matMul (ratInv B m) (ratInv A m) m m m) m m m) (identityMat m) m m := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_assoc A B (matMul (ratInv B m) (ratInv A m) m m m) m m m m
    have a2 : Γ ⊢[PRAAx] _ := matMul_congr_right A m m m
      (matEq_symm (matMul_assoc B (ratInv B m) (ratInv A m) m m m m))
    exact matEq_trans a1 (matEq_trans a2 hMid)
  exact matInv_unique AB (ratInv AB m) (matMul (ratInv B m) (ratInv A m) m m m) m
    (ratInv_mul_left AB m hAB) hRight

/-! ## Section 2: Positive-Definite Inverse Factorization (`H⁻¹ = L⁻¹ D⁻¹ (L⁻¹)ᵀ`) -/

theorem sameCells_to_matEq {A B m : PTm n} (h : Γ ⊢[PRAAx] sameCells A B m) :
    Γ ⊢[PRAAx] matEq A B m m := by
  refine matEq_intro A B m m ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] sameCells A₂ B₂ m₂ := by
    simpa only [Δ, A₂, B₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      RationalGramCertificate.subst_sameCells, Syn.shift] using h.shift.shift.wk.wk
  exact cell_at A₂ B₂ m₂ (var 1) (var 0) h₂ Prf.hyp1 Prf.hyp0

theorem metric_eq_diagMat (w : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] matEq (metric w m x) (diagMat m (weightList w m x)) m m := by
  refine matEq_intro _ _ _ _ ?_
  let m₂ := Syn.shift (Syn.shift m)
  let x₂ := Syn.shift (Syn.shift x)
  let S₂ := weightList w m₂ x₂
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM : Δ ⊢[PRAAx] cell (metric w m₂ x₂) (var 1) (var 0) ≐
      diagonalEntry S₂ (var 1) (var 0) :=
    diagonal_cell S₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hres : Δ ⊢[PRAAx] rationalEq (cell (metric w m₂ x₂) (var 1) (var 0))
      (cell (diagMat m₂ S₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · have hc : ((var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
          diagonalEntry S₂ (var 1) (var 0) ≐ entry S₂ (var 1) :=
        RationalArithmetic.select_one _ _ _ (eqb_of_eq Prf.hyp0)
      have hd : ((var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
          cell (diagMat m₂ S₂) (var 1) (var 0) ≐ entry S₂ (var 1) :=
        diagMat_diag m₂ S₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      exact rationalEq_of_eq ((hM.wk.eqTrans hc).eqTrans hd.eqSymm)
    · have hc : (neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
          diagonalEntry S₂ (var 1) (var 0) ≐ scalarZero :=
        RationalArithmetic.select_zero _ _ _ (eqb_of_ne Prf.hyp0)
      have hd : (neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
          cell (diagMat m₂ S₂) (var 1) (var 0) ≐ scalarZero :=
        diagMat_off m₂ S₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      exact rationalEq_of_eq ((hM.wk.eqTrans hc).eqTrans hd.eqSymm)
  simpa only [Δ, m₂, x₂, S₂, Syn.shift, subst_metric, subst_diagMat, subst_weightList] using hres

theorem pd_metric_isDiag (H m : PTm n) :
    Γ ⊢[PRAAx] isDiagMat (metric pivotWeight m (pairT H m)) m := by
  refine isDiagMat_intro _ _ ?_
  let H₂ := Syn.shift (Syn.shift H)
  let m₂ := Syn.shift (Syn.shift m)
  let x₂ := pairT H₂ m₂
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ ::
    Γ.map (Fm.shift ∘ Fm.shift)
  have hD : Δ ⊢[PRAAx] _ := matEq_at (metric_eq_diagMat (Γ := Δ) pivotWeight m₂ x₂) Prf.hyp1.wk Prf.hyp0.wk
  have hZ : Δ ⊢[PRAAx] _ := diagMat_off (Γ := Δ) m₂ (weightList pivotWeight m₂ x₂) (var 1) (var 0)
    Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
  have heq : Δ ⊢[PRAAx] _ := rationalEq_trans hD (rationalEq_of_eq hZ)
  simpa only [Δ, H₂, m₂, x₂, Syn.shift, subst_metric, subst_pairT] using heq

private theorem positive_pivot_weight_at (H m k : PTm n) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] le one (inst2 pivotWeight k (pairT H m)) := by
  have hPW := positive_pivots_weights H m hPos
  have hallE : Γ ⊢[PRAAx] lt k m ⟶ le one (inst2 pivotWeight k (pairT H m)) := by
    simpa only [RationalGramDiagonal.positiveWeights, Fm.subst_imp, subst_lt, subst_le,
      subst_inst2, subst_one', subst_pairT, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hPW.allE k
  exact hallE.impE hk

theorem pd_metric_diag_nonzero (H m : PTm n) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift (metric pivotWeight m (pairT H m))) (var 0) (var 0))) := by
  refine .allI (.impI ?_)
  let H₁ := Syn.shift H
  let m₁ := Syn.shift m
  let x₁ := pairT H₁ m₁
  let k : PTm (n + 1) := var 0
  let Δ := lt k m₁ :: Γ.map Fm.shift
  have hPos₁ : Δ ⊢[PRAAx] positivePivots H₁ m₁ := by
    simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_positivePivots]
      using hPos.shift.wk
  have hkPW := positive_pivot_weight_at H₁ m₁ k hPos₁ Prf.hyp0
  have hEq : Δ ⊢[PRAAx]
      rationalEq (cell (metric pivotWeight m₁ x₁) k k) (natCode (inst2 pivotWeight k x₁)) :=
    rationalEq_trans
      (matEq_at (metric_eq_diagMat pivotWeight m₁ x₁) Prf.hyp0 Prf.hyp0)
      (rationalEq_of_eq ((diagMat_diag m₁ (weightList pivotWeight m₁ x₁) k k Prf.hyp0 Prf.hyp0 (.eqRefl k)).eqTrans
        (weight_read pivotWeight m₁ x₁ k Prf.hyp0)))
  have hNZ := (value_of_representation two _ one (ZT.ofNat (inst2 pivotWeight k x₁)) prime_two
    (le_congr (.eqRefl _) (Foundations.GapDecision.zabs_ofNat _).eqSymm hkPW)
    (le_refl one) (natCode_represents (inst2 pivotWeight k x₁))).andE₁
  have hRes := nonzero_of_rationalEq hNZ hEq
  simpa only [Δ, k, H₁, m₁, x₁, Syn.shift, subst_cell, subst_metric, subst_pairT] using hRes

/-- Any symmetric `m × m` matrix `H` with positive Schur pivots admits the rational
matrix factorization `H = Lᵀ · D · L` where `L = scaledFactor H m` and `D` is the diagonal
matrix of positive natural pivot weights `pivotWeight`. -/
theorem pd_factor_matEq (H m : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    let L := scaledFactor H m
    let D := metric pivotWeight m (pairT H m)
    Γ ⊢[PRAAx] matEq H (matMul (matMul (transpose L m m) D m m m) L m m m) m m := by
  intro L D
  have hCert := sameCells_to_matEq (symmetric_positive_certificate H m hSym hPos)
  let P₁ := RationalMatrixProductDeterminant.product (transpose L m m) D m
  have hp1 : Γ ⊢[PRAAx] matEq (matMul (transpose L m m) D m m m) P₁ m m :=
    matEq_matMul_product (transpose L m m) D m
  have hp2 : Γ ⊢[PRAAx] matEq (matMul P₁ L m m m) (certified pivotWeight L m (pairT H m)) m m :=
    matEq_matMul_product P₁ L m
  have hMul := matEq_trans (matMul_congr_left L m m m hp1) hp2
  exact matEq_trans hCert (matEq_symm hMul)

/-- **Positive-definite inverse factorization (`H⁻¹ = L⁻¹ · D⁻¹ · (L⁻¹)ᵀ`)**. -/
theorem pd_inv_factor_matEq (H m : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    let L := scaledFactor H m
    let Linv := ratInv L m
    let D := metric pivotWeight m (pairT H m)
    let Dinv := diagInvMat D m
    Γ ⊢[PRAAx] matEq (ratInv H m)
      (matMul (matMul Linv Dinv m m m) (transpose Linv m m) m m m) m m := by
  intro L Linv D Dinv
  have hHnz : Γ ⊢[PRAAx] nonzero (determinant H m) := symmetric_positive_nonzero H m hSym hPos
  have hLnz : Γ ⊢[PRAAx] nonzero (determinant L m) := positive_pivots_factor_nonzero H m hSym hPos
  have hDdiag : Γ ⊢[PRAAx] _ := pd_metric_isDiag H m
  have hDnz : Γ ⊢[PRAAx] _ := pd_metric_diag_nonzero H m hPos
  let F := matMul (matMul (transpose L m m) D m m m) L m m m
  let G := matMul (matMul Linv Dinv m m m) (transpose Linv m m) m m m
  have s1 : Γ ⊢[PRAAx] matEq (matMul F G m m m)
      (matMul (matMul (transpose L m m) D m m m) (matMul L G m m m) m m m) m m :=
    matMul_assoc (matMul (transpose L m m) D m m m) L G m m m m
  have s2L : Γ ⊢[PRAAx] matEq (matMul L G m m m)
      (matMul (matMul L (matMul Linv Dinv m m m) m m m) (transpose Linv m m) m m m) m m :=
    matEq_symm (matMul_assoc L (matMul Linv Dinv m m m) (transpose Linv m m) m m m m)
  have s3L : Γ ⊢[PRAAx] matEq (matMul L (matMul Linv Dinv m m m) m m m) Dinv m m :=
    matEq_trans (matEq_symm (matMul_assoc L Linv Dinv m m m m))
      (matEq_trans (matMul_congr_left Dinv m m m (ratInv_mul_right L m hLnz))
        (matMul_id_left Dinv m m))
  have s4 : Γ ⊢[PRAAx] matEq (matMul F G m m m)
      (matMul (matMul (transpose L m m) D m m m) (matMul Dinv (transpose Linv m m) m m m) m m m) m m :=
    matEq_trans s1 (matMul_congr_right _ m m m (matEq_trans s2L (matMul_congr_left _ m m m s3L)))
  have s5 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose L m m) D m m m) (matMul Dinv (transpose Linv m m) m m m) m m m)
      (matMul (transpose L m m) (transpose Linv m m) m m m) m m := by
    have a2 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose L m m) D (matMul Dinv (transpose Linv m m) m m m) m m m m
    have a3 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose L m m) m m m
      (matEq_symm (matMul_assoc D Dinv (transpose Linv m m) m m m m))
    have a4 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose L m m) m m m
      (matEq_trans (matMul_congr_left (transpose Linv m m) m m m
        (matMul_diag_diagInv_right D m hDdiag hDnz))
        (matMul_id_left (transpose Linv m m) m m))
    exact matEq_trans a2 (matEq_trans a3 a4)
  have s6 : Γ ⊢[PRAAx] matEq (matMul (transpose L m m) (transpose Linv m m) m m m) (identityMat m) m m :=
    matEq_trans (matEq_symm (transpose_matMul Linv L m m m))
      (matEq_trans (transpose_congr_matEq (ratInv_mul_left L m hLnz)) (transpose_identityMat m))
  have hRight : Γ ⊢[PRAAx] matEq (matMul H G m m m) (identityMat m) m m :=
    matEq_trans (matMul_congr_left G m m m (pd_factor_matEq H m hSym hPos))
      (matEq_trans s4 (matEq_trans s5 s6))
  exact matInv_unique H (ratInv H m) G m (ratInv_mul_left H m hHnz) hRight

/-! ## Section 3: Signed Rational Inequalities and Root-Free Weighted Cauchy–Schwarz -/

theorem rationalLE_of_rationalEq_left {a a' b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hb : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a' b :=
  transitive (eq_le ha.eqSymm) hb

theorem rationalLE_of_rationalEq_right {a b b' : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b b') (ha : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a b' :=
  transitive ha (eq_le hb)

theorem rationalLE_of_rationalEq {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hb : Γ ⊢[PRAAx] rationalEq b b')
    (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a' b' :=
  rationalLE_of_rationalEq_right hb (rationalLE_of_rationalEq_left ha h)

private theorem product_nonneg' {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hb : Γ ⊢[PRAAx] rationalLE scalarZero b) :
    Γ ⊢[PRAAx] rationalLE scalarZero (multiply a b) :=
  product_nonnegative a b ha hb

theorem rationalLE_add_nonneg {a b c d : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE a b) (hc : Γ ⊢[PRAAx] rationalLE c d) :
    Γ ⊢[PRAAx] rationalLE (add a c) (add b d) :=
  add_monotone a b c d ha hc

theorem rationalLE_mul_nonneg {a b c d : PTm n}
    (ha0 : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (hc0 : Γ ⊢[PRAAx] rationalLE scalarZero c)
    (ha : Γ ⊢[PRAAx] rationalLE a b) (hc : Γ ⊢[PRAAx] rationalLE c d) :
    Γ ⊢[PRAAx] rationalLE (multiply a c) (multiply b d) :=
  multiply_monotone₂ a c b d (nonneg_num_of_rationalLE_zero hc0)
    (nonneg_num_of_rationalLE_zero (transitive ha0 ha)) ha hc

private theorem sq_nonneg_zt (u : ZT n) : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (u * u) := by
  refine .orE (le_total u.neg u.pos) ?_ ?_
  · let d := monus u.pos u.neg
    have hd : (le u.neg u.pos :: Γ) ⊢[PRAAx] u.pos ≐ u.neg + d :=
      eq_add_of_le (Γ := le u.neg u.pos :: Γ) Prf.hyp0
    apply zle_of_toZ (d * d)
    have hnd := natEq hd
    simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_zero, map_zero, _root_.zero_add]
    simp only [ZT.toZ] at *
    rw [hnd]
    ipra_simps
    ring
  · let d := monus u.neg u.pos
    have hd : (le u.pos u.neg :: Γ) ⊢[PRAAx] u.neg ≐ u.pos + d :=
      eq_add_of_le (Γ := le u.pos u.neg :: Γ) Prf.hyp0
    apply zle_of_toZ (d * d)
    have hnd := natEq hd
    simp only [ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_zero, map_zero, _root_.zero_add]
    simp only [ZT.toZ] at *
    rw [hnd]
    ipra_simps
    ring

/-- Every rational square `a * a` is nonnegative (`0 ≤ a * a`). -/
theorem sq_nonneg (a : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (multiply a a) := by
  have hr : Γ ⊢[PRAAx] represents (multiply a a) (numeratorOf a * numeratorOf a)
      (denominatorOf a * denominatorOf a) :=
    represents_multiply a a _ _ _ _ (represents_self a) (represents_self a)
  refine order_of_representations scalarZero (multiply a a) (ZT.ofNat zero)
    (numeratorOf a * numeratorOf a) one (denominatorOf a * denominatorOf a)
    (natCode_represents zero) hr (le_refl one)
    (positive_product (denominator_positive a) (denominator_positive a)) ?_
  have hs := sq_nonneg_zt (Γ := Γ) (numeratorOf a)
  ipra_zle 1 * zsl hs

theorem positive_nonneg {a : PTm n} (h : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] rationalLE scalarZero a :=
  rationalLE_zero_of_nonneg_num (le_of_lt h)

private theorem positive_num_eq' {a : PTm n} (h : Γ ⊢[PRAAx] positive a) :
    let u := numeratorOf a
    Γ ⊢[PRAAx] zabs u ≐ succ (monus u.pos (succ u.neg)) ⋏ ZT.eq u (ZT.ofNat (zabs u)) := by
  let u := numeratorOf a
  let d := monus u.pos (succ u.neg)
  have sp := eq_add_of_le h
  have hsq : Γ ⊢[PRAAx] zabs u * zabs u ≐ succ d * succ d := by
    apply deriveNat
    rw [Foundations.GapDecision.zabs_sq]
    have h1 := natEq sp
    have zu : ZT.toZ Γ u = Groth.ι (Q.mk Γ (succ d)) := by
      simp only [ZT.toZ, Q.mk_add, map_add, Q.mk_succ, map_add, map_one] at h1 ⊢
      linear_combination h1
    rw [zu]
    simp only [Q.mk_mul, map_mul]
  have hz : Γ ⊢[PRAAx] zabs u ≐ succ d := Common.eq_of_sq_eq hsq
  have heq : Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat (zabs u)) := by
    apply ZT.derive
    rw [ZT.toZ_ofNat]
    have h1 := natEq sp
    have h2 := natEq hz
    simp only [ZT.toZ, Q.mk_add, map_add]
    simp only [Q.mk_add, map_add, Q.mk_succ, map_add, map_one] at h1 h2
    linear_combination h1 - h2
  exact .andI hz heq

theorem positive_reciprocal {a : PTm n} (h : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] positive (reciprocal a) := by
  have haNZ := positive_nonzero h
  have hrep := reciprocal_represents a haNZ
  have hposNum := positive_num_eq' h
  let u := numeratorOf (reciprocal a)
  let na := zabs (numeratorOf a)
  let da := denominatorOf a
  let D := denominatorOf (reciprocal a)
  have hna : Γ ⊢[PRAAx] le one na := haNZ
  have hda : Γ ⊢[PRAAx] le one da := denominator_positive a
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive (reciprocal a)
  have hZ : Γ ⊢[PRAAx] ZT.eq (u * ZT.ofNat (na * na)) (ZT.ofNat (da * na) * ZT.ofNat D) := by
    have hEq := hrep.eqSymm
    apply ZT.derive
    have e1 := ZT.toZ_eq hEq
    have e2 := ZT.toZ_eq hposNum.andE₂
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e1 e2 ⊢
    rw [e1, e2]
  have hNat : Γ ⊢[PRAAx] u.pos * (na * na) ≐ u.neg * (na * na) + (da * na * D) := by
    have he := ZT.toZ_eq hZ
    simp only [u, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at he
    simp only [ZT.toZ] at he
    apply deriveNat
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
    linear_combination he
  have hPosProd : Γ ⊢[PRAAx] le one (da * na * D) := by
    ipra_pos with [hda, hna, hD]
  have hStrict : Γ ⊢[PRAAx] lt (u.neg * (na * na)) (u.pos * (na * na)) := by
    ipra_le sl hPosProd with natEq hNat
  refine .orE (lt_or_le u.neg u.pos) Prf.hyp0 ?_
  have hLe : (le u.pos u.neg :: Γ) ⊢[PRAAx] le (u.pos * (na * na)) (u.neg * (na * na)) := by
    ipra_le sl Prf.hyp0 * 𝔞 (na * na)
  exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hLe hStrict.wk))

theorem positive_mul {a b : PTm n} (ha : Γ ⊢[PRAAx] positive a) (hb : Γ ⊢[PRAAx] positive b) :
    Γ ⊢[PRAAx] positive (multiply a b) := by
  have hrep := represents_multiply a b _ _ _ _ (positive_represents ha) (positive_represents hb)
  let u := numeratorOf (multiply a b)
  let na := zabs (numeratorOf a)
  let nb := zabs (numeratorOf b)
  let da := denominatorOf a
  let db := denominatorOf b
  let D := denominatorOf (multiply a b)
  have hna : Γ ⊢[PRAAx] le one na := positive_nonzero ha
  have hnb : Γ ⊢[PRAAx] le one nb := positive_nonzero hb
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive (multiply a b)
  have hNat : Γ ⊢[PRAAx] u.pos * (da * db) ≐ u.neg * (da * db) + (na * nb * D) := by
    have he := ZT.toZ_eq hrep
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at he
    simp only [ZT.toZ] at he
    apply deriveNat
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
    linear_combination -he
  have hPosProd : Γ ⊢[PRAAx] le one (na * nb * D) := by
    ipra_pos with [hna, hnb, hD]
  have hStrict : Γ ⊢[PRAAx] lt (u.neg * (da * db)) (u.pos * (da * db)) := by
    ipra_le sl hPosProd with natEq hNat
  refine .orE (lt_or_le u.neg u.pos) Prf.hyp0 ?_
  have hLe : (le u.pos u.neg :: Γ) ⊢[PRAAx] le (u.pos * (da * db)) (u.neg * (da * db)) := by
    ipra_le sl Prf.hyp0 * 𝔞 (da * db)
  exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hLe hStrict.wk))

private theorem diff_nonneg {a b : PTm n} (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE scalarZero (subtract b a) := by
  have hrep : Γ ⊢[PRAAx] _ := represents_add b (negative a) _ _ _ _ (represents_self b) (negative_value a)
  let u := numeratorOf (subtract b a)
  let da := denominatorOf a
  let db := denominatorOf b
  let D := denominatorOf (subtract b a)
  let slack := monus (left b a) (left a b)
  have hEq : Γ ⊢[PRAAx] u.pos * (db * da) ≐ u.neg * (db * da) + D * slack := by
    have he := ZT.toZ_eq hrep
    have e := natEq (eq_add_of_le h)
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul] at he
    simp only [ZT.toZ] at he
    simp only [left, Q.mk_add, Q.mk_mul, map_add, map_mul] at e
    apply deriveNat
    dsimp only [u, da, db, D, slack, subtract, left]
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
    linear_combination -he + Groth.ι (Q.mk Γ (denominatorOf (add b (negative a)))) * e
  have hNat : Γ ⊢[PRAAx] le (u.neg * (db * da)) (u.pos * (db * da)) := le_of_eq_add hEq
  refine rationalLE_zero_of_nonneg_num ?_
  refine .orE (le_total u.neg u.pos) Prf.hyp0 ?_
  have hlt : (le u.pos u.neg :: Γ) ⊢[PRAAx]
      le (u.neg * (db * da)) (u.pos * (db * da)) := hNat.wk
  exact .orE (lt_or_eq_of_le (Prf.hyp0 : (le u.pos u.neg :: Γ) ⊢[PRAAx] le u.pos u.neg))
    (by
      have hp : (lt u.pos u.neg :: le u.pos u.neg :: Γ) ⊢[PRAAx] lt u.pos u.neg := Prf.hyp0
      have dPos : (lt u.pos u.neg :: le u.pos u.neg :: Γ) ⊢[PRAAx] le one (db * da) :=
        positive_product (denominator_positive b).wk.wk (denominator_positive a).wk.wk
      have h1 : (lt u.pos u.neg :: le u.pos u.neg :: Γ) ⊢[PRAAx]
          le (u.pos * (db * da) + (db * da)) (u.neg * (db * da)) := by
        ipra_le sl hp * 𝔞 (db * da)
      have h2 : (lt u.pos u.neg :: le u.pos u.neg :: Γ) ⊢[PRAAx]
          lt (u.pos * (db * da)) (u.pos * (db * da) + (db * da)) := by
        ipra_le sl dPos
      have hStrict : (lt u.pos u.neg :: le u.pos u.neg :: Γ) ⊢[PRAAx]
          lt (u.pos * (db * da)) (u.neg * (db * da)) := lt_of_lt_of_le h2 h1
      exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hlt.wk hStrict)))
    (le_congr Prf.hyp0 (.eqRefl u.pos) (le_refl u.pos))

private theorem rationalLE_of_add_nonneg {a b d : PTm n}
    (hd : Γ ⊢[PRAAx] rationalLE scalarZero d) (heq : Γ ⊢[PRAAx] rationalEq (add a d) b) :
    Γ ⊢[PRAAx] rationalLE a b := by
  have h0 : Γ ⊢[PRAAx] rationalLE a (add a scalarZero) :=
    eq_le (rationalEq_symm (rationalEq_trans (rationalEq_of_eq (add_zero_right a)) (rationalEq_recode a)))
  have h1 : Γ ⊢[PRAAx] rationalLE (add a scalarZero) (add a d) :=
    add_monotone a a scalarZero d (reflexive a) hd
  exact transitive h0 (transitive h1 (eq_le heq))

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

private theorem sq_le_zero_implies_eq_zero {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (multiply a a) scalarZero) :
    Γ ⊢[PRAAx] rationalEq a scalarZero := by
  have hNonneg := sq_nonneg (Γ := Γ) a
  have hEq0 : Γ ⊢[PRAAx] rationalEq (multiply a a) scalarZero := antisymm h hNonneg
  let u := numeratorOf a
  refine .orE (eq_or_ne u.neg u.pos) (rationalEq_zero_of_num_eq Prf.hyp0) ?_
  have dNZ : (neg (u.neg ≐ u.pos) :: Γ) ⊢[PRAAx] le one (zabs u) := by
    refine .orE (lt_or_le zero (zabs u)) Prf.hyp0 ?_
    let Δ := le (zabs u) zero :: neg (u.neg ≐ u.pos) :: Γ
    have hz : Δ ⊢[PRAAx] zabs u ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    have heq : Δ ⊢[PRAAx] u.neg ≐ u.pos := by
      refine .orE (le_total u.neg u.pos) ?_ ?_
      · let d := monus u.pos u.neg
        have hd : (le u.neg u.pos :: Δ) ⊢[PRAAx] u.pos ≐ u.neg + d :=
          eq_add_of_le (Γ := le u.neg u.pos :: Δ) Prf.hyp0
        have hnd := natEq hd
        simp only [Q.mk_add, map_add] at hnd
        have hdsq : (le u.neg u.pos :: Δ) ⊢[PRAAx] d * d ≐ zero * zero := by
          apply deriveNat
          have hw : (le u.neg u.pos :: Δ) ⊢[PRAAx] zabs u * zabs u ≐ zero :=
            ((congrMul hz hz).eqTrans (mul_zero zero)).wk
          have z2 := Foundations.GapDecision.zabs_sq (Γ := le u.neg u.pos :: Δ) u
          have h2w := natEq hw
          simp only [ZT.toZ] at z2
          simp only [Q.mk_mul, Q.mk_zero, map_mul, map_zero] at h2w z2 ⊢
          rw [hnd] at z2
          rw [z2] at h2w
          linear_combination h2w
        have hd0 := Common.eq_of_sq_eq hdsq
        exact (hd.eqTrans ((congrAdd (.eqRefl u.neg) hd0).eqTrans (add_zero _))).eqSymm
      · let d := monus u.neg u.pos
        have hd : (le u.pos u.neg :: Δ) ⊢[PRAAx] u.neg ≐ u.pos + d :=
          eq_add_of_le (Γ := le u.pos u.neg :: Δ) Prf.hyp0
        have hnd := natEq hd
        simp only [Q.mk_add, map_add] at hnd
        have hdsq : (le u.pos u.neg :: Δ) ⊢[PRAAx] d * d ≐ zero * zero := by
          apply deriveNat
          have hw : (le u.pos u.neg :: Δ) ⊢[PRAAx] zabs u * zabs u ≐ zero :=
            ((congrMul hz hz).eqTrans (mul_zero zero)).wk
          have z2 := Foundations.GapDecision.zabs_sq (Γ := le u.pos u.neg :: Δ) u
          have h2w := natEq hw
          simp only [ZT.toZ] at z2
          simp only [Q.mk_mul, Q.mk_zero, map_mul, map_zero] at h2w z2 ⊢
          rw [hnd] at z2
          rw [z2] at h2w
          linear_combination h2w
        have hd0 := Common.eq_of_sq_eq hdsq
        exact hd.eqTrans ((congrAdd (.eqRefl u.pos) hd0).eqTrans (add_zero _))
    exact .botE _ (Prf.hyp0.wk.impE heq)
  have haaNZ : (neg (u.neg ≐ u.pos) :: Γ) ⊢[PRAAx] nonzero (multiply a a) := by
    have hrep := represents_multiply (Γ := neg (u.neg ≐ u.pos) :: Γ) a a _ _ _ _
      (represents_self a) (represents_self a)
    have hzm : (neg (u.neg ≐ u.pos) :: Γ) ⊢[PRAAx] le one (zabs (u * u)) := by
      have zm := Foundations.GapDecision.zabs_mul (Γ := neg (u.neg ≐ u.pos) :: Γ) u u
      exact le_congr (.eqRefl one) zm.eqSymm (positive_product dNZ dNZ)
    exact (value_of_representation two _ _ _ prime_two hzm
      (positive_product (denominator_positive a) (denominator_positive a)) hrep).andE₁
  have hZeroNZ : (neg (u.neg ≐ u.pos) :: Γ) ⊢[PRAAx] nonzero scalarZero :=
    nonzero_of_rationalEq haaNZ (rationalEq_symm hEq0.wk)
  exact .botE _ (not_nonzero_of_rationalEq_zero (rationalEq_refl scalarZero) hZeroNZ)

/-- **One-step root-free weighted Cauchy–Schwarz inequality**:
if `0 ≤ S_a`, `0 ≤ S_b`, `S_ab² ≤ S_a · S_b`, and `0 < w`, then
`(S_ab + a b)² ≤ (S_a + w a²) · (S_b + b² / w)`. -/
theorem cauchy_schwarz_step (S_a S_b S_ab a b w : PTm n)
    (hSa : Γ ⊢[PRAAx] rationalLE scalarZero S_a)
    (hSb : Γ ⊢[PRAAx] rationalLE scalarZero S_b)
    (hCS : Γ ⊢[PRAAx] rationalLE (multiply S_ab S_ab) (multiply S_a S_b))
    (hw : Γ ⊢[PRAAx] positive w) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (add S_ab (multiply a b)) (add S_ab (multiply a b)))
      (multiply (add S_a (multiply w (multiply a a))) (add S_b (divide (multiply b b) w))) := by
  have hSaNum := nonneg_num_of_rationalLE_zero hSa
  let L := multiply (add S_ab (multiply a b)) (add S_ab (multiply a b))
  let R := multiply (add S_a (multiply w (multiply a a))) (add S_b (divide (multiply b b) w))
  refine .orE (lt_or_eq_of_le hSaNum) ?_ ?_
  · -- Branch `positive S_a`: scale by `w · S_a > 0`
    let Γ₁ := positive S_a :: Γ
    have hSaPos : Γ₁ ⊢[PRAAx] positive S_a := Prf.hyp0
    have hw₁ : Γ₁ ⊢[PRAAx] positive w := hw.wk
    let k := multiply w S_a
    have hkPos : Γ₁ ⊢[PRAAx] positive k := positive_mul hw₁ hSaPos
    let T_a := add S_a (multiply w (multiply a a))
    let T_wSb := add (multiply w S_b) (multiply b b)
    have hTa0 : Γ₁ ⊢[PRAAx] rationalLE scalarZero T_a := by
      have hwa0 : Γ₁ ⊢[PRAAx] rationalLE scalarZero (multiply w (multiply a a)) :=
        product_nonneg' (positive_nonneg hw₁) (sq_nonneg a)
      have hZA : Γ₁ ⊢[PRAAx] rationalEq (add scalarZero scalarZero) scalarZero :=
        rationalEq_trans (rationalEq_of_eq (add_zero_left scalarZero)) (rationalEq_recode scalarZero)
      exact rationalLE_of_rationalEq_left hZA (rationalLE_add_nonneg hSa.wk hwa0)
    have hwDiv : Γ₁ ⊢[PRAAx]
        rationalEq (multiply w (add S_b (divide (multiply b b) w))) T_wSb := by
      have hwNZ := positive_nonzero hw₁
      have d1 : Γ₁ ⊢[PRAAx] multiply w (add S_b (divide (multiply b b) w)) ≐
          add (multiply w S_b) (multiply w (divide (multiply b b) w)) :=
        multiply_add w S_b (divide (multiply b b) w)
      have d2 : Γ₁ ⊢[PRAAx] multiply w (divide (multiply b b) w) ≐ recode (multiply b b) :=
        (multiply_commutative w _).eqTrans (multiply_divide_cancel (multiply b b) w hwNZ)
      exact rationalEq_trans (rationalEq_of_eq d1)
        (rationalEq_add_congr (rationalEq_refl _) (rationalEq_trans (rationalEq_of_eq d2)
          (rationalEq_recode _)))
    have hkR : Γ₁ ⊢[PRAAx] rationalEq (multiply k R) (multiply (multiply S_a T_a) T_wSb) := by
      have a1 : Γ₁ ⊢[PRAAx] multiply (multiply w S_a) (multiply T_a (add S_b (divide (multiply b b) w))) ≐
          multiply (multiply S_a T_a) (multiply w (add S_b (divide (multiply b b) w))) := by
        have hws : Γ₁ ⊢[PRAAx] multiply w S_a ≐ multiply S_a w := multiply_commutative w S_a
        exact (multiply_congr hws (.eqRefl _)).eqTrans
          ((multiply_associative S_a w _).eqTrans
            ((multiply_congr (.eqRefl S_a)
              ((multiply_associative w T_a _).eqSymm.eqTrans
                ((multiply_congr (multiply_commutative w T_a) (.eqRefl _)).eqTrans
                  (multiply_associative T_a w _)))).eqTrans
              (multiply_associative S_a T_a _).eqSymm))
      exact rationalEq_trans (rationalEq_of_eq a1)
        (rationalEq_multiply_congr (rationalEq_refl _) hwDiv)
    let D₁ := subtract (multiply b S_a) (multiply (multiply w a) S_ab)
    let Gap := subtract (multiply S_a S_b) (multiply S_ab S_ab)
    let D := add (multiply D₁ D₁) (multiply w (multiply T_a Gap))
    have hD0 : Γ₁ ⊢[PRAAx] rationalLE scalarZero D := by
      have hG0 : Γ₁ ⊢[PRAAx] rationalLE scalarZero Gap := diff_nonneg hCS.wk
      have hT20 : Γ₁ ⊢[PRAAx] rationalLE scalarZero (multiply w (multiply T_a Gap)) :=
        product_nonneg' (positive_nonneg hw₁) (product_nonneg' hTa0 hG0)
      have hZA : Γ₁ ⊢[PRAAx] rationalEq (add scalarZero scalarZero) scalarZero :=
        rationalEq_trans (rationalEq_of_eq (add_zero_left scalarZero)) (rationalEq_recode scalarZero)
      exact rationalLE_of_rationalEq_left hZA (rationalLE_add_nonneg (sq_nonneg D₁) hT20)
    have hkLEq : Γ₁ ⊢[PRAAx]
        rationalEq (add (multiply k L) D) (multiply (multiply S_a T_a) T_wSb) := by
      -- Build polynomial `represents` certificates on `(S_a, S_b, S_ab, a, b, w)`
      have ra := represents_self (Γ := Γ₁) S_a
      have rb := represents_self (Γ := Γ₁) S_b
      have rab := represents_self (Γ := Γ₁) S_ab
      have r_a := represents_self (Γ := Γ₁) a
      have r_b := represents_self (Γ := Γ₁) b
      have rw_ := represents_self (Γ := Γ₁) w
      have r_ab := represents_multiply a b _ _ _ _ r_a r_b
      have r_Sab_ab := represents_add S_ab (multiply a b) _ _ _ _ rab r_ab
      have r_L := represents_multiply _ _ _ _ _ _ r_Sab_ab r_Sab_ab
      have r_k := represents_multiply w S_a _ _ _ _ rw_ ra
      have r_kL := represents_multiply k L _ _ _ _ r_k r_L
      have r_aa := represents_multiply a a _ _ _ _ r_a r_a
      have r_waa := represents_multiply w (multiply a a) _ _ _ _ rw_ r_aa
      have r_Ta := represents_add S_a (multiply w (multiply a a)) _ _ _ _ ra r_waa
      have r_bSa := represents_multiply b S_a _ _ _ _ r_b ra
      have r_wa := represents_multiply w a _ _ _ _ rw_ r_a
      have r_waSab := represents_multiply (multiply w a) S_ab _ _ _ _ r_wa rab
      have r_D1' := represents_add (multiply b S_a) (negative (multiply (multiply w a) S_ab)) _ _ _ _
        r_bSa
        (RationalRepresentations.represents_negative (multiply (multiply w a) S_ab) _ _ r_waSab)
      have r_T1 := represents_multiply D₁ D₁ _ _ _ _ r_D1' r_D1'
      have r_SaSb := represents_multiply S_a S_b _ _ _ _ ra rb
      have r_Sab2 := represents_multiply S_ab S_ab _ _ _ _ rab rab
      have r_Gap := represents_add (multiply S_a S_b) (negative (multiply S_ab S_ab)) _ _ _ _
        r_SaSb
        (RationalRepresentations.represents_negative (multiply S_ab S_ab) _ _ r_Sab2)
      have r_TaGap := represents_multiply T_a Gap _ _ _ _ r_Ta r_Gap
      have r_T2 := represents_multiply w (multiply T_a Gap) _ _ _ _ rw_ r_TaGap
      have r_D := represents_add (multiply D₁ D₁) (multiply w (multiply T_a Gap)) _ _ _ _ r_T1 r_T2
      have r_LHS := represents_add (multiply k L) D _ _ _ _ r_kL r_D
      have r_SaTa := represents_multiply S_a T_a _ _ _ _ ra r_Ta
      have r_wSb := represents_multiply w S_b _ _ _ _ rw_ rb
      have r_bb := represents_multiply b b _ _ _ _ r_b r_b
      have r_TwSb := represents_add (multiply w S_b) (multiply b b) _ _ _ _ r_wSb r_bb
      have r_RHS := represents_multiply (multiply S_a T_a) T_wSb _ _ _ _ r_SaTa r_TwSb
      have d1 : Γ₁ ⊢[PRAAx] le one (denominatorOf S_a) := denominator_positive S_a
      have d2 : Γ₁ ⊢[PRAAx] le one (denominatorOf S_b) := denominator_positive S_b
      have d3 : Γ₁ ⊢[PRAAx] le one (denominatorOf S_ab) := denominator_positive S_ab
      have d4 : Γ₁ ⊢[PRAAx] le one (denominatorOf a) := denominator_positive a
      have d5 : Γ₁ ⊢[PRAAx] le one (denominatorOf b) := denominator_positive b
      have d6 : Γ₁ ⊢[PRAAx] le one (denominatorOf w) := denominator_positive w
      refine rationalEq_of_eq (canonical_equal _ _ _ _ _ _
        (add_guard _ _) (multiply_guard _ _) r_LHS r_RHS
        (by ipra_pos with [d1, d2, d3, d4, d5, d6])
        (by ipra_pos with [d1, d2, d4, d5, d6]) ?_)
      apply ZT.derive
      simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat,
        Q.mk_mul, map_mul]
      ring
    have hScaled : Γ₁ ⊢[PRAAx] rationalLE (multiply k L) (multiply k R) :=
      rationalLE_of_add_nonneg hD0 (rationalEq_trans hkLEq (rationalEq_symm hkR))
    exact cancel_positive_rationalLE hkPos hScaled
  · -- Branch `(num S_a).neg ≐ (num S_a).pos`: `S_a = 0`, `S_ab = 0`
    let Γ₀ := ((numeratorOf S_a).neg ≐ (numeratorOf S_a).pos) :: Γ
    have hSa0 : Γ₀ ⊢[PRAAx] rationalEq S_a scalarZero :=
      rationalEq_zero_of_num_eq Prf.hyp0
    have hCS0 : Γ₀ ⊢[PRAAx] rationalLE (multiply S_ab S_ab) scalarZero :=
      rationalLE_of_rationalEq_right
        (rationalEq_trans (rationalEq_multiply_congr hSa0 (rationalEq_refl _))
          (rationalEq_of_eq (multiply_zero_left S_b)))
        hCS.wk
    have hSab0 : Γ₀ ⊢[PRAAx] rationalEq S_ab scalarZero :=
      sq_le_zero_implies_eq_zero hCS0
    have hL_eq : Γ₀ ⊢[PRAAx] rationalEq L (multiply (multiply a a) (multiply b b)) := by
      have h0 : Γ₀ ⊢[PRAAx] rationalEq (add S_ab (multiply a b)) (multiply a b) :=
        rationalEq_trans (rationalEq_add_congr hSab0 (rationalEq_refl _))
          (rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _))
      have h1 : Γ₀ ⊢[PRAAx] rationalEq L (multiply (multiply a b) (multiply a b)) :=
        rationalEq_multiply_congr h0 h0
      have h2 : Γ₀ ⊢[PRAAx] multiply (multiply a b) (multiply a b) ≐
          multiply (multiply a a) (multiply b b) := by
        have rep1 : Γ₀ ⊢[PRAAx] _ := represents_multiply (multiply a b) (multiply a b) _ _ _ _
          (represents_multiply a b _ _ _ _ (represents_self a) (represents_self b))
          (represents_multiply a b _ _ _ _ (represents_self a) (represents_self b))
        have rep2 : Γ₀ ⊢[PRAAx] _ := represents_multiply (multiply a a) (multiply b b) _ _ _ _
          (represents_multiply a a _ _ _ _ (represents_self a) (represents_self a))
          (represents_multiply b b _ _ _ _ (represents_self b) (represents_self b))
        refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _) rep1 rep2
          (by ipra_pos with [denominator_positive a, denominator_positive b])
          (by ipra_pos with [denominator_positive a, denominator_positive b]) ?_
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
        ring
      exact rationalEq_trans h1 (rationalEq_of_eq h2)
    have hw_aa : Γ₀ ⊢[PRAAx] rationalLE scalarZero (multiply w (multiply a a)) :=
      product_nonneg' (positive_nonneg hw.wk) (sq_nonneg a)
    have hGap0 : Γ₀ ⊢[PRAAx] rationalLE scalarZero (multiply (multiply w (multiply a a)) S_b) :=
      product_nonneg' hw_aa hSb.wk
    have hR_eq : Γ₀ ⊢[PRAAx]
        rationalEq (add L (multiply (multiply w (multiply a a)) S_b)) R := by
      have hWa : Γ₀ ⊢[PRAAx] rationalEq (add S_a (multiply w (multiply a a))) (multiply w (multiply a a)) :=
        rationalEq_trans (rationalEq_add_congr hSa0 (rationalEq_refl _))
          (rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _))
      have hMulDist : Γ₀ ⊢[PRAAx]
          rationalEq (multiply (multiply w (multiply a a)) (add S_b (divide (multiply b b) w)))
            (add (multiply (multiply w (multiply a a)) S_b)
              (multiply (multiply w (multiply a a)) (divide (multiply b b) w))) :=
        rationalEq_of_eq (multiply_add _ _ _)
      have hCancel : Γ₀ ⊢[PRAAx]
          rationalEq (multiply (multiply w (multiply a a)) (divide (multiply b b) w))
            (multiply (multiply a a) (multiply b b)) := by
        have hwNZ : Γ₀ ⊢[PRAAx] nonzero w := positive_nonzero hw.wk
        have e1 : Γ₀ ⊢[PRAAx] multiply (multiply w (multiply a a)) (divide (multiply b b) w) ≐
            multiply (multiply a a) (multiply w (divide (multiply b b) w)) :=
          (multiply_congr (multiply_commutative w _) (.eqRefl _)).eqTrans
            (multiply_associative (multiply a a) w _)
        have e2 : Γ₀ ⊢[PRAAx] multiply w (divide (multiply b b) w) ≐ recode (multiply b b) :=
          (multiply_commutative w _).eqTrans (multiply_divide_cancel (multiply b b) w hwNZ)
        exact rationalEq_trans (rationalEq_of_eq e1)
          (rationalEq_multiply_congr (rationalEq_refl _)
            (rationalEq_trans (rationalEq_of_eq e2) (rationalEq_recode _)))
      have hR' : Γ₀ ⊢[PRAAx]
          rationalEq R (add (multiply (multiply w (multiply a a)) S_b) L) :=
        rationalEq_trans (rationalEq_multiply_congr hWa (rationalEq_refl _))
          (rationalEq_trans hMulDist
            (rationalEq_add_congr (rationalEq_refl _)
              (rationalEq_trans hCancel (rationalEq_symm hL_eq))))
      exact rationalEq_trans (rationalEq_of_eq (add_commutative _ _)) (rationalEq_symm hR')
    exact rationalLE_of_add_nonneg hGap0 hR_eq

/-- Summand body `a_k · b_k`. -/
def dotProdBody (aB bB : PTm 2) : PTm 2 := multiply aB bB

/-- Summand body `w_k · a_k²`. -/
def weightedSqBody (wB aB : PTm 2) : PTm 2 := multiply wB (multiply aB aB)

/-- Summand body `b_k² / w_k`. -/
def weightedDivSqBody (wB bB : PTm 2) : PTm 2 := divide (multiply bB bB) wB

@[simp] theorem inst2_dotProdBody (aB bB : PTm 2) (k x : PTm n) :
    inst2 (dotProdBody aB bB) k x = multiply (inst2 aB k x) (inst2 bB k x) := by
  simp only [dotProdBody, inst2, RationalArithmetic.subst_multiply]

@[simp] theorem inst2_weightedSqBody (wB aB : PTm 2) (k x : PTm n) :
    inst2 (weightedSqBody wB aB) k x =
      multiply (inst2 wB k x) (multiply (inst2 aB k x) (inst2 aB k x)) := by
  simp only [weightedSqBody, inst2, RationalArithmetic.subst_multiply]

@[simp] theorem inst2_weightedDivSqBody (wB bB : PTm 2) (k x : PTm n) :
    inst2 (weightedDivSqBody wB bB) k x =
      divide (multiply (inst2 bB k x) (inst2 bB k x)) (inst2 wB k x) := by
  simp only [weightedDivSqBody, inst2, subst_divide, RationalArithmetic.subst_multiply]

private theorem scalarZero_eq_integerCode_zero :
    Γ ⊢[PRAAx] (scalarZero : PTm n) ≐ RationalIntegerNormalization.integerCode (ZT.natLit 0) :=
  RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.natLit 0) one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_ofNat, ZT.toZ_mul, ZT.toZ_natLit, Q.mk_zero, Q.mk_one, map_zero, map_one]; ring))

private theorem sum_zero_eq_scalarZero (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] sum f zero x ≐ scalarZero :=
  (RationalFiniteSum.sum_zero f x).eqTrans scalarZero_eq_integerCode_zero.eqSymm

/-- **Weighted Cauchy–Schwarz over signed rationals**:
for any term bodies `aB bB wB : PTm 2` with `∀ k < m, positive (wB(k, x))`,
both weighted quadratic sums are nonnegative and
`(∑_{k<m} a_k b_k)² ≤ (∑_{k<m} w_k a_k²) · (∑_{k<m} b_k² / w_k)`. -/
theorem rational_weighted_cauchy_schwarz (aB bB wB : PTm 2) (m x : PTm n)
    (hw : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      positive (inst2 wB (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx]
      rationalLE scalarZero (sum (weightedSqBody wB aB) m x) ⋏
      rationalLE scalarZero (sum (weightedDivSqBody wB bB) m x) ⋏
      rationalLE
        (multiply (sum (dotProdBody aB bB) m x) (sum (dotProdBody aB bB) m x))
        (multiply (sum (weightedSqBody wB aB) m x) (sum (weightedDivSqBody wB bB) m x)) := by
  let P : Fm PTm (n + 1) :=
    rationalLE scalarZero (sum (weightedSqBody wB aB) (var 0) (Syn.shift x)) ⋏
    rationalLE scalarZero (sum (weightedDivSqBody wB bB) (var 0) (Syn.shift x)) ⋏
    rationalLE
      (multiply (sum (dotProdBody aB bB) (var 0) (Syn.shift x))
        (sum (dotProdBody aB bB) (var 0) (Syn.shift x)))
      (multiply (sum (weightedSqBody wB aB) (var 0) (Syn.shift x))
        (sum (weightedDivSqBody wB bB) (var 0) (Syn.shift x)))
  have hPQF : P.QF := ⟨trivial, ⟨trivial, trivial⟩⟩
  have at_m : Γ ⊢[PRAAx] P.subst (Syn.inst m) := by
    refine qfIndUpTo m hPQF ?_ ?_
    · simp only [P, Fm.subst_and, subst_rationalLE, RationalArithmetic.subst_multiply, subst_sum,
        subst_scalarZero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have hz1 : Γ ⊢[PRAAx] rationalLE scalarZero (sum (weightedSqBody wB aB) zero x) :=
        rationalLE_of_rationalEq_right
          (rationalEq_of_eq (sum_zero_eq_scalarZero (weightedSqBody wB aB) x).eqSymm)
          (reflexive scalarZero)
      have hz2 : Γ ⊢[PRAAx] rationalLE scalarZero (sum (weightedDivSqBody wB bB) zero x) :=
        rationalLE_of_rationalEq_right
          (rationalEq_of_eq (sum_zero_eq_scalarZero (weightedDivSqBody wB bB) x).eqSymm)
          (reflexive scalarZero)
      have hz3 : Γ ⊢[PRAAx] rationalLE
          (multiply (sum (dotProdBody aB bB) zero x) (sum (dotProdBody aB bB) zero x))
          (multiply (sum (weightedSqBody wB aB) zero x) (sum (weightedDivSqBody wB bB) zero x)) :=
        rationalLE_of_rationalEq
          (rationalEq_multiply_congr
            (rationalEq_of_eq (sum_zero_eq_scalarZero (dotProdBody aB bB) x).eqSymm)
            (rationalEq_of_eq (sum_zero_eq_scalarZero (dotProdBody aB bB) x).eqSymm))
          (rationalEq_multiply_congr
            (rationalEq_of_eq (sum_zero_eq_scalarZero (weightedSqBody wB aB) x).eqSymm)
            (rationalEq_of_eq (sum_zero_eq_scalarZero (weightedDivSqBody wB bB) x).eqSymm))
          (reflexive _)
      exact .andI hz1 (.andI hz2 hz3)
    · simp only [P, Fm.subst_and, subst_rationalLE, RationalArithmetic.subst_multiply, subst_sum,
        subst_scalarZero, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let m' := Syn.shift m
      let x' := Syn.shift x
      let Δ := lt k m' :: P :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k m' := Prf.hyp0
      have ih1 : Δ ⊢[PRAAx] rationalLE scalarZero (sum (weightedSqBody wB aB) k x') := Prf.hyp1.andE₁
      have ih2 : Δ ⊢[PRAAx] rationalLE scalarZero (sum (weightedDivSqBody wB bB) k x') :=
        Prf.hyp1.andE₂.andE₁
      have ih3 : Δ ⊢[PRAAx] rationalLE
          (multiply (sum (dotProdBody aB bB) k x') (sum (dotProdBody aB bB) k x'))
          (multiply (sum (weightedSqBody wB aB) k x') (sum (weightedDivSqBody wB bB) k x')) :=
        Prf.hyp1.andE₂.andE₂
      have hw_s : Γ.map Fm.shift ⊢[PRAAx] lt k m' ⟶ positive (inst2 wB k x') := by
        simpa only [k, m', x', Fm.shift, Fm.subst_imp, subst_lt, subst_positive, subst_inst2,
          Syn.subst_var, Syn.up_zero, subst_up_shift'] using hw.allOpen
      have hwk : Δ ⊢[PRAAx] positive (inst2 wB k x') := hw_s.wk.wk.impE hk
      let ak := inst2 aB k x'
      let bk := inst2 bB k x'
      let wk := inst2 wB k x'
      have e1 : Δ ⊢[PRAAx] sum (weightedSqBody wB aB) (succ k) x' ≐
          add (sum (weightedSqBody wB aB) k x') (multiply wk (multiply ak ak)) := by
        simpa only [inst2_weightedSqBody, RationalFiniteSum.term] using
          RationalFiniteSum.sum_succ (Γ := Δ) (weightedSqBody wB aB) k x'
      have e2 : Δ ⊢[PRAAx] sum (weightedDivSqBody wB bB) (succ k) x' ≐
          add (sum (weightedDivSqBody wB bB) k x') (divide (multiply bk bk) wk) := by
        simpa only [inst2_weightedDivSqBody, RationalFiniteSum.term] using
          RationalFiniteSum.sum_succ (Γ := Δ) (weightedDivSqBody wB bB) k x'
      have e3 : Δ ⊢[PRAAx] sum (dotProdBody aB bB) (succ k) x' ≐
          add (sum (dotProdBody aB bB) k x') (multiply ak bk) := by
        simpa only [inst2_dotProdBody, RationalFiniteSum.term] using
          RationalFiniteSum.sum_succ (Γ := Δ) (dotProdBody aB bB) k x'
      have hw0 : Δ ⊢[PRAAx] rationalLE scalarZero wk := positive_nonneg hwk
      have hwi0 : Δ ⊢[PRAAx] rationalLE scalarZero (reciprocal wk) :=
        positive_nonneg (positive_reciprocal hwk)
      have ht1 : Δ ⊢[PRAAx] rationalLE scalarZero (multiply wk (multiply ak ak)) :=
        product_nonneg' hw0 (sq_nonneg ak)
      have ht2 : Δ ⊢[PRAAx] rationalLE scalarZero (divide (multiply bk bk) wk) :=
        product_nonneg' (sq_nonneg bk) hwi0
      have hZeroAdd : Δ ⊢[PRAAx] rationalEq (add scalarZero scalarZero) scalarZero :=
        rationalEq_trans (rationalEq_of_eq (add_zero_left scalarZero)) (rationalEq_recode scalarZero)
      have g1 : Δ ⊢[PRAAx] rationalLE scalarZero (sum (weightedSqBody wB aB) (succ k) x') :=
        rationalLE_of_rationalEq hZeroAdd (rationalEq_of_eq e1.eqSymm)
          (rationalLE_add_nonneg ih1 ht1)
      have g2 : Δ ⊢[PRAAx] rationalLE scalarZero (sum (weightedDivSqBody wB bB) (succ k) x') :=
        rationalLE_of_rationalEq hZeroAdd (rationalEq_of_eq e2.eqSymm)
          (rationalLE_add_nonneg ih2 ht2)
      have hStep := cauchy_schwarz_step
        (sum (weightedSqBody wB aB) k x') (sum (weightedDivSqBody wB bB) k x')
        (sum (dotProdBody aB bB) k x') ak bk wk ih1 ih2 ih3 hwk
      have g3 : Δ ⊢[PRAAx] rationalLE
          (multiply (sum (dotProdBody aB bB) (succ k) x') (sum (dotProdBody aB bB) (succ k) x'))
          (multiply (sum (weightedSqBody wB aB) (succ k) x') (sum (weightedDivSqBody wB bB) (succ k) x')) :=
        rationalLE_of_rationalEq
          (rationalEq_multiply_congr (rationalEq_of_eq e3.eqSymm) (rationalEq_of_eq e3.eqSymm))
          (rationalEq_multiply_congr (rationalEq_of_eq e1.eqSymm) (rationalEq_of_eq e2.eqSymm))
          hStep
      exact .andI g1 (.andI g2 g3)
  simpa only [P, Fm.subst_and, subst_rationalLE, RationalArithmetic.subst_multiply, subst_sum,
    subst_scalarZero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using at_m

/-! ## Section 4: Quadratic Forms, Metric Cauchy–Schwarz, and Short-Vector Box Bound -/

/-- Inner product `uᵀ v = ∑_{k < m} u_k v_k` of two `m × 1` rational vectors. -/
def dotForm (u v m : PTm n) : PTm n :=
  cell (matMul (transpose u m one) v one m one) zero zero

/-- Bilinear form `uᵀ H v` for an `m × m` rational matrix `H` and `m × 1` vectors `u, v`. -/
def bilinearForm (H u v m : PTm n) : PTm n :=
  cell (matMul (matMul (transpose u m one) H one m m) v one m one) zero zero

/-- Quadratic form `uᵀ H u`. -/
def quadForm (H u m : PTm n) : PTm n := bilinearForm H u u m

/-- `m × 1` standard basis vector `e_i` with `(e_i)_{r,0} = [r = i]`. -/
def stdBasisVec (m i : PTm n) : PTm n :=
  table (condVal (isEq (var 0) (var 2)) scalarOne scalarZero) m one i

ipra_subst dotForm [subst_cell, subst_matMul, subst_transpose, subst_one']
ipra_subst bilinearForm [subst_cell, subst_matMul, subst_transpose, subst_one']
ipra_subst quadForm [subst_bilinearForm]
ipra_subst stdBasisVec [subst_table, subst_condVal, subst_isEq, subst_scalarOne, subst_scalarZero, subst_one']

theorem bilinearForm_congr_matEq {H₁ H₂ u v m : PTm n}
    (h : Γ ⊢[PRAAx] matEq H₁ H₂ m m) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H₁ u v m) (bilinearForm H₂ u v m) := by
  have hM := matMul_congr_left v one m one
    (matMul_congr_right (transpose u m one) one m m h)
  exact matEq_at hM zero_lt_one zero_lt_one

theorem stdBasisVec_at (m i r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] cell (stdBasisVec m i) r zero ≐ condVal (isEq r i) scalarOne scalarZero := by
  refine (table_lookup _ m one i r zero hr zero_lt_one).eqTrans ?_
  simp only [inst3, subst_condVal, subst_isEq, subst_scalarOne, subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact .eqRefl _

private theorem dotForm_congr_vec {u₁ u₂ v₁ v₂ m : PTm n}
    (hu : Γ ⊢[PRAAx] matEq u₁ u₂ m one) (hv : Γ ⊢[PRAAx] matEq v₁ v₂ m one) :
    Γ ⊢[PRAAx] rationalEq (dotForm u₁ v₁ m) (dotForm u₂ v₂ m) :=
  matEq_at (matEq_trans (matMul_congr_left v₁ one m one (transpose_congr_matEq hu))
    (matMul_congr_right (transpose u₂ m one) one m one hv)) zero_lt_one zero_lt_one

private def vecPairDotBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (var 0) zero) (cell (sndT (var 1)) (var 0) zero)

private theorem vecPairDot_eq_dotForm (u v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (sum vecPairDotBody m (pairT u v)) (dotForm u v m) := by
  have hSum : Γ ⊢[PRAAx] _ := embed_sum vecPairDotBody m (pairT u v)
  have hMat : Γ ⊢[PRAAx] _ :=
    matMul_cell_embedding (transpose u m one) v one m one zero zero zero_lt_one zero_lt_one
  have hBody : Γ ⊢[PRAAx]
      GaussianRationalFiniteSum.termsEqual (embedBody vecPairDotBody) scalarBody m
        (pairT u v) (scalarData (matrix (transpose u m one) one m) (matrix v m one) zero zero) := by
    refine .allI (.impI ?_)
    let u₁ := Syn.shift u
    let v₁ := Syn.shift v
    let m₁ := Syn.shift m
    let k : PTm (n + 1) := var 0
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
    have hZ : Δ ⊢[PRAAx] lt (zero : PTm (n + 1)) one := zero_lt_one
    have huL := (matrix_lookup (transpose u₁ m₁ one) one m₁ zero k hZ hk).eqTrans
      (embed_congr (transpose_lookup u₁ m₁ one zero k hZ hk))
    have hvL := matrix_lookup v₁ m₁ one k zero hk hZ
    have hL : Δ ⊢[PRAAx] inst2 (embedBody vecPairDotBody) k (pairT u₁ v₁) ≐
        qmul (embed (cell u₁ k zero)) (embed (cell v₁ k zero)) := by
      simp only [embedBody, vecPairDotBody, inst2, subst_embed, RationalArithmetic.subst_multiply,
        subst_cell, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (embed_congr (multiply_congr
        (cell_congr (fst_pair u₁ v₁) (.eqRefl k) (.eqRefl zero))
        (cell_congr (snd_pair u₁ v₁) (.eqRefl k) (.eqRefl zero)))).eqTrans
        (embed_multiply (cell u₁ k zero) (cell v₁ k zero))
    have hR := scalar_body_at (Γ := Δ)
      (matrix (transpose u₁ m₁ one) one m₁) (matrix v₁ m₁ one) zero zero k
    simpa only [Δ, u₁, v₁, m₁, k, Syn.shift, subst_pairT, subst_scalarData, subst_matrix,
      subst_transpose, subst_one', PTm.subst_zero] using
      hL.eqTrans ((qmul_congr huL.eqSymm hvL.eqSymm).eqTrans hR.eqSymm)
  exact (embed_eq_iff _ _).iffMp
    ((hSum.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ hBody)).eqTrans hMat.eqSymm)

theorem dotForm_stdBasisVec_right (v m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (dotForm v (stdBasisVec m i) m) (cell v i zero) := by
  have hEmbed : Γ ⊢[PRAAx] embed (dotForm v (stdBasisVec m i) m) ≐ embed (cell v i zero) := by
    have hm : Γ ⊢[PRAAx] _ := matMul_cell_embedding (transpose v m one) (stdBasisVec m i) one m one zero zero
      zero_lt_one zero_lt_one
    have hHit : Γ ⊢[PRAAx]
        inst2 scalarBody i (scalarData (matrix (transpose v m one) one m)
          (matrix (stdBasisVec m i) m one) zero zero) ≐ embed (cell v i zero) := by
      have hb := scalar_body_at (Γ := Γ) (matrix (transpose v m one) one m)
        (matrix (stdBasisVec m i) m one) zero zero i
      have hv := (matrix_lookup (transpose v m one) one m zero i zero_lt_one hi).eqTrans
        (embed_congr (transpose_lookup v m one zero i zero_lt_one hi))
      have he := (matrix_lookup (stdBasisVec m i) m one i zero hi zero_lt_one).eqTrans
        ((embed_congr ((stdBasisVec_at m i i hi).eqTrans (condVal_one (isEq_of_eq (.eqRefl i))))).eqTrans
          embed_one)
      exact hb.eqTrans ((qmul_congr hv he).eqTrans (qmul_one_right _ (embed_canonical _)))
    have hZero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
        inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix (transpose v m one) one m)
          (matrix (stdBasisVec m i) m one) zero zero)) ≐ qzero) := by
      refine .allI (.impI (.impI ?_))
      let k : PTm (n + 1) := var 0
      let m₁ := Syn.shift m
      let i₁ := Syn.shift i
      let v₁ := Syn.shift v
      let Δ := neg (k ≐ i₁) :: lt k m₁ :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp1
      have he := (matrix_lookup (stdBasisVec m₁ i₁) m₁ one k zero hk zero_lt_one).eqTrans
        ((embed_congr ((stdBasisVec_at m₁ i₁ k hk).eqTrans (condVal_zero (isEq_of_ne Prf.hyp0)))).eqTrans
          embed_zero)
      have hb := scalar_body_at (Γ := Δ) (matrix (transpose v₁ m₁ one) one m₁)
        (matrix (stdBasisVec m₁ i₁) m₁ one) zero zero k
      simpa only [Δ, k, m₁, i₁, v₁, Syn.shift, subst_scalarData, subst_matrix, subst_transpose,
        subst_stdBasisVec, subst_one', PTm.subst_zero] using
        hb.eqTrans ((qmul_congr (.eqRefl _) he).eqTrans (qmul_zero_right _))
    exact hm.eqTrans (qsum_single_term scalarBody m i _ (embed (cell v i zero)) hi
      (embed_canonical _) hHit hZero)
  exact (embed_eq_iff _ _).iffMp hEmbed

theorem bilinearForm_stdBasisVec (H m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H (stdBasisVec m i) (stdBasisVec m j) m) (cell H i j) := by
  let ei := stdBasisVec m i
  let ej := stdBasisVec m j
  have hRowCol : Γ ⊢[PRAAx] rationalEq (cell (matMul (transpose ei m one) H one m m) zero j)
      (cell H i j) := by
    have hEmbed : Γ ⊢[PRAAx]
        embed (cell (matMul (transpose ei m one) H one m m) zero j) ≐ embed (cell H i j) := by
      have hm : Γ ⊢[PRAAx] _ := matMul_cell_embedding (transpose ei m one) H one m m zero j zero_lt_one hj
      have hHit : Γ ⊢[PRAAx] inst2 scalarBody i
          (scalarData (matrix (transpose ei m one) one m) (matrix H m m) zero j) ≐
          embed (cell H i j) := by
        have hb := scalar_body_at (Γ := Γ) (matrix (transpose ei m one) one m) (matrix H m m) zero j i
        have hei := (matrix_lookup (transpose ei m one) one m zero i zero_lt_one hi).eqTrans
          ((embed_congr ((transpose_lookup ei m one zero i zero_lt_one hi).eqTrans
            ((stdBasisVec_at m i i hi).eqTrans (condVal_one (isEq_of_eq (.eqRefl i)))))).eqTrans embed_one)
        have hH := matrix_lookup H m m i j hi hj
        exact hb.eqTrans ((qmul_congr hei hH).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right _ (embed_canonical _))))
      have hZero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
          inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix (transpose ei m one) one m)
            (matrix H m m) zero j)) ≐ qzero) := by
        refine .allI (.impI (.impI ?_))
        let k : PTm (n + 1) := var 0
        let m₁ := Syn.shift m
        let i₁ := Syn.shift i
        let j₁ := Syn.shift j
        let H₁ := Syn.shift H
        let Δ := neg (k ≐ i₁) :: lt k m₁ :: Γ.map Fm.shift
        have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp1
        have he := (matrix_lookup (transpose (stdBasisVec m₁ i₁) m₁ one) one m₁ zero k zero_lt_one hk).eqTrans
          ((embed_congr ((transpose_lookup (stdBasisVec m₁ i₁) m₁ one zero k zero_lt_one hk).eqTrans
            ((stdBasisVec_at m₁ i₁ k hk).eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))))).eqTrans embed_zero)
        have hb := scalar_body_at (Γ := Δ) (matrix (transpose (stdBasisVec m₁ i₁) m₁ one) one m₁)
          (matrix H₁ m₁ m₁) zero j₁ k
        simpa only [Δ, ei, k, m₁, i₁, j₁, H₁, Syn.shift, subst_scalarData, subst_matrix,
          subst_transpose, subst_stdBasisVec, subst_one', PTm.subst_zero] using
          hb.eqTrans ((qmul_congr he (.eqRefl _)).eqTrans (qmul_zero_left _))
      exact hm.eqTrans (qsum_single_term scalarBody m i _ (embed (cell H i j)) hi
        (embed_canonical _) hHit hZero)
    exact (embed_eq_iff _ _).iffMp hEmbed
  have hSecond : Γ ⊢[PRAAx] rationalEq (bilinearForm H ei ej m)
      (cell (matMul (transpose ei m one) H one m m) zero j) := by
    have hEmbed : Γ ⊢[PRAAx] embed (bilinearForm H ei ej m) ≐
        embed (cell (matMul (transpose ei m one) H one m m) zero j) := by
      have hm : Γ ⊢[PRAAx] _ := matMul_cell_embedding (matMul (transpose ei m one) H one m m) ej one m one zero zero
        zero_lt_one zero_lt_one
      let M := matMul (transpose ei m one) H one m m
      have hHit : Γ ⊢[PRAAx] inst2 scalarBody j
          (scalarData (matrix M one m) (matrix ej m one) zero zero) ≐ embed (cell M zero j) := by
        have hb := scalar_body_at (Γ := Γ) (matrix M one m) (matrix ej m one) zero zero j
        have hM := matrix_lookup M one m zero j zero_lt_one hj
        have hej := (matrix_lookup ej m one j zero hj zero_lt_one).eqTrans
          ((embed_congr ((stdBasisVec_at m j j hj).eqTrans (condVal_one (isEq_of_eq (.eqRefl j))))).eqTrans
            embed_one)
        exact hb.eqTrans ((qmul_congr hM hej).eqTrans (qmul_one_right _ (embed_canonical _)))
      have hZero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
          inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix M one m) (matrix ej m one) zero zero)) ≐ qzero) := by
        refine .allI (.impI (.impI ?_))
        let k : PTm (n + 1) := var 0
        let m₁ := Syn.shift m
        let j₁ := Syn.shift j
        let M₁ := Syn.shift M
        let Δ := neg (k ≐ j₁) :: lt k m₁ :: Γ.map Fm.shift
        have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp1
        have hej := (matrix_lookup (stdBasisVec m₁ j₁) m₁ one k zero hk zero_lt_one).eqTrans
          ((embed_congr ((stdBasisVec_at m₁ j₁ k hk).eqTrans (condVal_zero (isEq_of_ne Prf.hyp0)))).eqTrans
            embed_zero)
        have hb := scalar_body_at (Γ := Δ) (matrix M₁ one m₁) (matrix (stdBasisVec m₁ j₁) m₁ one)
          zero zero k
        simpa only [Δ, M₁, M, ej, k, m₁, j₁, Syn.shift, subst_scalarData, subst_matrix,
          subst_stdBasisVec, subst_one', PTm.subst_zero] using
          hb.eqTrans ((qmul_congr (.eqRefl _) hej).eqTrans (qmul_zero_right _))
      exact hm.eqTrans (qsum_single_term scalarBody m j _ (embed (cell M zero j)) hj
        (embed_canonical _) hHit hZero)
    exact (embed_eq_iff _ _).iffMp hEmbed
  exact rationalEq_trans hSecond hRowCol

private theorem bilinearForm_cholesky_dot (H L D u v m : PTm n)
    (hFac : Γ ⊢[PRAAx] matEq H (matMul (matMul (transpose L m m) D m m m) L m m m) m m) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H u v m)
      (dotForm (matMul L u m m one) (matMul D (matMul L v m m one) m m one) m) := by
  let Lu := matMul L u m m one
  let Lv := matMul L v m m one
  have h1 := bilinearForm_congr_matEq (u := u) (v := v) hFac
  have h2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose u m one) (matMul (matMul (transpose L m m) D m m m) L m m m) one m m) v one m one)
      (matMul (transpose Lu m one) (matMul D Lv m m one) one m one) one one := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_congr_left v one m one
      (matEq_symm (matMul_assoc (transpose u m one) (matMul (transpose L m m) D m m m) L one m m m))
    have a2 : Γ ⊢[PRAAx] _ := matMul_congr_left v one m one
      (matMul_congr_left L one m m
        (matEq_symm (matMul_assoc (transpose u m one) (transpose L m m) D one m m m)))
    have a3 : Γ ⊢[PRAAx] _ := matMul_congr_left v one m one
      (matMul_congr_left L one m m
        (matMul_congr_left D one m m (matEq_symm (transpose_matMul L u m m one))))
    have a4 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul (transpose Lu m one) D one m m) L v one m m one
    have a5 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose Lu m one) D Lv one m m one
    exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 (matEq_trans a4 a5)))
  exact rationalEq_trans h1 (matEq_at h2 zero_lt_one zero_lt_one)

private theorem dual_dot_invariant (L u v m : PTm n) (hLnz : Γ ⊢[PRAAx] nonzero (determinant L m)) :
    Γ ⊢[PRAAx] rationalEq
      (dotForm (matMul L u m m one) (matMul (transpose (ratInv L m) m m) v m m one) m)
      (dotForm u v m) := by
  let Lu := matMul L u m m one
  let Linv := ratInv L m
  let LinvT := transpose Linv m m
  let v2 := matMul LinvT v m m one
  have hMat : Γ ⊢[PRAAx] matEq (matMul (transpose Lu m one) v2 one m one)
      (matMul (transpose u m one) v one m one) one one := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left v2 one m one (transpose_matMul L u m m one)
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose u m one) (transpose L m m) v2 one m m one
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose u m one) one m one
      (matEq_symm (matMul_assoc (transpose L m m) LinvT v m m m one))
    have p4 : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (transpose_matMul Linv L m m m))
      (matEq_trans (transpose_congr_matEq (ratInv_mul_left L m hLnz)) (transpose_identityMat m))
    have p5 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose u m one) one m one
      (matEq_trans (matMul_congr_left v m m one p4) (matMul_id_left v m one))
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p5))
  exact matEq_at hMat zero_lt_one zero_lt_one

-- Coordinate term helpers on `(k, pairT (pairT u v) W)`:
private def vecLeftBody : PTm 2 := cell (fstT (fstT (var 1))) (var 0) zero
private def vecRightBody : PTm 2 := cell (sndT (fstT (var 1))) (var 0) zero
private def weightSeqBody : PTm 2 := entry (sndT (var 1)) (var 0)
private def weightedVecRightBody : PTm 2 := multiply weightSeqBody vecRightBody

@[simp] private theorem inst2_vecLeftBody (u v W k : PTm n) :
    inst2 vecLeftBody k (pairT (pairT u v) W) = cell (fstT (fstT (pairT (pairT u v) W))) k zero := by
  simp [vecLeftBody, inst2, subst_cell, subst_fstT, PTm.subst_zero]

private theorem vecLeftBody_at (u v W k : PTm n) :
    Γ ⊢[PRAAx] inst2 vecLeftBody k (pairT (pairT u v) W) ≐ cell u k zero := by
  rw [inst2_vecLeftBody]
  exact cell_congr ((congrFst (fst_pair (pairT u v) W)).eqTrans (fst_pair u v))
    (.eqRefl k) (.eqRefl zero)

private theorem vecRightBody_at (u v W k : PTm n) :
    Γ ⊢[PRAAx] inst2 vecRightBody k (pairT (pairT u v) W) ≐ cell v k zero := by
  simp only [vecRightBody, inst2, subst_cell, subst_sndT, subst_fstT, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact cell_congr ((congrSnd (fst_pair (pairT u v) W)).eqTrans (snd_pair u v))
    (.eqRefl k) (.eqRefl zero)

private theorem weightSeqBody_at (u v W k : PTm n) :
    Γ ⊢[PRAAx] inst2 weightSeqBody k (pairT (pairT u v) W) ≐ entry W k := by
  simp only [weightSeqBody, inst2, subst_entry, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Foundations.SequenceComposition.entry_congr (snd_pair (pairT u v) W) (.eqRefl k)

private theorem positive_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b)
    (ha : Γ ⊢[PRAAx] positive a) : Γ ⊢[PRAAx] positive b := by
  ipra_eqSubsts (positive (var 0) : Fm PTm 1) with [h] from ha using [subst_positive]

private theorem positive_weightSeqBody (H u v m : PTm n) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    let W := weightList pivotWeight m (pairT H m)
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      positive (inst2 weightSeqBody (var 0) (Syn.shift (pairT (pairT u v) W)))) := by
  intro W
  refine .allI (.impI ?_)
  let H₁ := Syn.shift H
  let m₁ := Syn.shift m
  let u₁ := Syn.shift u
  let v₁ := Syn.shift v
  let W₁ := weightList pivotWeight m₁ (pairT H₁ m₁)
  let k : PTm (n + 1) := var 0
  let Δ := lt k m₁ :: Γ.map Fm.shift
  have hPos₁ : Δ ⊢[PRAAx] positivePivots H₁ m₁ := by
    simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_positivePivots]
      using hPos.shift.wk
  have hkPW := positive_pivot_weight_at H₁ m₁ k hPos₁ Prf.hyp0
  have hW : Δ ⊢[PRAAx] entry W₁ k ≐ natCode (inst2 pivotWeight k (pairT H₁ m₁)) :=
    weight_read pivotWeight m₁ (pairT H₁ m₁) k Prf.hyp0
  have hPosNC : Δ ⊢[PRAAx] positive (natCode (inst2 pivotWeight k (pairT H₁ m₁))) := by
    have hr := natCode_represents (Γ := Δ) (inst2 pivotWeight k (pairT H₁ m₁))
    let num := numeratorOf (natCode (inst2 pivotWeight k (pairT H₁ m₁)))
    let d := denominatorOf (natCode (inst2 pivotWeight k (pairT H₁ m₁)))
    have he := ZT.toZ_eq hr
    have hNat : Δ ⊢[PRAAx] num.pos ≐ num.neg + inst2 pivotWeight k (pairT H₁ m₁) * d := by
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at he
      simp only [ZT.toZ] at he
      apply deriveNat
      ipra_simps
      linear_combination -he
    have hP1 : Δ ⊢[PRAAx] le one (inst2 pivotWeight k (pairT H₁ m₁) * d) :=
      positive_product hkPW (denominator_positive _)
    ipra_le sl hP1 with natEq hNat
  have hEqP : Δ ⊢[PRAAx]
      inst2 weightSeqBody k (Syn.shift (pairT (pairT u v) W)) ≐
        natCode (inst2 pivotWeight k (pairT H₁ m₁)) := by
    have hsP : Syn.shift (pairT (pairT u v) W) = pairT (pairT u₁ v₁) W₁ := by
      simp only [W, W₁, H₁, m₁, u₁, v₁, Syn.shift, subst_pairT, subst_weightList]
    rw [hsP]
    exact (weightSeqBody_at u₁ v₁ W₁ k).eqTrans hW
  exact positive_congr hEqP.eqSymm hPosNC

private theorem diag_dotForm_eq_weighted_sum (u v W m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (dotForm u (matMul (diagMat m W) v m m one) m)
      (sum (dotProdBody vecLeftBody weightedVecRightBody) m (pairT (pairT u v) W)) := by
  have hSum : Γ ⊢[PRAAx] _ := vecPairDot_eq_dotForm u (matMul (diagMat m W) v m m one) m
  have hExt : Γ ⊢[PRAAx] termwiseEq vecPairDotBody (dotProdBody vecLeftBody weightedVecRightBody)
      m (pairT u (matMul (diagMat m W) v m m one)) (pairT (pairT u v) W) := by
    refine .allI (.impI ?_)
    let u₁ := Syn.shift u
    let v₁ := Syn.shift v
    let W₁ := Syn.shift W
    let m₁ := Syn.shift m
    let k : PTm (n + 1) := var 0
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
    have hL : Δ ⊢[PRAAx]
        term vecPairDotBody k (Syn.shift (pairT u (matMul (diagMat m W) v m m one))) ≐
          multiply (cell u₁ k zero) (cell (matMul (diagMat m₁ W₁) v₁ m₁ m₁ one) k zero) := by
      have hs : Syn.shift (pairT u (matMul (diagMat m W) v m m one)) =
          pairT u₁ (matMul (diagMat m₁ W₁) v₁ m₁ m₁ one) := by
        simp only [u₁, v₁, W₁, m₁, Syn.shift, subst_pairT, subst_matMul, subst_diagMat, subst_one']
      rw [hs]
      simp only [RationalFiniteSum.term, vecPairDotBody, inst2, RationalArithmetic.subst_multiply,
        subst_cell, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact multiply_congr (cell_congr (fst_pair _ _) (.eqRefl k) (.eqRefl zero))
        (cell_congr (snd_pair _ _) (.eqRefl k) (.eqRefl zero))
    have hDiag := matMul_diag_left (Γ := Δ) W₁ v₁ m₁ one k zero hk zero_lt_one
    have hR : Δ ⊢[PRAAx]
        term (dotProdBody vecLeftBody weightedVecRightBody) k (Syn.shift (pairT (pairT u v) W)) ≐
          multiply (cell u₁ k zero) (multiply (entry W₁ k) (cell v₁ k zero)) := by
      have hs : Syn.shift (pairT (pairT u v) W) = pairT (pairT u₁ v₁) W₁ := by
        simp only [u₁, v₁, W₁, Syn.shift, subst_pairT]
      rw [hs, RationalFiniteSum.term, inst2_dotProdBody]
      simp only [weightedVecRightBody, inst2, RationalArithmetic.subst_multiply]
      exact multiply_congr (vecLeftBody_at u₁ v₁ W₁ k)
        (multiply_congr (weightSeqBody_at u₁ v₁ W₁ k) (vecRightBody_at u₁ v₁ W₁ k))
    exact rationalEq_trans (rationalEq_of_eq hL)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hDiag)
        (rationalEq_of_eq hR.eqSymm))
  exact rationalEq_trans (rationalEq_symm hSum) (rationalEq_of_eq (sum_ext _ _ _ _ _ hExt))

private theorem diag_quadForm_eq_weightedSq (u v W m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (dotForm u (matMul (diagMat m W) u m m one) m)
      (sum (weightedSqBody weightSeqBody vecLeftBody) m (pairT (pairT u v) W)) := by
  have h1 : Γ ⊢[PRAAx] _ := diag_dotForm_eq_weighted_sum u u W m
  have hExt : Γ ⊢[PRAAx] termwiseEq (dotProdBody vecLeftBody weightedVecRightBody)
      (weightedSqBody weightSeqBody vecLeftBody) m (pairT (pairT u u) W) (pairT (pairT u v) W) := by
    refine .allI (.impI ?_)
    let u₁ := Syn.shift u
    let v₁ := Syn.shift v
    let W₁ := Syn.shift W
    let k : PTm (n + 1) := var 0
    let Δ := lt k (Syn.shift m) :: Γ.map Fm.shift
    have hs1 : Syn.shift (pairT (pairT u u) W) = pairT (pairT u₁ u₁) W₁ := by
      simp only [u₁, W₁, Syn.shift, subst_pairT]
    have hs2 : Syn.shift (pairT (pairT u v) W) = pairT (pairT u₁ v₁) W₁ := by
      simp only [u₁, v₁, W₁, Syn.shift, subst_pairT]
    have hL : Δ ⊢[PRAAx]
        term (dotProdBody vecLeftBody weightedVecRightBody) k (pairT (pairT u₁ u₁) W₁) ≐
          multiply (cell u₁ k zero) (multiply (entry W₁ k) (cell u₁ k zero)) := by
      rw [RationalFiniteSum.term, inst2_dotProdBody]
      simp only [weightedVecRightBody, inst2, RationalArithmetic.subst_multiply]
      exact multiply_congr (vecLeftBody_at u₁ u₁ W₁ k)
        (multiply_congr (weightSeqBody_at u₁ u₁ W₁ k) (vecRightBody_at u₁ u₁ W₁ k))
    have hR : Δ ⊢[PRAAx]
        term (weightedSqBody weightSeqBody vecLeftBody) k (pairT (pairT u₁ v₁) W₁) ≐
          multiply (entry W₁ k) (multiply (cell u₁ k zero) (cell u₁ k zero)) := by
      simp only [RationalFiniteSum.term, inst2_weightedSqBody]
      exact multiply_congr (weightSeqBody_at u₁ v₁ W₁ k)
        (multiply_congr (vecLeftBody_at u₁ v₁ W₁ k) (vecLeftBody_at u₁ v₁ W₁ k))
    have hComm : Δ ⊢[PRAAx]
        multiply (cell u₁ k zero) (multiply (entry W₁ k) (cell u₁ k zero)) ≐
          multiply (entry W₁ k) (multiply (cell u₁ k zero) (cell u₁ k zero)) :=
      (multiply_associative _ _ _).eqSymm.eqTrans
        ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))
    rw [hs1, hs2]
    exact rationalEq_of_eq ((hL.eqTrans hComm).eqTrans hR.eqSymm)
  exact rationalEq_trans h1 (rationalEq_of_eq (sum_ext _ _ _ _ _ hExt))

private theorem weighted_div_sq_cancel {a w : PTm n} (hwNZ : Γ ⊢[PRAAx] nonzero w) :
    Γ ⊢[PRAAx] rationalEq (multiply a (multiply w a))
      (divide (multiply (multiply w a) (multiply w a)) w) := by
  have c1 : Γ ⊢[PRAAx] multiply (multiply w a) (multiply w a) ≐
      multiply (multiply a (multiply w a)) w := by
    have rep1 : Γ ⊢[PRAAx] _ := represents_multiply (multiply w a) (multiply w a) _ _ _ _
      (represents_multiply w a _ _ _ _ (represents_self w) (represents_self a))
      (represents_multiply w a _ _ _ _ (represents_self w) (represents_self a))
    have rep2 : Γ ⊢[PRAAx] _ := represents_multiply (multiply a (multiply w a)) w _ _ _ _
      (represents_multiply a (multiply w a) _ _ _ _
        (represents_self a) (represents_multiply w a _ _ _ _ (represents_self w) (represents_self a)))
      (represents_self w)
    refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _) rep1 rep2
      (by ipra_pos with [denominator_positive w, denominator_positive a])
      (by ipra_pos with [denominator_positive w, denominator_positive a]) ?_
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring
  have c2 : Γ ⊢[PRAAx] divide (multiply (multiply w a) (multiply w a)) w ≐
      recode (multiply a (multiply w a)) :=
    (RationalDivision.divide_congr c1 (.eqRefl w)).eqTrans
      ((divide_multiply_right (multiply a (multiply w a)) w w).eqTrans
        ((multiply_congr (.eqRefl _) (divide_self w hwNZ)).eqTrans (multiply_one_right _)))
  exact rationalEq_trans (rationalEq_symm (rationalEq_recode _)) (rationalEq_of_eq c2.eqSymm)

private theorem diag_quadForm_eq_weightedDivSq (u v W m : PTm n)
    (hw : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      positive (inst2 weightSeqBody (var 0) (Syn.shift (pairT (pairT u v) W))))) :
    Γ ⊢[PRAAx] rationalEq (dotForm v (matMul (diagMat m W) v m m one) m)
      (sum (weightedDivSqBody weightSeqBody weightedVecRightBody) m (pairT (pairT u v) W)) := by
  have h1 : Γ ⊢[PRAAx] _ := diag_dotForm_eq_weighted_sum v v W m
  have hExt : Γ ⊢[PRAAx] termwiseEq (dotProdBody vecLeftBody weightedVecRightBody)
      (weightedDivSqBody weightSeqBody weightedVecRightBody) m
      (pairT (pairT v v) W) (pairT (pairT u v) W) := by
    refine .allI (.impI ?_)
    let u₁ := Syn.shift u
    let v₁ := Syn.shift v
    let W₁ := Syn.shift W
    let m₁ := Syn.shift m
    let k : PTm (n + 1) := var 0
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hs1 : Syn.shift (pairT (pairT v v) W) = pairT (pairT v₁ v₁) W₁ := by
      simp only [v₁, W₁, Syn.shift, subst_pairT]
    have hs2 : Syn.shift (pairT (pairT u v) W) = pairT (pairT u₁ v₁) W₁ := by
      simp only [u₁, v₁, W₁, Syn.shift, subst_pairT]
    have hw_s : Γ.map Fm.shift ⊢[PRAAx] lt k m₁ ⟶
        positive (inst2 weightSeqBody k (pairT (pairT u₁ v₁) W₁)) := by
      simpa only [k, m₁, u₁, v₁, W₁, Syn.shift, Fm.subst_imp, subst_lt, subst_positive,
        subst_inst2, subst_pairT, Syn.subst_var, Syn.up_zero, subst_up_shift'] using hw.allOpen
    have hwkP := hw_s.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt k m₁)
    have hwkE : Δ ⊢[PRAAx] positive (entry W₁ k) :=
      positive_congr (weightSeqBody_at u₁ v₁ W₁ k) hwkP
    have hwkNZ := positive_nonzero hwkE
    have hL : Δ ⊢[PRAAx]
        term (dotProdBody vecLeftBody weightedVecRightBody) k (pairT (pairT v₁ v₁) W₁) ≐
          multiply (cell v₁ k zero) (multiply (entry W₁ k) (cell v₁ k zero)) := by
      rw [RationalFiniteSum.term, inst2_dotProdBody]
      simp only [weightedVecRightBody, inst2, RationalArithmetic.subst_multiply]
      exact multiply_congr (vecLeftBody_at v₁ v₁ W₁ k)
        (multiply_congr (weightSeqBody_at v₁ v₁ W₁ k) (vecRightBody_at v₁ v₁ W₁ k))
    have hR : Δ ⊢[PRAAx]
        term (weightedDivSqBody weightSeqBody weightedVecRightBody) k (pairT (pairT u₁ v₁) W₁) ≐
          divide (multiply (multiply (entry W₁ k) (cell v₁ k zero))
            (multiply (entry W₁ k) (cell v₁ k zero))) (entry W₁ k) := by
      rw [RationalFiniteSum.term, inst2_weightedDivSqBody]
      simp only [weightedVecRightBody, inst2, RationalArithmetic.subst_multiply]
      have wEq := weightSeqBody_at (Γ := Δ) u₁ v₁ W₁ k
      have vEq := vecRightBody_at (Γ := Δ) u₁ v₁ W₁ k
      exact RationalDivision.divide_congr (multiply_congr (multiply_congr wEq vEq) (multiply_congr wEq vEq)) wEq
    rw [hs1, hs2]
    exact rationalEq_trans (rationalEq_of_eq hL)
      (rationalEq_trans (weighted_div_sq_cancel hwkNZ) (rationalEq_of_eq hR.eqSymm))
  exact rationalEq_trans h1 (rationalEq_of_eq (sum_ext _ _ _ _ _ hExt))

private theorem bilinearForm_eq_diag_dot (H u v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    let L := scaledFactor H m
    let W := weightList pivotWeight m (pairT H m)
    Γ ⊢[PRAAx] rationalEq (bilinearForm H u v m)
      (dotForm (matMul L u m m one) (matMul (diagMat m W) (matMul L v m m one) m m one) m) := by
  intro L W
  have h1 : Γ ⊢[PRAAx] _ := bilinearForm_cholesky_dot H L (metric pivotWeight m (pairT H m)) u v m
    (pd_factor_matEq H m hSym hPos)
  have h2 : Γ ⊢[PRAAx] _ := dotForm_congr_vec (matEq_refl (matMul L u m m one) m one)
    (matMul_congr_left (matMul L v m m one) m m one (metric_eq_diagMat pivotWeight m (pairT H m)))
  exact rationalEq_trans h1 h2

/-- **Metric Cauchy–Schwarz inequality and quadratic form nonnegativity**:
for `symmetric H m` and `positivePivots H m`, `0 ≤ uᵀ H u`, `0 ≤ vᵀ H v`, and `(uᵀ H v)² ≤ (uᵀ H u)(vᵀ H v)`. -/
theorem metric_cauchy_schwarz (H u v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx]
      rationalLE scalarZero (quadForm H u m) ⋏
      rationalLE scalarZero (quadForm H v m) ⋏
      rationalLE (multiply (bilinearForm H u v m) (bilinearForm H u v m))
        (multiply (quadForm H u m) (quadForm H v m)) := by
  let L := scaledFactor H m
  let W := weightList pivotWeight m (pairT H m)
  let u' := matMul L u m m one
  let v' := matMul L v m m one
  let P := pairT (pairT u' v') W
  have hwP := positive_weightSeqBody H u' v' m hPos
  have hCS := rational_weighted_cauchy_schwarz vecLeftBody weightedVecRightBody weightSeqBody m P hwP
  have eUV : Γ ⊢[PRAAx]
      rationalEq (sum (dotProdBody vecLeftBody weightedVecRightBody) m P) (bilinearForm H u v m) :=
    rationalEq_trans (rationalEq_symm (diag_dotForm_eq_weighted_sum u' v' W m))
      (rationalEq_symm (bilinearForm_eq_diag_dot H u v m hSym hPos))
  have eUU : Γ ⊢[PRAAx]
      rationalEq (sum (weightedSqBody weightSeqBody vecLeftBody) m P) (quadForm H u m) :=
    rationalEq_trans (rationalEq_symm (diag_quadForm_eq_weightedSq u' v' W m))
      (rationalEq_symm (bilinearForm_eq_diag_dot H u u m hSym hPos))
  have eVV : Γ ⊢[PRAAx]
      rationalEq (sum (weightedDivSqBody weightSeqBody weightedVecRightBody) m P) (quadForm H v m) :=
    rationalEq_trans (rationalEq_symm (diag_quadForm_eq_weightedDivSq u' v' W m hwP))
      (rationalEq_symm (bilinearForm_eq_diag_dot H v v m hSym hPos))
  refine .andI
    (rationalLE_of_rationalEq_right eUU hCS.andE₁)
    (.andI
      (rationalLE_of_rationalEq_right eVV hCS.andE₂.andE₁)
      (rationalLE_of_rationalEq (rationalEq_multiply_congr eUV eUV) (rationalEq_multiply_congr eUU eVV)
        hCS.andE₂.andE₂))

theorem quadForm_nonneg (H u m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (quadForm H u m) :=
  (metric_cauchy_schwarz H u u m hSym hPos).andE₁

private theorem inv_bilinearForm_eq_diag_dot (H v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    let L := scaledFactor H m
    let Linv := ratInv L m
    let D := metric pivotWeight m (pairT H m)
    let Dinv := diagInvMat D m
    let v'' := matMul (transpose Linv m m) v m m one
    Γ ⊢[PRAAx] rationalEq (quadForm (ratInv H m) v m) (dotForm v'' (matMul Dinv v'' m m one) m) := by
  intro L Linv D Dinv v''
  have hInvFac := pd_inv_factor_matEq H m hSym hPos
  have h1 := bilinearForm_congr_matEq (u := v) (v := v) hInvFac
  have h2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose v m one) (matMul (matMul Linv Dinv m m m) (transpose Linv m m) m m m) one m m) v one m one)
      (matMul (transpose v'' m one) (matMul Dinv v'' m m one) one m one) one one := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_congr_left v one m one
      (matEq_symm (matMul_assoc (transpose v m one) (matMul Linv Dinv m m m) (transpose Linv m m) one m m m))
    have a2 : Γ ⊢[PRAAx] _ := matMul_congr_left v one m one
      (matMul_congr_left (transpose Linv m m) one m m
        (matEq_symm (matMul_assoc (transpose v m one) Linv Dinv one m m m)))
    have hTLinv : Γ ⊢[PRAAx] matEq (transpose v'' m one) (matMul (transpose v m one) Linv one m m) one m :=
      matEq_trans (transpose_matMul (transpose Linv m m) v m m one)
        (matMul_congr_right (transpose v m one) one m m (transpose_transpose Linv m m))
    have a3 : Γ ⊢[PRAAx] _ := matMul_congr_left v one m one
      (matMul_congr_left (transpose Linv m m) one m m (matMul_congr_left Dinv one m m (matEq_symm hTLinv)))
    have a4 : Γ ⊢[PRAAx] _ :=
      matMul_assoc (matMul (transpose v'' m one) Dinv one m m) (transpose Linv m m) v one m m one
    have a5 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose v'' m one) Dinv v'' one m m one
    exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 (matEq_trans a4 a5)))
  exact rationalEq_trans h1 (matEq_at h2 zero_lt_one zero_lt_one)

private theorem inv_diag_dotForm_eq_weightedDivSq (H u v' W m : PTm n)
    (_hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hw : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      positive (inst2 weightSeqBody (var 0) (Syn.shift (pairT (pairT u v') W)))))
    (hWeq : W = weightList pivotWeight m (pairT H m)) :
    Γ ⊢[PRAAx] rationalEq (dotForm v' (matMul (diagInvMat (metric pivotWeight m (pairT H m)) m) v' m m one) m)
      (sum (weightedDivSqBody weightSeqBody vecRightBody) m (pairT (pairT u v') W)) := by
  subst hWeq
  let D := metric pivotWeight m (pairT H m)
  let W := weightList pivotWeight m (pairT H m)
  have h1 : Γ ⊢[PRAAx] _ := diag_dotForm_eq_weighted_sum v' v' (diagInvVec D m) m
  have hExt : Γ ⊢[PRAAx] termwiseEq (dotProdBody vecLeftBody weightedVecRightBody)
      (weightedDivSqBody weightSeqBody vecRightBody) m (pairT (pairT v' v') (diagInvVec D m)) (pairT (pairT u v') W) := by
    refine .allI (.impI ?_)
    let H₁ := Syn.shift H
    let u₁ := Syn.shift u
    let v'₁ := Syn.shift v'
    let m₁ := Syn.shift m
    let D₁ := metric pivotWeight m₁ (pairT H₁ m₁)
    let W₁ := weightList pivotWeight m₁ (pairT H₁ m₁)
    let k : PTm (n + 1) := var 0
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] lt k m₁ := Prf.hyp0
    have hs1 : Syn.shift (pairT (pairT v' v') (diagInvVec D m)) =
        pairT (pairT v'₁ v'₁) (diagInvVec D₁ m₁) := by
      simp only [v'₁, D₁, D, H₁, m₁, Syn.shift, subst_pairT, RationalLocalInversion.subst_diagInvVec,
        subst_metric]
    have hs2 : Syn.shift (pairT (pairT u v') W) = pairT (pairT u₁ v'₁) W₁ := by
      simp only [u₁, v'₁, W₁, W, H₁, m₁, Syn.shift, subst_pairT, subst_weightList]
    have hw_s : Γ.map Fm.shift ⊢[PRAAx] lt k m₁ ⟶
        positive (inst2 weightSeqBody k (pairT (pairT u₁ v'₁) W₁)) := by
      simpa only [k, m₁, u₁, v'₁, W₁, W, H₁, Syn.shift, Fm.subst_imp, subst_lt, subst_positive,
        subst_inst2, subst_pairT, subst_weightList, Syn.subst_var, Syn.up_zero,
        subst_up_shift'] using hw.allOpen
    have hwkP := hw_s.wk.impE hk
    have hwkE : Δ ⊢[PRAAx] positive (entry W₁ k) :=
      positive_congr (weightSeqBody_at u₁ v'₁ W₁ k) hwkP
    have hwkNZ := positive_nonzero hwkE
    have hDkk : Δ ⊢[PRAAx] rationalEq (cell D₁ k k) (entry W₁ k) :=
      rationalEq_trans (matEq_at (metric_eq_diagMat pivotWeight m₁ (pairT H₁ m₁)) hk hk)
        (rationalEq_of_eq (diagMat_diag m₁ W₁ k k hk hk (.eqRefl k)))
    have hDnz : Δ ⊢[PRAAx] nonzero (cell D₁ k k) := nonzero_of_rationalEq hwkNZ hDkk
    have hInvEntry : Δ ⊢[PRAAx] rationalEq (entry (diagInvVec D₁ m₁) k) (reciprocal (entry W₁ k)) :=
      rationalEq_trans (rationalEq_of_eq (diagInvVec_at D₁ m₁ k hk))
        (rationalEq_of_eq (RationalDivision.reciprocal_rationalEq_congr hDnz hDkk))
    have hL : Δ ⊢[PRAAx]
        term (dotProdBody vecLeftBody weightedVecRightBody) k (pairT (pairT v'₁ v'₁) (diagInvVec D₁ m₁)) ≐
          multiply (cell v'₁ k zero) (multiply (entry (diagInvVec D₁ m₁) k) (cell v'₁ k zero)) := by
      rw [RationalFiniteSum.term, inst2_dotProdBody]
      simp only [weightedVecRightBody, inst2, RationalArithmetic.subst_multiply]
      exact multiply_congr (vecLeftBody_at v'₁ v'₁ (diagInvVec D₁ m₁) k)
        (multiply_congr (weightSeqBody_at v'₁ v'₁ (diagInvVec D₁ m₁) k)
          (vecRightBody_at v'₁ v'₁ (diagInvVec D₁ m₁) k))
    have hR : Δ ⊢[PRAAx]
        term (weightedDivSqBody weightSeqBody vecRightBody) k (pairT (pairT u₁ v'₁) W₁) ≐
          divide (multiply (cell v'₁ k zero) (cell v'₁ k zero)) (entry W₁ k) := by
      simp only [RationalFiniteSum.term, inst2_weightedDivSqBody]
      have vEq := vecRightBody_at (Γ := Δ) u₁ v'₁ W₁ k
      exact RationalDivision.divide_congr (multiply_congr vEq vEq) (weightSeqBody_at u₁ v'₁ W₁ k)
    have hAssoc : Δ ⊢[PRAAx]
        multiply (cell v'₁ k zero) (multiply (reciprocal (entry W₁ k)) (cell v'₁ k zero)) ≐
          divide (multiply (cell v'₁ k zero) (cell v'₁ k zero)) (entry W₁ k) :=
      (multiply_associative _ _ _).eqSymm.eqTrans
        ((multiply_congr (multiply_commutative (cell v'₁ k zero) (reciprocal (entry W₁ k)))
          (.eqRefl _)).eqTrans (multiply_associative (reciprocal (entry W₁ k)) _ _ |>.eqTrans
            (multiply_commutative _ _)))
    rw [hs1, hs2]
    exact rationalEq_trans (rationalEq_of_eq hL)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _)
        (rationalEq_multiply_congr hInvEntry (rationalEq_refl _)))
        (rationalEq_of_eq (hAssoc.eqTrans hR.eqSymm)))
  exact rationalEq_trans h1 (rationalEq_of_eq (sum_ext _ _ _ _ _ hExt))

/-- **Dual Metric Cauchy–Schwarz inequality**:
for `symmetric H m`, `positivePivots H m`, and any `m × 1` vectors `u, v`,
`0 ≤ vᵀ H⁻¹ v` and `(uᵀ v)² ≤ (uᵀ H u) · (vᵀ H⁻¹ v)`. -/
theorem dual_metric_cauchy_schwarz (H u v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx]
      rationalLE scalarZero (quadForm (ratInv H m) v m) ⋏
      rationalLE (multiply (dotForm u v m) (dotForm u v m))
        (multiply (quadForm H u m) (quadForm (ratInv H m) v m)) := by
  let L := scaledFactor H m
  let Linv := ratInv L m
  let W := weightList pivotWeight m (pairT H m)
  let u' := matMul L u m m one
  let v'' := matMul (transpose Linv m m) v m m one
  let Q := pairT (pairT u' v'') W
  have hLnz : Γ ⊢[PRAAx] nonzero (determinant L m) := positive_pivots_factor_nonzero H m hSym hPos
  have hwQ := positive_weightSeqBody H u' v'' m hPos
  have hCS := rational_weighted_cauchy_schwarz vecLeftBody vecRightBody weightSeqBody m Q hwQ
  have eUV' : Γ ⊢[PRAAx]
      rationalEq (sum (dotProdBody vecLeftBody vecRightBody) m Q) (dotForm u' v'' m) := by
    have hS : Γ ⊢[PRAAx] _ := vecPairDot_eq_dotForm u' v'' m
    have hExt : Γ ⊢[PRAAx] termwiseEq (dotProdBody vecLeftBody vecRightBody) vecPairDotBody m
        Q (pairT u' v'') := by
      refine .allI (.impI ?_)
      let u'₁ := Syn.shift u'
      let v''₁ := Syn.shift v''
      let W₁ := Syn.shift W
      let k : PTm (n + 1) := var 0
      let Δ := lt k (Syn.shift m) :: Γ.map Fm.shift
      have hsQ : Syn.shift Q = pairT (pairT u'₁ v''₁) W₁ := by
        simp only [Q, u'₁, v''₁, W₁, Syn.shift, subst_pairT]
      have hsP : Syn.shift (pairT u' v'') = pairT u'₁ v''₁ := by
        simp only [u'₁, v''₁, Syn.shift, subst_pairT]
      have hL : Δ ⊢[PRAAx] term (dotProdBody vecLeftBody vecRightBody) k (pairT (pairT u'₁ v''₁) W₁) ≐
          multiply (cell u'₁ k zero) (cell v''₁ k zero) := by
        simp only [RationalFiniteSum.term, inst2_dotProdBody]
        exact multiply_congr (vecLeftBody_at u'₁ v''₁ W₁ k) (vecRightBody_at u'₁ v''₁ W₁ k)
      have hR : Δ ⊢[PRAAx] term vecPairDotBody k (pairT u'₁ v''₁) ≐
          multiply (cell u'₁ k zero) (cell v''₁ k zero) := by
        simp only [RationalFiniteSum.term, vecPairDotBody, inst2, RationalArithmetic.subst_multiply,
          subst_cell, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact multiply_congr (cell_congr (fst_pair _ _) (.eqRefl k) (.eqRefl zero))
          (cell_congr (snd_pair _ _) (.eqRefl k) (.eqRefl zero))
      rw [hsQ, hsP]
      exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
    exact rationalEq_trans (rationalEq_of_eq (sum_ext _ _ _ _ _ hExt)) hS
  have eUV := rationalEq_trans eUV' (dual_dot_invariant L u v m hLnz)
  have eUU : Γ ⊢[PRAAx]
      rationalEq (sum (weightedSqBody weightSeqBody vecLeftBody) m Q) (quadForm H u m) :=
    rationalEq_trans (rationalEq_symm (diag_quadForm_eq_weightedSq u' v'' W m))
      (rationalEq_symm (bilinearForm_eq_diag_dot H u u m hSym hPos))
  have eVV : Γ ⊢[PRAAx]
      rationalEq (sum (weightedDivSqBody weightSeqBody vecRightBody) m Q) (quadForm (ratInv H m) v m) :=
    rationalEq_trans (rationalEq_symm (inv_diag_dotForm_eq_weightedDivSq H u' v'' W m hPos hwQ rfl))
      (rationalEq_symm (inv_bilinearForm_eq_diag_dot H v m hSym hPos))
  exact .andI
    (rationalLE_of_rationalEq_right eVV hCS.andE₂.andE₁)
    (rationalLE_of_rationalEq (rationalEq_multiply_congr eUV eUV) (rationalEq_multiply_congr eUU eVV)
      hCS.andE₂.andE₂)

theorem inv_quadForm_nonneg (H v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (quadForm (ratInv H m) v m) :=
  (dual_metric_cauchy_schwarz H v v m hSym hPos).andE₁

/-- **Short-vector dual-coordinate box bound (`v_i² ≤ (vᵀ H v) · (H⁻¹)_{i,i}`)**:
for any `symmetric H m`, `positivePivots H m`, `m × 1` vector `v`, and `i < m`,
`(cell v i zero)² ≤ quadForm H v m · (ratInv H m)_{i, i}`. -/
theorem short_vector_coord_box_bound (H v m i : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (multiply (cell v i zero) (cell v i zero))
      (multiply (quadForm H v m) (cell (ratInv H m) i i)) := by
  let ei := stdBasisVec m i
  have hCS := (dual_metric_cauchy_schwarz H v ei m hSym hPos).andE₂
  have eDot := dotForm_stdBasisVec_right v m i hi
  have eDiag := bilinearForm_stdBasisVec (ratInv H m) m i i hi hi
  exact rationalLE_of_rationalEq (rationalEq_multiply_congr eDot eDot)
    (rationalEq_multiply_congr (rationalEq_refl _) eDiag) hCS

private theorem nonneg_of_mul_ge_one {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (hmul : Γ ⊢[PRAAx] rationalLE scalarOne (multiply a b)) :
    Γ ⊢[PRAAx] positive a := by
  have haNum := nonneg_num_of_rationalLE_zero ha
  refine .orE (lt_or_eq_of_le haNum) Prf.hyp0 ?_
  have hEq0 : (((numeratorOf a).neg ≐ (numeratorOf a).pos) :: Γ) ⊢[PRAAx] rationalEq a scalarZero :=
    rationalEq_zero_of_num_eq Prf.hyp0
  have hMul0 : (((numeratorOf a).neg ≐ (numeratorOf a).pos) :: Γ) ⊢[PRAAx]
      rationalEq (multiply a b) scalarZero :=
    rationalEq_trans (rationalEq_multiply_congr hEq0 (rationalEq_refl b))
      (rationalEq_of_eq (multiply_zero_left b))
  have h10 : (((numeratorOf a).neg ≐ (numeratorOf a).pos) :: Γ) ⊢[PRAAx]
      rationalLE scalarOne scalarZero :=
    rationalLE_of_rationalEq_right hMul0 hmul.wk
  have hEq : (((numeratorOf a).neg ≐ (numeratorOf a).pos) :: Γ) ⊢[PRAAx]
      rationalEq scalarOne scalarZero :=
    antisymm h10 (rationalLE_zero_of_nonneg_num (natCode_nonnegative one))
  have hZeroNZ : (((numeratorOf a).neg ≐ (numeratorOf a).pos) :: Γ) ⊢[PRAAx] nonzero scalarZero :=
    nonzero_of_rationalEq (scalar_one_nonzero (Γ := _)) (rationalEq_symm hEq)
  exact .botE _ (not_nonzero_of_rationalEq_zero (rationalEq_refl scalarZero) hZeroNZ)

theorem pd_diag_positive (H m i : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] positive (cell H i i) ⋏ positive (cell (ratInv H m) i i) := by
  let ei := stdBasisVec m i
  have hBox : Γ ⊢[PRAAx] _ := short_vector_coord_box_bound H ei m i hSym hPos hi
  have hEi : Γ ⊢[PRAAx] rationalEq (cell ei i zero) scalarOne :=
    rationalEq_of_eq ((stdBasisVec_at m i i hi).eqTrans (condVal_one (isEq_of_eq (.eqRefl i))))
  have hQF : Γ ⊢[PRAAx] rationalEq (quadForm H ei m) (cell H i i) :=
    bilinearForm_stdBasisVec H m i i hi hi
  have hOne : Γ ⊢[PRAAx] rationalLE scalarOne (multiply (cell H i i) (cell (ratInv H m) i i)) :=
    rationalLE_of_rationalEq
      (rationalEq_trans (rationalEq_multiply_congr hEi hEi)
        (rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode scalarOne)))
      (rationalEq_multiply_congr hQF (rationalEq_refl _))
      hBox
  have hHnn : Γ ⊢[PRAAx] rationalLE scalarZero (cell H i i) :=
    rationalLE_of_rationalEq_right hQF (quadForm_nonneg H ei m hSym hPos)
  have hInvNN : Γ ⊢[PRAAx] rationalLE scalarZero (cell (ratInv H m) i i) :=
    rationalLE_of_rationalEq_right (bilinearForm_stdBasisVec (ratInv H m) m i i hi hi)
      (inv_quadForm_nonneg H ei m hSym hPos)
  refine .andI (nonneg_of_mul_ge_one hHnn hOne) ?_
  exact nonneg_of_mul_ge_one hInvNN
    (rationalLE_of_rationalEq_right (rationalEq_of_eq (multiply_commutative _ _)) hOne)

#print axioms ratInv_mul_right
#print axioms ratInv_mul_left
#print axioms ratInv_nonzero_det
#print axioms ratInv_congr_matEq
#print axioms ratInv_transpose
#print axioms ratInv_symmetric
#print axioms ratInv_matMul
#print axioms pd_factor_matEq
#print axioms pd_inv_factor_matEq
#print axioms cauchy_schwarz_step
#print axioms rational_weighted_cauchy_schwarz
#print axioms metric_cauchy_schwarz
#print axioms dual_metric_cauchy_schwarz
#print axioms short_vector_coord_box_bound
#print axioms pd_diag_positive

end LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse

