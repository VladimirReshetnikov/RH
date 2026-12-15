import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-!
# Rational Matrix Subtraction, Trace, Cyclicity, and Metric Orthogonal Projectors

General rational linear algebra module (outside `GRH/`) providing:

1. **Matrix subtraction (`matSub`) & transpose linearity**:
   `matSub`, `matSub_at`, `matMul_sub_left`, `matMul_sub_right`, `matSub_self`,
   `matAdd_sub_cancel`, and transpose linearity (`transpose_matAdd`, `transpose_matNeg`,
   `transpose_matSub`, `transpose_scaleMat`).
2. **Rational matrix trace (`matTrace`) & rectangular cyclicity**:
   linearity (`matTrace_zero`, `matTrace_id`, `matTrace_add`, `matTrace_neg`,
   `matTrace_sub`, `matTrace_scale`), transpose invariance (`matTrace_transpose`),
   rectangular cyclicity `matTrace (matMul A B M N M) M ≐ matTrace (matMul B A N M N) N`
   via `RationalFiniteFubini.fubini`, and Gram trace nonnegativity
   (`matTrace_gram_nonneg`, `matTrace_right_gram_nonneg`, `matTrace_metric_gram_nonneg`).
3. **Metric orthogonal projectors (`metricGram`, `metricProjector`, `metricComplementProjector`)**:
   for symmetric `G` with positive Schur pivots and `V` with invertible `G`-Gram matrix
   `K = Vᵀ G V`, defines `P = V K⁻¹ Vᵀ G` and `Q = I - P`, establishing
   `P V = V`, `Q V = 0`, `P² = P`, `Q² = Q`, `P Q = 0 = Q P`, `G`-self-adjointness,
   exact traces `tr(P) = r` and `tr(Q) = m - r`, metric Pythagoras
   `quadForm G u m = quadForm G (P u) m + quadForm G (Q u) m`, and energy contraction
   `quadForm G (P u) m ≤ quadForm G u m`.
4. **Metric `G`-adjoint & self-adjoint square trace positivity**:
   defines `metricAdjoint G A m = G⁻¹ Aᵀ G`, proves involution `(A*)* = A`,
   anti-multiplicativity `(A B)* = B* A*`, self-adjointness characterization, `P* = P`,
   and root-free positivity `0 ≤ tr(A²)` for every `G`-self-adjoint matrix `A`
   via `G = Lᵀ D L` congruence `B = L A L⁻¹` (`matTrace_self_adjoint_sq_nonneg`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

open_ipra
open LeanProofs.IPRA (one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody subst_scalarData scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative add_monotone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianEuclideanDistanceName (fraction)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative add_associative
  multiply_commutative multiply_associative multiply_negative positive_product)
open RationalArgmin (rationalLE rationalEq denominator_positive reflexive transitive eq_le antisymm)
open RationalArithmetic (add multiply negative recode add_value multiply_value negative_value
  add_guard multiply_guard negative_guard product_denominator_positive
  subst_add subst_multiply subst_negative)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at
  matNeg subst_matNeg matNeg_at matNeg_congr_matEq
  matAdd subst_matAdd matAdd_at matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
  matAdd_neg_cancel matAdd_comm matAdd_assoc matMul_zero_left matMul_zero_right
  transpose_zeroMat transpose_identityMat)
open RationalDivision (divide subtract subst_subtract rationalEq_of_eq rationalEq_refl
  rationalEq_symm rationalEq_trans rationalEq_recode recode_eq_of_rationalEq
  rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr
  add_zero_left add_zero_right multiply_zero_left multiply_one_left multiply_one_right
  positive positive_nonzero)
open RationalFiniteFubini (row column rowFirst columnFirst rowSumBody columnSumBody
  row_sum_at column_sum_at)
open RationalFiniteSum (sum subst_sum term sum_ext sum_well_formed canonical_equal termwiseEq)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_congr embed_equal embed_eq_iff
  embed_multiply subst_scalarZero subst_scalarOne subst_embed)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalGramDiagonal (metric weightList weight_read positiveWeights subst_metric subst_weightList)
open RationalLocalExceptional (matMul_add_right matMul_add_left matNeg_eq_scaleMat
  matMul_neg_left matMul_neg_right scaleMat_add scaleMat_neg)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalMatrixAlgebra (cell_congr identityMat subst_identityMat identityMat_diag
  diagMat subst_diagMat matMul_diag_left matMul_diag_right
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
  matMul subst_matMul matMul_cell_embedding matMul_congr matMul_congr_left matMul_congr_right
  matMul_assoc matMul_id_left matMul_id_right
  determinant_congr_matEq determinant_matMul)
open RationalNonnegativeFiniteSums (sum_nonnegative product_nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalNormalForm (normalize_well_formed normalize_fixed_point wellFormed)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right ratInv_mul_left
  ratInv_nonzero_det ratInv_symmetric ratInv_congr_matEq pd_factor_matEq metric_eq_diagMat
  symmetric_to_matEq_transpose symmetric_of_matEq_transpose
  sq_nonneg positive_nonneg positive_reciprocal positive_mul
  rationalLE_of_rationalEq rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right
  bilinearForm subst_bilinearForm quadForm subst_quadForm bilinearForm_congr_matEq
  bilinearForm_stdBasisVec quadForm_nonneg stdBasisVec subst_stdBasisVec)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSumAdditivity (addedBody sum_additive)
open RationalSumConstants (constantBody term_constant sum_constant)
open RationalSumLinearity (scaledBody sum_homogeneous)
open RationalSymmetricFactorization (symmetric positivePivots scaledFactor subst_scaledFactor pivotWeight
  positive_pivots_weights positive_pivots_factor_nonzero symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_one' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_up_shift' {l : ℕ} (σ : Fin n → PTm l) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift, Syn.shift_subst]; simp

private theorem zero_lt_one : Γ ⊢[PRAAx] lt zero one := le_refl one

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem product_nonneg' {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hb : Γ ⊢[PRAAx] rationalLE scalarZero b) :
    Γ ⊢[PRAAx] rationalLE scalarZero (multiply a b) :=
  product_nonnegative a b ha hb

private theorem scalarZero_wellFormed : Γ ⊢[PRAAx] wellFormed (scalarZero : PTm n) :=
  normalize_well_formed (ZT.ofNat zero) one (le_refl one)

private theorem scalarOne_wellFormed : Γ ⊢[PRAAx] wellFormed (scalarOne : PTm n) :=
  normalize_well_formed (ZT.ofNat one) one (le_refl one)

private theorem natCode_wellFormed (k : PTm n) : Γ ⊢[PRAAx] wellFormed (natCode k) :=
  normalize_well_formed (ZT.ofNat k) one (le_refl one)

private theorem eq_of_rationalEq_wellFormed {a b : PTm n}
    (ha : Γ ⊢[PRAAx] wellFormed a) (hb : Γ ⊢[PRAAx] wellFormed b)
    (h : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] a ≐ b :=
  (normalize_fixed_point a ha).eqSymm.eqTrans
    ((recode_eq_of_rationalEq h).eqTrans (normalize_fixed_point b hb))

private theorem neg_scalarOne_mul (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (negative scalarOne) x) (negative x) := by
  have h1 : Γ ⊢[PRAAx] multiply (negative scalarOne) x ≐ negative (recode x) :=
    (multiply_commutative (negative scalarOne) x).eqTrans
      ((multiply_negative x scalarOne).eqTrans (negative_congr (multiply_one_right x)))
  have h2 : Γ ⊢[PRAAx] rationalEq (negative (recode x)) (negative x) :=
    rationalEq_negative_congr (rationalEq_recode x)
  exact rationalEq_trans (rationalEq_of_eq h1) h2

private theorem positive_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b)
    (ha : Γ ⊢[PRAAx] positive a) : Γ ⊢[PRAAx] positive b := by
  ipra_eqSubsts (positive (var 0) : Fm PTm 1) with [h] from ha
    using [RationalDivision.subst_positive]

/-! ## Section 1: Matrix Subtraction and Transpose Linearity -/

/-- Matrix difference `A - B := A + (-B)` of two `M × N` rational matrices. -/
def matSub (A B M N : PTm n) : PTm n := matAdd A (matNeg B M N) M N

ipra_subst matSub [subst_matAdd, subst_matNeg]

theorem matSub_congr {A A' B B' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] matSub A B M N ≐ matSub A' B' M' N' := by
  ipra_congr (matSub (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hA, hB, hM, hN]

theorem matSub_at (A B M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matSub A B M N) i j ≐ subtract (cell A i j) (cell B i j) := by
  have hA : Γ ⊢[PRAAx] cell (matAdd A (matNeg B M N) M N) i j ≐
      add (cell A i j) (cell (matNeg B M N) i j) :=
    matAdd_at A (matNeg B M N) M N i j hi hj
  have hB : Γ ⊢[PRAAx] cell (matNeg B M N) i j ≐ negative (cell B i j) :=
    matNeg_at B M N i j hi hj
  exact hA.eqTrans (add_congr (.eqRefl (cell A i j)) hB)

theorem matSub_congr_matEq {A A' B B' M N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M N) (hB : Γ ⊢[PRAAx] matEq B B' M N) :
    Γ ⊢[PRAAx] matEq (matSub A B M N) (matSub A' B' M N) M N :=
  matAdd_congr_matEq hA (matNeg_congr_matEq hB)

theorem matSub_zero_right (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A (zeroMat M N) M N) A M N := by
  refine matEq_intro (matSub A (zeroMat M N) M N) A M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSub : Δ ⊢[PRAAx] cell (matSub A₂ (zeroMat M₂ N₂) M₂ N₂) (var 1) (var 0) ≐
      subtract (cell A₂ (var 1) (var 0)) (cell (zeroMat M₂ N₂) (var 1) (var 0)) :=
    matSub_at A₂ (zeroMat M₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hZ : Δ ⊢[PRAAx] cell (zeroMat M₂ N₂) (var 1) (var 0) ≐ scalarZero :=
    zeroMat_at M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hSubZero : Δ ⊢[PRAAx] rationalEq (subtract (cell A₂ (var 1) (var 0)) scalarZero)
      (cell A₂ (var 1) (var 0)) :=
    rationalEq_trans (rationalEq_of_eq (RationalDivision.subtract_zero_right _)) (rationalEq_recode _)
  have hRes : Δ ⊢[PRAAx] rationalEq (cell (matSub A₂ (zeroMat M₂ N₂) M₂ N₂) (var 1) (var 0))
      (cell A₂ (var 1) (var 0)) :=
    rationalEq_trans (rationalEq_of_eq (hSub.eqTrans (RationalDivision.subtract_congr (.eqRefl _) hZ)))
      hSubZero
  simpa only [Δ, A₂, M₂, N₂, Syn.shift, subst_matSub, subst_zeroMat] using hRes

theorem matSub_zero_left (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (zeroMat M N) A M N) (matNeg A M N) M N :=
  matAdd_zero_left (matNeg A M N) M N

theorem matSub_self (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A A M N) (zeroMat M N) M N :=
  matAdd_neg_cancel A M N

theorem matAdd_sub_cancel (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matSub A B M N) B M N) A M N := by
  have p1 : Γ ⊢[PRAAx] matEq (matAdd (matSub A B M N) B M N)
      (matAdd A (matAdd (matNeg B M N) B M N) M N) M N :=
    matAdd_assoc A (matNeg B M N) B M N
  have p2 : Γ ⊢[PRAAx] matEq (matAdd (matNeg B M N) B M N) (zeroMat M N) M N :=
    matEq_trans (matAdd_comm (matNeg B M N) B M N) (matAdd_neg_cancel B M N)
  have p3 : Γ ⊢[PRAAx] matEq (matAdd A (matAdd (matNeg B M N) B M N) M N) A M N :=
    matEq_trans (matAdd_congr_matEq (matEq_refl A M N) p2) (matAdd_zero_right A M N)
  exact matEq_trans p1 p3

theorem matMul_sub_left (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matSub A B M K) C M K N)
      (matSub (matMul A C M K N) (matMul B C M K N) M N) M N := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_add_left A (matNeg B M K) C M K N
  have p2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (matMul A C M K N) M N)
    (matMul_neg_left B C M K N)
  exact matEq_trans p1 p2

theorem matMul_sub_right (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matSub B C K N) M K N)
      (matSub (matMul A B M K N) (matMul A C M K N) M N) M N := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_add_right A B (matNeg C K N) M K N
  have p2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (matMul A B M K N) M N)
    (matMul_neg_right A C M K N)
  exact matEq_trans p1 p2

theorem transpose_matAdd (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matAdd A B M N) M N)
      (matAdd (transpose A M N) (transpose B M N) N M) N M := by
  refine matEq_intro (transpose (matAdd A B M N) M N)
      (matAdd (transpose A M N) (transpose B M N) N M) N M ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) M₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 : Δ ⊢[PRAAx] cell (transpose (matAdd A₂ B₂ M₂ N₂) M₂ N₂) (var 1) (var 0) ≐
      add (cell A₂ (var 0) (var 1)) (cell B₂ (var 0) (var 1)) :=
    (transpose_lookup (matAdd A₂ B₂ M₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (matAdd_at A₂ B₂ M₂ N₂ (var 0) (var 1) Prf.hyp0 Prf.hyp1)
  have h2 : Δ ⊢[PRAAx] cell (matAdd (transpose A₂ M₂ N₂) (transpose B₂ M₂ N₂) N₂ M₂) (var 1) (var 0) ≐
      add (cell A₂ (var 0) (var 1)) (cell B₂ (var 0) (var 1)) :=
    (matAdd_at (transpose A₂ M₂ N₂) (transpose B₂ M₂ N₂) N₂ M₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (add_congr
        (transpose_lookup A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
        (transpose_lookup B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  simpa only [Δ, A₂, B₂, M₂, N₂, Syn.shift, subst_transpose, subst_matAdd] using
    rationalEq_of_eq (h1.eqTrans h2.eqSymm)

theorem transpose_matNeg (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matNeg A M N) M N) (matNeg (transpose A M N) N M) N M := by
  refine matEq_intro (transpose (matNeg A M N) M N) (matNeg (transpose A M N) N M) N M ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) M₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 : Δ ⊢[PRAAx] cell (transpose (matNeg A₂ M₂ N₂) M₂ N₂) (var 1) (var 0) ≐
      negative (cell A₂ (var 0) (var 1)) :=
    (transpose_lookup (matNeg A₂ M₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (matNeg_at A₂ M₂ N₂ (var 0) (var 1) Prf.hyp0 Prf.hyp1)
  have h2 : Δ ⊢[PRAAx] cell (matNeg (transpose A₂ M₂ N₂) N₂ M₂) (var 1) (var 0) ≐
      negative (cell A₂ (var 0) (var 1)) :=
    (matNeg_at (transpose A₂ M₂ N₂) N₂ M₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (negative_congr (transpose_lookup A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  simpa only [Δ, A₂, M₂, N₂, Syn.shift, subst_transpose, subst_matNeg] using
    rationalEq_of_eq (h1.eqTrans h2.eqSymm)

theorem transpose_matSub (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matSub A B M N) M N)
      (matSub (transpose A M N) (transpose B M N) N M) N M :=
  matEq_trans (transpose_matAdd A (matNeg B M N) M N)
    (matAdd_congr_matEq (matEq_refl _ N M) (transpose_matNeg B M N))

theorem transpose_scaleMat (s A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (scaleMat s A M N) M N)
      (scaleMat s (transpose A M N) N M) N M := by
  refine matEq_intro (transpose (scaleMat s A M N) M N) (scaleMat s (transpose A M N) N M) N M ?_
  let s₂ := Syn.shift (Syn.shift s)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) M₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 : Δ ⊢[PRAAx] cell (transpose (scaleMat s₂ A₂ M₂ N₂) M₂ N₂) (var 1) (var 0) ≐
      multiply s₂ (cell A₂ (var 0) (var 1)) :=
    (transpose_lookup (scaleMat s₂ A₂ M₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (scaleMat_at s₂ A₂ M₂ N₂ (var 0) (var 1) Prf.hyp0 Prf.hyp1)
  have h2 : Δ ⊢[PRAAx] cell (scaleMat s₂ (transpose A₂ M₂ N₂) N₂ M₂) (var 1) (var 0) ≐
      multiply s₂ (cell A₂ (var 0) (var 1)) :=
    (scaleMat_at s₂ (transpose A₂ M₂ N₂) N₂ M₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (multiply_congr (.eqRefl s₂) (transpose_lookup A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  simpa only [Δ, s₂, A₂, M₂, N₂, Syn.shift, subst_transpose, subst_scaleMat] using
    rationalEq_of_eq (h1.eqTrans h2.eqSymm)

/-! ## Section 2: Rational Matrix Trace (`matTrace`) and Rectangular Cyclicity -/

/-- Term body reading diagonal entry `(var 0, var 0)` of matrix `(var 1)`. -/
def diagSumBody : PTm 2 := cell (var 1) (var 0) (var 0)

@[simp] theorem inst2_diagSumBody (k A : PTm n) :
    inst2 diagSumBody k A = cell A k k := by
  simp only [diagSumBody, inst2, subst_cell, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Trace `tr(A) = ∑_{i < m} A_{i, i}` of an `m × m` rational matrix `A`. -/
def matTrace (A m : PTm n) : PTm n := sum diagSumBody m A

ipra_subst matTrace [subst_sum]

theorem matTrace_congr {A A' m m' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] matTrace A m ≐ matTrace A' m' := by
  ipra_congr (matTrace (var 0) (var 1) : PTm 2) with [hA, hm]

theorem matTrace_well_formed (A m : PTm n) :
    Γ ⊢[PRAAx] wellFormed (matTrace A m) :=
  sum_well_formed diagSumBody m A

theorem matTrace_congr_matEq {A B m : PTm n} (hAB : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] matTrace A m ≐ matTrace B m := by
  refine sum_ext diagSumBody diagSumBody m A B ?_
  refine .allI (.impI ?_)
  let m₁ := Syn.shift m
  let A₁ := Syn.shift A
  let B₁ := Syn.shift B
  let k : PTm (n + 1) := var 0
  let Δ := lt k m₁ :: Γ.map Fm.shift
  have hAB₁ : Δ ⊢[PRAAx] matEq A₁ B₁ m₁ m₁ := by
    simpa only [Δ, A₁, B₁, m₁, Fm.shift, Syn.shift, subst_matEq] using hAB.shift.wk
  simpa only [RationalFiniteSum.term, inst2_diagSumBody, Δ, A₁, B₁] using
    matEq_at hAB₁ (Prf.hyp0 : Δ ⊢[PRAAx] lt k m₁) Prf.hyp0

theorem matTrace_zero (m : PTm n) :
    Γ ⊢[PRAAx] matTrace (zeroMat m m) m ≐ scalarZero := by
  have hExt : Γ ⊢[PRAAx] termwiseEq diagSumBody constantBody m (zeroMat m m) scalarZero := by
    refine .allI (.impI ?_)
    let m₁ := Syn.shift m
    let k : PTm (n + 1) := var 0
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hZ : Δ ⊢[PRAAx] cell (zeroMat m₁ m₁) k k ≐ scalarZero :=
      zeroMat_at m₁ m₁ k k Prf.hyp0 Prf.hyp0
    rw [RationalFiniteSum.term, inst2_diagSumBody, term_constant]
    simpa only [Δ, k, m₁, Syn.shift, subst_zeroMat, subst_scalarZero] using rationalEq_of_eq hZ
  have hC : Γ ⊢[PRAAx] sum constantBody m scalarZero ≐ multiply scalarZero (fraction m one) :=
    sum_constant m scalarZero scalarZero_wellFormed
  have hZ : Γ ⊢[PRAAx] multiply scalarZero (fraction m one) ≐ scalarZero :=
    multiply_zero_left (fraction m one)
  exact (sum_ext _ _ _ _ _ hExt).eqTrans (hC.eqTrans hZ)

theorem matTrace_id (m : PTm n) :
    Γ ⊢[PRAAx] matTrace (identityMat m) m ≐ natCode m := by
  have hExt : Γ ⊢[PRAAx] termwiseEq diagSumBody constantBody m (identityMat m) scalarOne := by
    refine .allI (.impI ?_)
    let m₁ := Syn.shift m
    let k : PTm (n + 1) := var 0
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hI : Δ ⊢[PRAAx] cell (identityMat m₁) k k ≐ scalarOne :=
      identityMat_diag m₁ k k Prf.hyp0 Prf.hyp0 (.eqRefl k)
    rw [RationalFiniteSum.term, inst2_diagSumBody, term_constant]
    simpa only [Δ, k, m₁, Syn.shift, subst_identityMat, subst_scalarOne] using rationalEq_of_eq hI
  have hC : Γ ⊢[PRAAx] sum constantBody m scalarOne ≐ multiply scalarOne (fraction m one) :=
    sum_constant m scalarOne scalarOne_wellFormed
  have hM : Γ ⊢[PRAAx] multiply scalarOne (fraction m one) ≐ recode (fraction m one) :=
    multiply_one_left (fraction m one)
  have hWF : Γ ⊢[PRAAx] recode (fraction m one) ≐ natCode m :=
    normalize_fixed_point (natCode m) (natCode_wellFormed m)
  exact (sum_ext _ _ _ _ _ hExt).eqTrans (hC.eqTrans (hM.eqTrans hWF))

theorem matTrace_add (A B m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matAdd A B m m) m ≐ add (matTrace A m) (matTrace B m) := by
  have hExt : Γ ⊢[PRAAx] termwiseEq diagSumBody (addedBody diagSumBody diagSumBody) m
      (matAdd A B m m) (pairT A B) := by
    refine .allI (.impI ?_)
    let A₁ := Syn.shift A
    let B₁ := Syn.shift B
    let m₁ := Syn.shift m
    let k : PTm (n + 1) := var 0
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hL : Δ ⊢[PRAAx] term diagSumBody k (matAdd A₁ B₁ m₁ m₁) ≐
        add (cell A₁ k k) (cell B₁ k k) := by
      rw [RationalFiniteSum.term, inst2_diagSumBody]
      exact matAdd_at A₁ B₁ m₁ m₁ k k Prf.hyp0 Prf.hyp0
    have hR : Δ ⊢[PRAAx] term (addedBody diagSumBody diagSumBody) k (pairT A₁ B₁) ≐
        add (cell A₁ k k) (cell B₁ k k) := by
      have ht := RationalSumAdditivity.added_term (Γ := Δ) diagSumBody diagSumBody k A₁ B₁
      simpa only [RationalFiniteSum.term, inst2_diagSumBody] using ht
    have hs1 : Syn.shift (matAdd A B m m) = matAdd A₁ B₁ m₁ m₁ := by
      simp only [A₁, B₁, m₁, Syn.shift, subst_matAdd]
    have hs2 : Syn.shift (pairT A B) = pairT A₁ B₁ := by
      simp only [A₁, B₁, Syn.shift, subst_pairT]
    rw [hs1, hs2]
    exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
  exact (sum_ext _ _ _ _ _ hExt).eqTrans (sum_additive diagSumBody diagSumBody m A B)

theorem matTrace_scale (s A m : PTm n) :
    Γ ⊢[PRAAx] matTrace (scaleMat s A m m) m ≐ multiply s (matTrace A m) := by
  have hExt : Γ ⊢[PRAAx] termwiseEq diagSumBody (scaledBody diagSumBody) m
      (scaleMat s A m m) (pairT s A) := by
    refine .allI (.impI ?_)
    let s₁ := Syn.shift s
    let A₁ := Syn.shift A
    let m₁ := Syn.shift m
    let k : PTm (n + 1) := var 0
    let Δ := lt k m₁ :: Γ.map Fm.shift
    have hL : Δ ⊢[PRAAx] term diagSumBody k (scaleMat s₁ A₁ m₁ m₁) ≐
        multiply s₁ (cell A₁ k k) := by
      rw [RationalFiniteSum.term, inst2_diagSumBody]
      exact scaleMat_at s₁ A₁ m₁ m₁ k k Prf.hyp0 Prf.hyp0
    have hR : Δ ⊢[PRAAx] term (scaledBody diagSumBody) k (pairT s₁ A₁) ≐
        multiply s₁ (cell A₁ k k) := by
      have ht := RationalSumLinearity.scaled_term (Γ := Δ) diagSumBody k s₁ A₁
      simpa only [RationalFiniteSum.term, inst2_diagSumBody] using ht
    have hs1 : Syn.shift (scaleMat s A m m) = scaleMat s₁ A₁ m₁ m₁ := by
      simp only [s₁, A₁, m₁, Syn.shift, subst_scaleMat]
    have hs2 : Syn.shift (pairT s A) = pairT s₁ A₁ := by
      simp only [s₁, A₁, Syn.shift, subst_pairT]
    rw [hs1, hs2]
    exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)
  exact (sum_ext _ _ _ _ _ hExt).eqTrans (sum_homogeneous diagSumBody m s A)

theorem matTrace_neg (A m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matNeg A m m) m ≐ negative (matTrace A m) := by
  have h1 : Γ ⊢[PRAAx] matTrace (matNeg A m m) m ≐
      matTrace (scaleMat (negative scalarOne) A m m) m :=
    matTrace_congr_matEq (matNeg_eq_scaleMat A m m)
  have h2 : Γ ⊢[PRAAx] matTrace (scaleMat (negative scalarOne) A m m) m ≐
      multiply (negative scalarOne) (matTrace A m) :=
    matTrace_scale (negative scalarOne) A m
  have h3 : Γ ⊢[PRAAx] multiply (negative scalarOne) (matTrace A m) ≐ negative (matTrace A m) :=
    eq_of_rationalEq_wellFormed (multiply_guard _ _) (negative_guard _)
      (neg_scalarOne_mul (matTrace A m))
  exact h1.eqTrans (h2.eqTrans h3)

theorem matTrace_sub (A B m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matSub A B m m) m ≐ subtract (matTrace A m) (matTrace B m) := by
  have h1 : Γ ⊢[PRAAx] matTrace (matSub A B m m) m ≐
      add (matTrace A m) (matTrace (matNeg B m m) m) :=
    matTrace_add A (matNeg B m m) m
  exact h1.eqTrans (add_congr (.eqRefl _) (matTrace_neg B m))

theorem matTrace_transpose (A m : PTm n) :
    Γ ⊢[PRAAx] matTrace (transpose A m m) m ≐ matTrace A m := by
  refine sum_ext diagSumBody diagSumBody m (transpose A m m) A (.allI (.impI ?_))
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let k : PTm (n + 1) := var 0
  let Δ := lt k m₁ :: Γ.map Fm.shift
  rw [RationalFiniteSum.term, inst2_diagSumBody, RationalFiniteSum.term, inst2_diagSumBody]
  have hs : Syn.shift (transpose A m m) = transpose A₁ m₁ m₁ := by
    simp only [A₁, m₁, Syn.shift, subst_transpose]
  rw [hs]
  exact rationalEq_of_eq (transpose_lookup A₁ m₁ m₁ k k Prf.hyp0 Prf.hyp0)

private def mulTraceTripleBody : PTm 3 :=
  multiply (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 1) (var 0))

private theorem inst3_mulTraceTripleBody (i j A B : PTm n) :
    Γ ⊢[PRAAx] inst3 mulTraceTripleBody i j (pairT A B) ≐ multiply (cell A i j) (cell B j i) := by
  simp only [mulTraceTripleBody, inst3, subst_multiply, subst_cell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact multiply_congr (cell_congr (fst_pair A B) (.eqRefl i) (.eqRefl j))
    (cell_congr (snd_pair A B) (.eqRefl j) (.eqRefl i))

private theorem row_mulTrace_eq_cell (A B M N i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] rationalEq (row mulTraceTripleBody i N (pairT A B)) (cell (matMul A B M N M) i i) := by
  have hEmbed : Γ ⊢[PRAAx] embed (row mulTraceTripleBody i N (pairT A B)) ≐
      embed (cell (matMul A B M N M) i i) := by
    have hL : Γ ⊢[PRAAx] embed (row mulTraceTripleBody i N (pairT A B)) ≐
        scalarDot (matrix A M N) (matrix B N M) N i i := by
      have hs : Γ ⊢[PRAAx] _ := embed_sum (GaussianRationalFubini.rowBody mulTraceTripleBody) N
        (pairT i (pairT A B))
      refine hs.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
      let A₁ := Syn.shift A
      let B₁ := Syn.shift B
      let M₁ := Syn.shift M
      let N₁ := Syn.shift N
      let i₁ := Syn.shift i
      let j : PTm (n + 1) := var 0
      let Δ := lt j N₁ :: Γ.map Fm.shift
      have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := (Order.shift_lt hi).wk
      have hj : Δ ⊢[PRAAx] lt j N₁ := Prf.hyp0
      have hEntry : Δ ⊢[PRAAx] inst2 (GaussianRationalFubini.rowBody mulTraceTripleBody) j
          (Syn.shift (pairT i (pairT A B))) ≐ multiply (cell A₁ i₁ j) (cell B₁ j i₁) := by
        have hs' : Syn.shift (pairT i (pairT A B)) = pairT i₁ (pairT A₁ B₁) := by
          simp only [i₁, A₁, B₁, Syn.shift, subst_pairT]
        rw [hs']
        exact (GaussianRationalFubini.row_entry mulTraceTripleBody i₁ j (pairT A₁ B₁)).eqTrans
          (inst3_mulTraceTripleBody i₁ j A₁ B₁)
      have hEmb : Δ ⊢[PRAAx] inst2 (embedBody (GaussianRationalFubini.rowBody mulTraceTripleBody)) j
          (Syn.shift (pairT i (pairT A B))) ≐
          qmul (embed (cell A₁ i₁ j)) (embed (cell B₁ j i₁)) := by
        simp only [embedBody, inst2, subst_embed]
        rw [show Syn.subst ![j, Syn.shift (pairT i (pairT A B))]
            (GaussianRationalFubini.rowBody mulTraceTripleBody) =
            inst2 (GaussianRationalFubini.rowBody mulTraceTripleBody) j (Syn.shift (pairT i (pairT A B)))
          by rfl]
        exact (embed_congr hEntry).eqTrans (embed_multiply _ _)
      have hA : Δ ⊢[PRAAx] cell (matrix A₁ M₁ N₁) i₁ j ≐ embed (cell A₁ i₁ j) :=
        matrix_lookup A₁ M₁ N₁ i₁ j hi₁ hj
      have hB : Δ ⊢[PRAAx] cell (matrix B₁ N₁ M₁) j i₁ ≐ embed (cell B₁ j i₁) :=
        matrix_lookup B₁ N₁ M₁ j i₁ hj hi₁
      have hR : Δ ⊢[PRAAx] inst2 scalarBody j
          (Syn.shift (scalarData (matrix A M N) (matrix B N M) i i)) ≐
          qmul (embed (cell A₁ i₁ j)) (embed (cell B₁ j i₁)) := by
        have hsData : Syn.shift (scalarData (matrix A M N) (matrix B N M) i i) =
            scalarData (matrix A₁ M₁ N₁) (matrix B₁ N₁ M₁) i₁ i₁ := by
          simp only [A₁, B₁, M₁, N₁, i₁, Syn.shift, subst_scalarData, subst_matrix]
        rw [hsData]
        exact (scalar_body_at (Γ := Δ) (matrix A₁ M₁ N₁) (matrix B₁ N₁ M₁) i₁ i₁ j).eqTrans
          (qmul_congr hA hB)
      exact hEmb.eqTrans hR.eqSymm
    have hMat : Γ ⊢[PRAAx] _ := matMul_cell_embedding A B M N M i i hi hi
    exact hL.eqTrans hMat.eqSymm
  exact (embed_eq_iff _ _).iffMp hEmbed

private theorem column_mulTrace_eq_cell (A B M N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (column mulTraceTripleBody j M (pairT A B)) (cell (matMul B A N M N) j j) := by
  have hEmbed : Γ ⊢[PRAAx] embed (column mulTraceTripleBody j M (pairT A B)) ≐
      embed (cell (matMul B A N M N) j j) := by
    have hL : Γ ⊢[PRAAx] embed (column mulTraceTripleBody j M (pairT A B)) ≐
        scalarDot (matrix B N M) (matrix A M N) M j j := by
      have hs : Γ ⊢[PRAAx] _ := embed_sum (GaussianRationalFubini.columnBody mulTraceTripleBody) M
        (pairT j (pairT A B))
      refine hs.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
      let A₁ := Syn.shift A
      let B₁ := Syn.shift B
      let M₁ := Syn.shift M
      let N₁ := Syn.shift N
      let j₁ := Syn.shift j
      let i : PTm (n + 1) := var 0
      let Δ := lt i M₁ :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i M₁ := Prf.hyp0
      have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := (Order.shift_lt hj).wk
      have hEntry : Δ ⊢[PRAAx] inst2 (GaussianRationalFubini.columnBody mulTraceTripleBody) i
          (Syn.shift (pairT j (pairT A B))) ≐ multiply (cell B₁ j₁ i) (cell A₁ i j₁) := by
        have hs' : Syn.shift (pairT j (pairT A B)) = pairT j₁ (pairT A₁ B₁) := by
          simp only [j₁, A₁, B₁, Syn.shift, subst_pairT]
        rw [hs']
        exact ((GaussianRationalFubini.column_entry mulTraceTripleBody i j₁ (pairT A₁ B₁)).eqTrans
          (inst3_mulTraceTripleBody i j₁ A₁ B₁)).eqTrans (multiply_commutative _ _)
      have hEmb : Δ ⊢[PRAAx] inst2 (embedBody (GaussianRationalFubini.columnBody mulTraceTripleBody)) i
          (Syn.shift (pairT j (pairT A B))) ≐
          qmul (embed (cell B₁ j₁ i)) (embed (cell A₁ i j₁)) := by
        simp only [embedBody, inst2, subst_embed]
        rw [show Syn.subst ![i, Syn.shift (pairT j (pairT A B))]
            (GaussianRationalFubini.columnBody mulTraceTripleBody) =
            inst2 (GaussianRationalFubini.columnBody mulTraceTripleBody) i (Syn.shift (pairT j (pairT A B)))
          by rfl]
        exact (embed_congr hEntry).eqTrans (embed_multiply _ _)
      have hB : Δ ⊢[PRAAx] cell (matrix B₁ N₁ M₁) j₁ i ≐ embed (cell B₁ j₁ i) :=
        matrix_lookup B₁ N₁ M₁ j₁ i hj₁ hi
      have hA : Δ ⊢[PRAAx] cell (matrix A₁ M₁ N₁) i j₁ ≐ embed (cell A₁ i j₁) :=
        matrix_lookup A₁ M₁ N₁ i j₁ hi hj₁
      have hR : Δ ⊢[PRAAx] inst2 scalarBody i
          (Syn.shift (scalarData (matrix B N M) (matrix A M N) j j)) ≐
          qmul (embed (cell B₁ j₁ i)) (embed (cell A₁ i j₁)) := by
        have hsData : Syn.shift (scalarData (matrix B N M) (matrix A M N) j j) =
            scalarData (matrix B₁ N₁ M₁) (matrix A₁ M₁ N₁) j₁ j₁ := by
          simp only [A₁, B₁, M₁, N₁, j₁, Syn.shift, subst_scalarData, subst_matrix]
        rw [hsData]
        exact (scalar_body_at (Γ := Δ) (matrix B₁ N₁ M₁) (matrix A₁ M₁ N₁) j₁ j₁ i).eqTrans
          (qmul_congr hB hA)
      exact hEmb.eqTrans hR.eqSymm
    have hMat : Γ ⊢[PRAAx] _ := matMul_cell_embedding B A N M N j j hj hj
    exact hL.eqTrans hMat.eqSymm
  exact (embed_eq_iff _ _).iffMp hEmbed

/-- **Rectangular trace cyclicity**: for any `M × N` matrix `A` and `N × M` matrix `B`,
`tr(A B) = tr(B A)`. Proved by `RationalFiniteFubini.fubini` and `matMul_cell_embedding`. -/
theorem matTrace_mul_cyclic (A B M N : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul A B M N M) M ≐ matTrace (matMul B A N M N) N := by
  have hRow : Γ ⊢[PRAAx] rowFirst mulTraceTripleBody M N (pairT A B) ≐
      matTrace (matMul A B M N M) M := by
    refine sum_ext (rowSumBody mulTraceTripleBody) diagSumBody M (pairT N (pairT A B)) (matMul A B M N M) (.allI (.impI ?_))
    let A₁ := Syn.shift A
    let B₁ := Syn.shift B
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let i : PTm (n + 1) := var 0
    let Δ := lt i M₁ :: Γ.map Fm.shift
    have hs1 : Syn.shift (pairT N (pairT A B)) = pairT N₁ (pairT A₁ B₁) := by
      simp only [N₁, A₁, B₁, Syn.shift, subst_pairT]
    have hs2 : Syn.shift (matMul A B M N M) = matMul A₁ B₁ M₁ N₁ M₁ := by
      simp only [A₁, B₁, M₁, N₁, Syn.shift, subst_matMul]
    rw [hs1, hs2, RationalFiniteSum.term, RationalFiniteSum.term, inst2_diagSumBody]
    exact rationalEq_trans (rationalEq_of_eq (row_sum_at mulTraceTripleBody i N₁ (pairT A₁ B₁)))
      (row_mulTrace_eq_cell A₁ B₁ M₁ N₁ i Prf.hyp0)
  have hCol : Γ ⊢[PRAAx] columnFirst mulTraceTripleBody M N (pairT A B) ≐
      matTrace (matMul B A N M N) N := by
    refine sum_ext (columnSumBody mulTraceTripleBody) diagSumBody N (pairT M (pairT A B)) (matMul B A N M N) (.allI (.impI ?_))
    let A₁ := Syn.shift A
    let B₁ := Syn.shift B
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let j : PTm (n + 1) := var 0
    let Δ := lt j N₁ :: Γ.map Fm.shift
    have hs1 : Syn.shift (pairT M (pairT A B)) = pairT M₁ (pairT A₁ B₁) := by
      simp only [M₁, A₁, B₁, Syn.shift, subst_pairT]
    have hs2 : Syn.shift (matMul B A N M N) = matMul B₁ A₁ N₁ M₁ N₁ := by
      simp only [A₁, B₁, M₁, N₁, Syn.shift, subst_matMul]
    rw [hs1, hs2, RationalFiniteSum.term, RationalFiniteSum.term, inst2_diagSumBody]
    exact rationalEq_trans (rationalEq_of_eq (column_sum_at mulTraceTripleBody j M₁ (pairT A₁ B₁)))
      (column_mulTrace_eq_cell A₁ B₁ M₁ N₁ j Prf.hyp0)
  exact hRow.eqSymm.eqTrans ((RationalFiniteFubini.fubini mulTraceTripleBody M N (pairT A B)).eqTrans hCol)

private def vecColDotSqBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (var 0) (sndT (var 1))) (cell (fstT (var 1)) (var 0) (sndT (var 1)))

/-- Trace of a Gram matrix `Vᵀ V` is nonnegative: `0 ≤ tr(Vᵀ V)`. -/
theorem matTrace_gram_nonneg (V m r : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul (transpose V m r) V r m r) r) := by
  apply sum_nonnegative
  unfold nonnegativeRows
  refine .allI (.impI ?_)
  let V₁ := Syn.shift V
  let m₁ := Syn.shift m
  let r₁ := Syn.shift r
  let j : PTm (n + 1) := var 0
  let Δ := lt j r₁ :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j r₁ := Prf.hyp0
  have hs : Δ ⊢[PRAAx] inst2 diagSumBody j (Syn.shift (matMul (transpose V m r) V r m r)) ≐
      cell (matMul (transpose V₁ m₁ r₁) V₁ r₁ m₁ r₁) j j := by
    rw [inst2_diagSumBody]
    simp only [V₁, m₁, r₁, Syn.shift, subst_matMul, subst_transpose]
    exact .eqRefl _
  have hEmbed : Δ ⊢[PRAAx] embed (sum vecColDotSqBody m₁ (pairT V₁ j)) ≐
      embed (cell (matMul (transpose V₁ m₁ r₁) V₁ r₁ m₁ r₁) j j) := by
    have hL : Δ ⊢[PRAAx] embed (sum vecColDotSqBody m₁ (pairT V₁ j)) ≐
        scalarDot (matrix (transpose V₁ m₁ r₁) r₁ m₁) (matrix V₁ m₁ r₁) m₁ j j := by
      have hs0 : Δ ⊢[PRAAx] _ := embed_sum vecColDotSqBody m₁ (pairT V₁ j)
      refine hs0.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
      let V₂ := Syn.shift V₁
      let m₂ := Syn.shift m₁
      let r₂ := Syn.shift r₁
      let j₂ := Syn.shift j
      let i : PTm (n + 1 + 1) := var 0
      let Δ₂ := lt i m₂ :: Δ.map Fm.shift
      have hi : Δ₂ ⊢[PRAAx] lt i m₂ := Prf.hyp0
      have hj₂ : Δ₂ ⊢[PRAAx] lt j₂ r₂ := (Order.shift_lt hj).wk
      have hEntry : Δ₂ ⊢[PRAAx] inst2 vecColDotSqBody i (Syn.shift (pairT V₁ j)) ≐
          multiply (cell V₂ i j₂) (cell V₂ i j₂) := by
        have hs' : Syn.shift (pairT V₁ j) = pairT V₂ j₂ := by
          simp only [V₂, j₂, Syn.shift, subst_pairT]
        rw [hs']
        simp only [vecColDotSqBody, inst2, subst_multiply, subst_cell, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact multiply_congr (cell_congr (fst_pair _ _) (.eqRefl i) (snd_pair _ _))
          (cell_congr (fst_pair _ _) (.eqRefl i) (snd_pair _ _))
      have hEmb : Δ₂ ⊢[PRAAx] inst2 (embedBody vecColDotSqBody) i (Syn.shift (pairT V₁ j)) ≐
          qmul (embed (cell V₂ i j₂)) (embed (cell V₂ i j₂)) := by
        simp only [embedBody, inst2, subst_embed]
        rw [show Syn.subst ![i, Syn.shift (pairT V₁ j)] vecColDotSqBody =
            inst2 vecColDotSqBody i (Syn.shift (pairT V₁ j)) by rfl]
        exact (embed_congr hEntry).eqTrans (embed_multiply _ _)
      have hT : Δ₂ ⊢[PRAAx] cell (matrix (transpose V₂ m₂ r₂) r₂ m₂) j₂ i ≐
          embed (cell V₂ i j₂) :=
        (matrix_lookup (transpose V₂ m₂ r₂) r₂ m₂ j₂ i hj₂ hi).eqTrans
          (embed_congr (transpose_lookup V₂ m₂ r₂ j₂ i hj₂ hi))
      have hV : Δ₂ ⊢[PRAAx] cell (matrix V₂ m₂ r₂) i j₂ ≐ embed (cell V₂ i j₂) :=
        matrix_lookup V₂ m₂ r₂ i j₂ hi hj₂
      have hR : Δ₂ ⊢[PRAAx] inst2 scalarBody i
          (Syn.shift (scalarData (matrix (transpose V₁ m₁ r₁) r₁ m₁) (matrix V₁ m₁ r₁) j j)) ≐
          qmul (embed (cell V₂ i j₂)) (embed (cell V₂ i j₂)) := by
        have hsData : Syn.shift (scalarData (matrix (transpose V₁ m₁ r₁) r₁ m₁) (matrix V₁ m₁ r₁) j j) =
            scalarData (matrix (transpose V₂ m₂ r₂) r₂ m₂) (matrix V₂ m₂ r₂) j₂ j₂ := by
          simp only [V₂, m₂, r₂, j₂, Syn.shift, subst_scalarData, subst_matrix, subst_transpose]
        rw [hsData]
        exact (scalar_body_at (Γ := Δ₂) (matrix (transpose V₂ m₂ r₂) r₂ m₂) (matrix V₂ m₂ r₂) j₂ j₂ i).eqTrans
          (qmul_congr hT hV)
      exact hEmb.eqTrans hR.eqSymm
    have hMat : Δ ⊢[PRAAx] _ := matMul_cell_embedding (transpose V₁ m₁ r₁) V₁ r₁ m₁ r₁ j j hj hj
    exact hL.eqTrans hMat.eqSymm
  have hRat : Δ ⊢[PRAAx] rationalEq (sum vecColDotSqBody m₁ (pairT V₁ j))
      (cell (matMul (transpose V₁ m₁ r₁) V₁ r₁ m₁ r₁) j j) :=
    (embed_eq_iff _ _).iffMp hEmbed
  have hSumNN : Δ ⊢[PRAAx] rationalLE scalarZero (sum vecColDotSqBody m₁ (pairT V₁ j)) := by
    apply sum_nonnegative
    unfold nonnegativeRows
    refine .allI (.impI ?_)
    let V₂ := Syn.shift V₁
    let m₂ := Syn.shift m₁
    let j₂ := Syn.shift j
    let i : PTm (n + 1 + 1) := var 0
    let Δ₂ := lt i m₂ :: Δ.map Fm.shift
    have hs' : Syn.shift (pairT V₁ j) = pairT V₂ j₂ := by
      simp only [V₂, j₂, Syn.shift, subst_pairT]
    rw [hs']
    have he : Δ₂ ⊢[PRAAx] inst2 vecColDotSqBody i (pairT V₂ j₂) ≐
        multiply (cell V₂ i j₂) (cell V₂ i j₂) := by
      simp only [vecColDotSqBody, inst2, subst_multiply, subst_cell, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact multiply_congr (cell_congr (fst_pair _ _) (.eqRefl i) (snd_pair _ _))
        (cell_congr (fst_pair _ _) (.eqRefl i) (snd_pair _ _))
    exact rationalLE_of_rationalEq_right (rationalEq_symm (rationalEq_of_eq he)) (sq_nonneg _)
  exact rationalLE_of_rationalEq_right (rationalEq_trans hRat (rationalEq_of_eq hs.eqSymm)) hSumNN

theorem matTrace_right_gram_nonneg (V m r : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul V (transpose V m r) m r m) m) :=
  rationalLE_of_rationalEq_right (rationalEq_of_eq (matTrace_mul_cyclic (transpose V m r) V r m))
    (matTrace_gram_nonneg V m r)

/-! ## Section 3: Metric Orthogonal Projectors (`G`-Gram, `P`, `I - P`) -/

/-- The `r × r` `G`-metric Gram matrix `Vᵀ G V` of an `m × r` basis matrix `V`. -/
def metricGram (G V m r : PTm n) : PTm n :=
  matMul (matMul (transpose V m r) G r m m) V r m r

/-- The `G`-orthogonal projector `P = V (Vᵀ G V)⁻¹ Vᵀ G` onto `col(V)`. -/
def metricProjector (G V m r : PTm n) : PTm n :=
  matMul (matMul (matMul V (ratInv (metricGram G V m r) r) m r r) (transpose V m r) m r m) G m m m

/-- Complementary `G`-orthogonal projector `Q = I_m - P`. -/
def metricComplementProjector (G V m r : PTm n) : PTm n :=
  matSub (identityMat m) (metricProjector G V m r) m m

ipra_subst metricGram [subst_matMul, subst_transpose]
ipra_subst metricProjector [subst_matMul, subst_ratInv, subst_metricGram, subst_transpose]
ipra_subst metricComplementProjector [subst_matSub, subst_identityMat, subst_metricProjector]

theorem metricGram_symmetric (G V m r : PTm n) (hGsym : Γ ⊢[PRAAx] symmetric G m) :
    Γ ⊢[PRAAx] symmetric (metricGram G V m r) r := by
  have hGT : Γ ⊢[PRAAx] matEq (transpose G m m) G m m := symmetric_to_matEq_transpose hGsym
  have p1 : Γ ⊢[PRAAx] matEq (transpose (metricGram G V m r) r r)
      (matMul (transpose V m r) (transpose (matMul (transpose V m r) G r m m) r m) r m r) r r :=
    transpose_matMul (matMul (transpose V m r) G r m m) V r m r
  have p2 : Γ ⊢[PRAAx] matEq (transpose (matMul (transpose V m r) G r m m) r m)
      (matMul G V m m r) m r :=
    matEq_trans (transpose_matMul (transpose V m r) G r m m)
      (matMul_congr_matEq hGT (transpose_transpose V m r))
  have p3 : Γ ⊢[PRAAx] matEq
      (matMul (transpose V m r) (matMul G V m m r) r m r)
      (metricGram G V m r) r r :=
    matEq_symm (matMul_assoc (transpose V m r) G V r m m r)
  exact RationalPositiveDefiniteInverse.symmetric_of_matEq_transpose
    (matEq_trans p1 (matEq_trans (matMul_congr_right (transpose V m r) r m r p2) p3))

theorem matTrace_metric_gram_nonneg (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (metricGram G V m r) r) := by
  apply sum_nonnegative
  unfold nonnegativeRows
  refine .allI (.impI ?_)
  let G₁ := Syn.shift G
  let V₁ := Syn.shift V
  let m₁ := Syn.shift m
  let r₁ := Syn.shift r
  let j : PTm (n + 1) := var 0
  let Δ := lt j r₁ :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j r₁ := Prf.hyp0
  have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
    simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_symmetric]
      using hGsym.shift.wk
  have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
    simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_positivePivots]
      using hGpos.shift.wk
  let K₁ := metricGram G₁ V₁ m₁ r₁
  let ej := stdBasisVec r₁ j
  let vj := matMul V₁ ej m₁ r₁ one
  have hDiag : Δ ⊢[PRAAx] rationalEq (quadForm K₁ ej r₁) (cell K₁ j j) :=
    bilinearForm_stdBasisVec K₁ r₁ j j hj hj
  have hQuadEq : Δ ⊢[PRAAx] rationalEq (quadForm G₁ vj m₁) (quadForm K₁ ej r₁) := by
    have p1 : Δ ⊢[PRAAx] matEq (matMul (transpose vj m₁ one) G₁ one m₁ m₁)
        (matMul (transpose ej r₁ one) (matMul (transpose V₁ m₁ r₁) G₁ r₁ m₁ m₁) one r₁ m₁) one m₁ := by
      have t1 : Δ ⊢[PRAAx] _ := matMul_congr_left G₁ one m₁ m₁ (transpose_matMul V₁ ej m₁ r₁ one)
      exact matEq_trans t1 (matMul_assoc (transpose ej r₁ one) (transpose V₁ m₁ r₁) G₁ one r₁ m₁ m₁)
    have p2 : Δ ⊢[PRAAx] matEq
        (matMul (matMul (transpose vj m₁ one) G₁ one m₁ m₁) vj one m₁ one)
        (matMul (matMul (transpose ej r₁ one) K₁ one r₁ r₁) ej one r₁ one) one one := by
      have q1 : Δ ⊢[PRAAx] _ := matMul_congr_left vj one m₁ one p1
      have q2 : Δ ⊢[PRAAx] _ := matMul_assoc
        (matMul (transpose ej r₁ one) (matMul (transpose V₁ m₁ r₁) G₁ r₁ m₁ m₁) one r₁ m₁)
        V₁ ej one m₁ r₁ one
      have q3 : Δ ⊢[PRAAx] _ := matMul_congr_left ej one r₁ one
        (matMul_assoc (transpose ej r₁ one) (matMul (transpose V₁ m₁ r₁) G₁ r₁ m₁ m₁) V₁ one r₁ m₁ r₁)
      exact matEq_trans q1 (matEq_trans (matEq_symm q2) q3)
    exact matEq_at p2 zero_lt_one zero_lt_one
  have hs : Δ ⊢[PRAAx] inst2 diagSumBody j (Syn.shift (metricGram G V m r)) ≐ cell K₁ j j := by
    rw [inst2_diagSumBody]
    simp only [K₁, G₁, V₁, m₁, r₁, Syn.shift, subst_metricGram]
    exact .eqRefl _
  have hNN : Δ ⊢[PRAAx] rationalLE scalarZero (quadForm G₁ vj m₁) :=
    quadForm_nonneg G₁ vj m₁ hGsym₁ hGpos₁
  exact rationalLE_of_rationalEq_right (rationalEq_trans hQuadEq (rationalEq_trans hDiag (rationalEq_of_eq hs.eqSymm))) hNN

theorem metricProjector_mul_V (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matEq (matMul (metricProjector G V m r) V m m r) V m r := by
  let K := metricGram G V m r
  let Kinv := ratInv K r
  have s1 : Γ ⊢[PRAAx] matEq (matMul (metricProjector G V m r) V m m r)
      (matMul (matMul (matMul V Kinv m r r) (transpose V m r) m r m) (matMul G V m m r) m m r) m r :=
    matMul_assoc (matMul (matMul V Kinv m r r) (transpose V m r) m r m) G V m m m r
  have s2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul V Kinv m r r) (transpose V m r) m r m) (matMul G V m m r) m m r)
      (matMul (matMul V Kinv m r r) K m r r) m r :=
    matEq_trans (matMul_assoc (matMul V Kinv m r r) (transpose V m r) (matMul G V m m r) m r m r)
      (matMul_congr_right (matMul V Kinv m r r) m r r
        (matEq_symm (matMul_assoc (transpose V m r) G V r m m r)))
  have s3 : Γ ⊢[PRAAx] matEq (matMul (matMul V Kinv m r r) K m r r) V m r :=
    matEq_trans (matMul_assoc V Kinv K m r r r)
      (matEq_trans (matMul_congr_right V m r r (ratInv_mul_left K r hGramNZ)) (matMul_id_right V m r))
  exact matEq_trans s1 (matEq_trans s2 s3)

theorem metricProjector_idempotent (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul P P m m m) P m m := by
  intro P
  let Kinv := ratInv (metricGram G V m r) r
  let R := matMul (transpose V m r) G r m m
  have hP : Γ ⊢[PRAAx] matEq P (matMul (matMul V Kinv m r r) R m r m) m m :=
    matMul_assoc (matMul V Kinv m r r) (transpose V m r) G m r m m
  have s1 : Γ ⊢[PRAAx] matEq (matMul P P m m m)
      (matMul P (matMul (matMul V Kinv m r r) R m r m) m m m) m m :=
    matMul_congr_right P m m m hP
  have s2 : Γ ⊢[PRAAx] matEq
      (matMul P (matMul (matMul V Kinv m r r) R m r m) m m m)
      (matMul (matMul (matMul P V m m r) Kinv m r r) R m r m) m m :=
    matEq_trans (matEq_symm (matMul_assoc P (matMul V Kinv m r r) R m m r m))
      (matMul_congr_left R m r m (matEq_symm (matMul_assoc P V Kinv m m r r)))
  have s3 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul P V m m r) Kinv m r r) R m r m) P m m :=
    matEq_trans
      (matMul_congr_left R m r m (matMul_congr_left Kinv m r r (metricProjector_mul_V G V m r hGramNZ)))
      (matEq_symm hP)
  exact matEq_trans s1 (matEq_trans s2 s3)

theorem metricProjector_complement_zero (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    let Q := metricComplementProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul P Q m m m) (zeroMat m m) m m ⋏
      matEq (matMul Q P m m m) (zeroMat m m) m m := by
  intro P Q
  have hId := metricProjector_idempotent G V m r hGramNZ
  have hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) (zeroMat m m) m m := by
    have d1 : Γ ⊢[PRAAx] matEq (matMul P Q m m m)
        (matSub (matMul P (identityMat m) m m m) (matMul P P m m m) m m) m m :=
      matMul_sub_right P (identityMat m) P m m m
    have d2 : Γ ⊢[PRAAx] matEq (matSub (matMul P (identityMat m) m m m) (matMul P P m m m) m m)
        (matSub P P m m) m m :=
      matSub_congr_matEq (matMul_id_right P m m) hId
    exact matEq_trans d1 (matEq_trans d2 (matSub_self P m m))
  have hQP : Γ ⊢[PRAAx] matEq (matMul Q P m m m) (zeroMat m m) m m := by
    have d1 : Γ ⊢[PRAAx] matEq (matMul Q P m m m)
        (matSub (matMul (identityMat m) P m m m) (matMul P P m m m) m m) m m :=
      matMul_sub_left (identityMat m) P P m m m
    have d2 : Γ ⊢[PRAAx] matEq (matSub (matMul (identityMat m) P m m m) (matMul P P m m m) m m)
        (matSub P P m m) m m :=
      matSub_congr_matEq (matMul_id_left P m m) hId
    exact matEq_trans d1 (matEq_trans d2 (matSub_self P m m))
  exact .andI hPQ hQP

theorem metricComplement_idempotent (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let Q := metricComplementProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul Q Q m m m) Q m m := by
  intro Q
  let P := metricProjector G V m r
  have hQP0 := (metricProjector_complement_zero G V m r hGramNZ).andE₂
  have d1 : Γ ⊢[PRAAx] matEq (matMul Q Q m m m)
      (matSub (matMul Q (identityMat m) m m m) (matMul Q P m m m) m m) m m :=
    matMul_sub_right Q (identityMat m) P m m m
  have d2 : Γ ⊢[PRAAx] matEq (matSub (matMul Q (identityMat m) m m m) (matMul Q P m m m) m m)
      (matSub Q (zeroMat m m) m m) m m :=
    matSub_congr_matEq (matMul_id_right Q m m) hQP0
  exact matEq_trans d1 (matEq_trans d2 (matSub_zero_right Q m m))

theorem metricComplement_mul_V (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matEq (matMul (metricComplementProjector G V m r) V m m r) (zeroMat m r) m r := by
  let P := metricProjector G V m r
  have d1 : Γ ⊢[PRAAx] matEq (matMul (metricComplementProjector G V m r) V m m r)
      (matSub (matMul (identityMat m) V m m r) (matMul P V m m r) m r) m r :=
    matMul_sub_left (identityMat m) P V m m r
  have d2 : Γ ⊢[PRAAx] matEq (matSub (matMul (identityMat m) V m m r) (matMul P V m m r) m r)
      (matSub V V m r) m r :=
    matSub_congr_matEq (matMul_id_left V m r) (metricProjector_mul_V G V m r hGramNZ)
  exact matEq_trans d1 (matEq_trans d2 (matSub_self V m r))

theorem metricProjector_self_adjoint (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul G P m m m) (matMul (transpose P m m) G m m m) m m := by
  intro P
  let K := metricGram G V m r
  let Kinv := ratInv K r
  have hKsym : Γ ⊢[PRAAx] symmetric K r := metricGram_symmetric G V m r hGsym
  have hKinvSym : Γ ⊢[PRAAx] matEq (transpose Kinv r r) Kinv r r :=
    symmetric_to_matEq_transpose (ratInv_symmetric K r hKsym hGramNZ)
  have hGT : Γ ⊢[PRAAx] matEq (transpose G m m) G m m := symmetric_to_matEq_transpose hGsym
  let M := matMul (matMul V Kinv m r r) (transpose V m r) m r m
  have hMT : Γ ⊢[PRAAx] matEq (transpose M m m) M m m := by
    have t1 : Γ ⊢[PRAAx] matEq (transpose M m m)
        (matMul V (transpose (matMul V Kinv m r r) m r) m r m) m m :=
      matEq_trans (transpose_matMul (matMul V Kinv m r r) (transpose V m r) m r m)
        (matMul_congr_left _ m r m (transpose_transpose V m r))
    have t2 : Γ ⊢[PRAAx] matEq (transpose (matMul V Kinv m r r) m r)
        (matMul Kinv (transpose V m r) r r m) r m :=
      matEq_trans (transpose_matMul V Kinv m r r) (matMul_congr_left (transpose V m r) r r m hKinvSym)
    have t3 : Γ ⊢[PRAAx] matEq (matMul V (matMul Kinv (transpose V m r) r r m) m r m) M m m :=
      matEq_symm (matMul_assoc V Kinv (transpose V m r) m r r m)
    exact matEq_trans t1 (matEq_trans (matMul_congr_right V m r m t2) t3)
  have hPT : Γ ⊢[PRAAx] matEq (transpose P m m) (matMul G M m m m) m m :=
    matEq_trans (transpose_matMul M G m m m) (matMul_congr_matEq hGT hMT)
  exact matEq_symm (matEq_trans (matMul_congr_left G m m m hPT)
    (matMul_assoc G M G m m m m))

theorem metricComplement_self_adjoint (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let Q := metricComplementProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul G Q m m m) (matMul (transpose Q m m) G m m m) m m := by
  intro Q
  let P := metricProjector G V m r
  have hSA := metricProjector_self_adjoint G V m r hGsym hGramNZ
  have hL : Γ ⊢[PRAAx] matEq (matMul G Q m m m)
      (matSub G (matMul G P m m m) m m) m m :=
    matEq_trans (matMul_sub_right G (identityMat m) P m m m)
      (matSub_congr_matEq (matMul_id_right G m m) (matEq_refl _ m m))
  have hQT : Γ ⊢[PRAAx] matEq (transpose Q m m) (matSub (identityMat m) (transpose P m m) m m) m m :=
    matEq_trans (transpose_matSub (identityMat m) P m m)
      (matSub_congr_matEq (transpose_identityMat m) (matEq_refl _ m m))
  have hR : Γ ⊢[PRAAx] matEq (matMul (transpose Q m m) G m m m)
      (matSub G (matMul (transpose P m m) G m m m) m m) m m :=
    matEq_trans (matMul_congr_left G m m m hQT)
      (matEq_trans (matMul_sub_left (identityMat m) (transpose P m m) G m m m)
        (matSub_congr_matEq (matMul_id_left G m m) (matEq_refl _ m m)))
  exact matEq_trans hL (matEq_trans (matSub_congr_matEq (matEq_refl G m m) hSA) (matEq_symm hR))

theorem metricProjector_trace (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matTrace (metricProjector G V m r) m ≐ natCode r := by
  let K := metricGram G V m r
  let Kinv := ratInv K r
  let A := matMul V Kinv m r r
  let B := matMul (transpose V m r) G r m m
  have hSplit : Γ ⊢[PRAAx] matEq (metricProjector G V m r) (matMul A B m r m) m m :=
    matMul_assoc A (transpose V m r) G m r m m
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul A B m r m) m ≐ matTrace (matMul B A r m r) r :=
    matTrace_mul_cyclic A B m r
  have hBA : Γ ⊢[PRAAx] matEq (matMul B A r m r) (identityMat r) r r :=
    matEq_trans (matEq_symm (matMul_assoc B V Kinv r m r r))
      (ratInv_mul_right K r hGramNZ)
  exact (matTrace_congr_matEq hSplit).eqTrans
    (hCyc.eqTrans ((matTrace_congr_matEq hBA).eqTrans (matTrace_id r)))

theorem metricComplement_trace (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matTrace (metricComplementProjector G V m r) m ≐ subtract (natCode m) (natCode r) :=
  (matTrace_sub (identityMat m) (metricProjector G V m r) m).eqTrans
    (RationalDivision.subtract_congr (matTrace_id m) (metricProjector_trace G V m r hGramNZ))

private theorem quadForm_add_split (H p q m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm H (matAdd p q m one) m)
      (add (add (quadForm H p m) (bilinearForm H p q m))
        (add (bilinearForm H q p m) (quadForm H q m))) := by
  let pq := matAdd p q m one
  have hT : Γ ⊢[PRAAx] matEq (matMul (transpose pq m one) H one m m)
      (matAdd (matMul (transpose p m one) H one m m) (matMul (transpose q m one) H one m m) one m) one m :=
    matEq_trans (matMul_congr_left H one m m (transpose_matAdd p q m one))
      (matMul_add_left (transpose p m one) (transpose q m one) H one m m)
  have hM : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose pq m one) H one m m) pq one m one)
      (matAdd
        (matAdd (matMul (matMul (transpose p m one) H one m m) p one m one)
          (matMul (matMul (transpose p m one) H one m m) q one m one) one one)
        (matAdd (matMul (matMul (transpose q m one) H one m m) p one m one)
          (matMul (matMul (transpose q m one) H one m m) q one m one) one one)
        one one) one one := by
    have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left pq one m one hT
    have s2 : Γ ⊢[PRAAx] _ := matMul_add_left
      (matMul (transpose p m one) H one m m) (matMul (transpose q m one) H one m m) pq one m one
    have s3 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq
      (matMul_add_right (matMul (transpose p m one) H one m m) p q one m one)
      (matMul_add_right (matMul (transpose q m one) H one m m) p q one m one)
    exact matEq_trans s1 (matEq_trans s2 s3)
  have hCell := matEq_at hM zero_lt_one zero_lt_one
  let M₁ := matAdd (matMul (matMul (transpose p m one) H one m m) p one m one)
    (matMul (matMul (transpose p m one) H one m m) q one m one) one one
  let M₂ := matAdd (matMul (matMul (transpose q m one) H one m m) p one m one)
    (matMul (matMul (transpose q m one) H one m m) q one m one) one one
  have hAddOuter : Γ ⊢[PRAAx] cell (matAdd M₁ M₂ one one) zero zero ≐
      add (cell M₁ zero zero) (cell M₂ zero zero) :=
    matAdd_at M₁ M₂ one one zero zero zero_lt_one zero_lt_one
  have hAddL : Γ ⊢[PRAAx] cell M₁ zero zero ≐ add (quadForm H p m) (bilinearForm H p q m) :=
    matAdd_at _ _ one one zero zero zero_lt_one zero_lt_one
  have hAddR : Γ ⊢[PRAAx] cell M₂ zero zero ≐ add (bilinearForm H q p m) (quadForm H q m) :=
    matAdd_at _ _ one one zero zero zero_lt_one zero_lt_one
  exact rationalEq_trans hCell (rationalEq_of_eq (hAddOuter.eqTrans (add_congr hAddL hAddR)))

/-- **Metric Pythagoras identity**: for any `m × 1` vector `u`, writing `p = P u` and `q = Q u`,
`uᵀ G u = pᵀ G p + qᵀ G q`. -/
theorem metricProjector_pythagoras (G V u m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    let Q := metricComplementProjector G V m r
    let p := matMul P u m m one
    let q := matMul Q u m m one
    Γ ⊢[PRAAx] rationalEq (quadForm G u m) (add (quadForm G p m) (quadForm G q m)) := by
  intro P Q p q
  have hSum : Γ ⊢[PRAAx] matEq u (matAdd p q m one) m one := by
    have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left u m m one
      (matEq_symm (matEq_trans (matAdd_comm P Q m m) (matAdd_sub_cancel (identityMat m) P m m)))
    have s3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left u m one)
    exact matEq_trans s3 (matEq_trans s1 (matMul_add_left P Q u m m one))
  have hQuadU : Γ ⊢[PRAAx] rationalEq (quadForm G u m) (quadForm G (matAdd p q m one) m) := by
    have m1 : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose u m one) G one m m) u one m one)
        (matMul (matMul (transpose (matAdd p q m one) m one) G one m m) (matAdd p q m one) one m one)
        one one :=
      matMul_congr_matEq (matMul_congr_left G one m m (transpose_congr_matEq hSum)) hSum
    exact matEq_at m1 zero_lt_one zero_lt_one
  have cross_zero : ∀ A B : PTm n,
      (Γ ⊢[PRAAx] matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m) →
      (Γ ⊢[PRAAx] matEq (matMul A B m m m) (zeroMat m m) m m) →
      (Γ ⊢[PRAAx] rationalEq (bilinearForm G (matMul A u m m one) (matMul B u m m one) m) scalarZero) := by
    intro A B hSA hAB
    have m1 : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose (matMul A u m m one) m one) G one m m) (matMul B u m m one) one m one)
        (zeroMat one one) one one := by
      have t1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul B u m m one) one m one
        (matMul_congr_left G one m m (transpose_matMul A u m m one))
      have t2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul B u m m one) one m one
        (matMul_assoc (transpose u m one) (transpose A m m) G one m m m)
      have t3 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul B u m m one) one m one
        (matMul_congr_right (transpose u m one) one m m (matEq_symm hSA))
      -- Associativity directly: ((uᵀ (G A)) (B u)) = uᵀ (G ((A B) u))
      have a1 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose u m one) (matMul G A m m m) (matMul B u m m one) one m m one
      have a2 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose u m one) one m one
        (matMul_assoc G A (matMul B u m m one) m m m one)
      have a3 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose u m one) one m one
        (matMul_congr_right G m m one (matEq_symm (matMul_assoc A B u m m m one)))
      have a4 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose u m one) one m one
        (matMul_congr_right G m m one
          (matEq_trans (matMul_congr_left u m m one hAB) (matMul_zero_left m m one u)))
      have a5 : Γ ⊢[PRAAx] _ := matEq_trans
        (matMul_congr_right (transpose u m one) one m one (matMul_zero_right m m one G))
        (matMul_zero_right one m one (transpose u m one))
      exact matEq_trans t1 (matEq_trans t2 (matEq_trans t3 (matEq_trans a1 (matEq_trans a2 (matEq_trans a3 (matEq_trans a4 a5))))))
    exact rationalEq_trans (matEq_at m1 zero_lt_one zero_lt_one)
      (rationalEq_of_eq (zeroMat_at one one zero zero zero_lt_one zero_lt_one))
  have hPQ0 := metricProjector_complement_zero G V m r hGramNZ
  have hpq : Γ ⊢[PRAAx] rationalEq (bilinearForm G p q m) scalarZero :=
    cross_zero P Q (metricProjector_self_adjoint G V m r hGsym hGramNZ) hPQ0.andE₁
  have hqp : Γ ⊢[PRAAx] rationalEq (bilinearForm G q p m) scalarZero :=
    cross_zero Q P (metricComplement_self_adjoint G V m r hGsym hGramNZ) hPQ0.andE₂
  have hSplit : Γ ⊢[PRAAx] _ := quadForm_add_split G p q m
  have hL : Γ ⊢[PRAAx] rationalEq (add (quadForm G p m) (bilinearForm G p q m)) (quadForm G p m) :=
    rationalEq_trans (rationalEq_add_congr (rationalEq_refl _) hpq)
      (rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _))
  have hR : Γ ⊢[PRAAx] rationalEq (add (bilinearForm G q p m) (quadForm G q m)) (quadForm G q m) :=
    rationalEq_trans (rationalEq_add_congr hqp (rationalEq_refl _))
      (rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _))
  exact rationalEq_trans hQuadU (rationalEq_trans hSplit (rationalEq_add_congr hL hR))

/-- **Metric projector energy contraction**: `quadForm G (P u) m ≤ quadForm G u m`. -/
theorem metricProjector_energy_le (G V u m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul P u m m one) m) (quadForm G u m) := by
  intro P
  let Q := metricComplementProjector G V m r
  let p := matMul P u m m one
  let q := matMul Q u m m one
  have hQnn : Γ ⊢[PRAAx] rationalLE scalarZero (quadForm G q m) := quadForm_nonneg G q m hGsym hGpos
  have hLe : Γ ⊢[PRAAx] rationalLE (add (quadForm G p m) scalarZero) (add (quadForm G p m) (quadForm G q m)) :=
    add_monotone (quadForm G p m) (quadForm G p m) scalarZero (quadForm G q m) (reflexive _) hQnn
  have hP0 : Γ ⊢[PRAAx] rationalEq (add (quadForm G p m) scalarZero) (quadForm G p m) :=
    rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)
  exact rationalLE_of_rationalEq hP0 (rationalEq_symm (metricProjector_pythagoras G V u m r hGsym hGramNZ)) hLe

/-! ## Section 4: Metric `G`-Adjoint & Self-Adjoint Square Trace Positivity -/

/-- The `G`-metric adjoint `A* := G⁻¹ Aᵀ G` satisfying `⟨A u, v⟩_G = ⟨u, A* v⟩_G`. -/
def metricAdjoint (G A m : PTm n) : PTm n :=
  matMul (matMul (ratInv G m) (transpose A m m) m m m) G m m m

ipra_subst metricAdjoint [subst_matMul, subst_ratInv, subst_transpose]

theorem metricAdjoint_invol (G A m : PTm n) (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G (metricAdjoint G A m) m) A m m := by
  have hGT : Γ ⊢[PRAAx] matEq (transpose G m m) G m m := symmetric_to_matEq_transpose hGsym
  have hGinvSym : Γ ⊢[PRAAx] matEq (transpose (ratInv G m) m m) (ratInv G m) m m :=
    symmetric_to_matEq_transpose (ratInv_symmetric G m hGsym hGnz)
  let Ginv := ratInv G m
  have hT1 : Γ ⊢[PRAAx] matEq (transpose (metricAdjoint G A m) m m)
      (matMul G (matMul A Ginv m m m) m m m) m m := by
    have p1 : Γ ⊢[PRAAx] _ := transpose_matMul (matMul Ginv (transpose A m m) m m m) G m m m
    have p2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul Ginv (transpose A m m) m m m)
      (matMul_congr_matEq (transpose_transpose A m m) hGinvSym)
    exact matEq_trans p1 (matMul_congr_matEq hGT p2)
  have h1 : Γ ⊢[PRAAx] _ := matMul_congr_left G m m m
    (matMul_congr_right Ginv m m m hT1)
  have h2 : Γ ⊢[PRAAx] matEq (matMul (matMul Ginv (matMul G (matMul A Ginv m m m) m m m) m m m) G m m m)
      (matMul (matMul A Ginv m m m) G m m m) m m :=
    matMul_congr_left G m m m
      (matEq_trans (matEq_symm (matMul_assoc Ginv G (matMul A Ginv m m m) m m m m))
        (matEq_trans (matMul_congr_left _ m m m (ratInv_mul_left G m hGnz)) (matMul_id_left _ m m)))
  have h3 : Γ ⊢[PRAAx] matEq (matMul (matMul A Ginv m m m) G m m m) A m m :=
    matEq_trans (matMul_assoc A Ginv G m m m m)
      (matEq_trans (matMul_congr_right A m m m (ratInv_mul_left G m hGnz)) (matMul_id_right A m m))
  exact matEq_trans h1 (matEq_trans h2 h3)

theorem metricAdjoint_mul (G A B m : PTm n) (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G (matMul A B m m m) m)
      (matMul (metricAdjoint G B m) (metricAdjoint G A m) m m m) m m := by
  let Ginv := ratInv G m
  have hL : Γ ⊢[PRAAx] matEq (metricAdjoint G (matMul A B m m m) m)
      (matMul (matMul Ginv (matMul (transpose B m m) (transpose A m m) m m m) m m m) G m m m) m m :=
    matMul_congr_left G m m m (matMul_congr_right Ginv m m m (transpose_matMul A B m m m))
  have hMid : Γ ⊢[PRAAx] matEq
      (matMul (matMul Ginv (matMul (transpose B m m) (transpose A m m) m m m) m m m) G m m m)
      (matMul (matMul (matMul Ginv (transpose B m m) m m m) (matMul G Ginv m m m) m m m)
        (matMul (transpose A m m) G m m m) m m m) m m := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_congr_left G m m m
      (matEq_symm (matMul_assoc Ginv (transpose B m m) (transpose A m m) m m m m))
    have a2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul Ginv (transpose B m m) m m m) (transpose A m m) G m m m m
    have a3 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul (transpose A m m) G m m m) m m m
      (matEq_symm (matMul_id_right (matMul Ginv (transpose B m m) m m m) m m))
    have a4 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul (transpose A m m) G m m m) m m m
      (matMul_congr_right (matMul Ginv (transpose B m m) m m m) m m m
        (matEq_symm (ratInv_mul_right G m hGnz)))
    exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 a4))
  have hR : Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul Ginv (transpose B m m) m m m) (matMul G Ginv m m m) m m m)
        (matMul (transpose A m m) G m m m) m m m)
      (matMul (metricAdjoint G B m) (metricAdjoint G A m) m m m) m m := by
    have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul (transpose A m m) G m m m) m m m
      (matEq_symm (matMul_assoc (matMul Ginv (transpose B m m) m m m) G Ginv m m m m))
    have s2 : Γ ⊢[PRAAx] _ := matMul_assoc (metricAdjoint G B m) Ginv (matMul (transpose A m m) G m m m) m m m m
    have s3 : Γ ⊢[PRAAx] _ := matMul_congr_right (metricAdjoint G B m) m m m
      (matEq_symm (matMul_assoc Ginv (transpose A m m) G m m m m))
    exact matEq_trans s1 (matEq_trans s2 s3)
  exact matEq_trans hL (matEq_trans hMid hR)

theorem metricAdjoint_eq_of_self_adjoint (G A m : PTm n)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hSA : Γ ⊢[PRAAx] matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G A m) A m m := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_assoc (ratInv G m) (transpose A m m) G m m m m
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right (ratInv G m) m m m (matEq_symm hSA)
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (ratInv G m) G A m m m m)
  have p4 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left A m m m (ratInv_mul_left G m hGnz))
    (matMul_id_left A m m)
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))

theorem metricAdjoint_projector (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] matEq (metricAdjoint G P m) P m m :=
  metricAdjoint_eq_of_self_adjoint G _ m hGnz (metricProjector_self_adjoint G V m r hGsym hGramNZ)

private def matSqRowBody : PTm 2 :=
  multiply (cell (fstT (var 1)) (sndT (var 1)) (var 0)) (cell (fstT (var 1)) (var 0) (sndT (var 1)))

private theorem weight_at_positive (H m k : PTm n) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] positive (entry (weightList pivotWeight m (pairT H m)) k) := by
  have hPW := positive_pivots_weights H m hPos
  have hkPW : Γ ⊢[PRAAx] le one (inst2 pivotWeight k (pairT H m)) := by
    have hallE : Γ ⊢[PRAAx] lt k m ⟶ le one (inst2 pivotWeight k (pairT H m)) := by
      simpa only [positiveWeights, Fm.subst_imp, subst_lt, subst_le, subst_inst2, subst_one',
        subst_pairT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hPW.allE k
    exact hallE.impE hk
  have hPosNC : Γ ⊢[PRAAx] positive (natCode (inst2 pivotWeight k (pairT H m))) := by
    have hr := GaussianRationalSyntheticBounds.natCode_represents (Γ := Γ) (inst2 pivotWeight k (pairT H m))
    let num := RationalSupMetric.numeratorOf (natCode (inst2 pivotWeight k (pairT H m)))
    let d := RationalSupMetric.denominatorOf (natCode (inst2 pivotWeight k (pairT H m)))
    have he := ZT.toZ_eq hr
    have hNat : Γ ⊢[PRAAx] num.pos ≐ num.neg + inst2 pivotWeight k (pairT H m) * d := by
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at he
      simp only [ZT.toZ] at he
      apply deriveNat
      simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
      linear_combination -he
    have hP1 : Γ ⊢[PRAAx] le one (inst2 pivotWeight k (pairT H m) * d) :=
      RationalAlgebra.positive_product hkPW (denominator_positive _)
    ipra_le sl hP1 with natEq hNat
  exact positive_congr (weight_read pivotWeight m (pairT H m) k hk).eqSymm hPosNC

private theorem mul_div_mul_eq (a w b : PTm n) :
    Γ ⊢[PRAAx] multiply a (divide (multiply w a) b) ≐
      multiply (divide w b) (multiply a a) := by
  have r1 : Γ ⊢[PRAAx] _ := represents_multiply a (divide (multiply w a) b) _ _ _ _
    (represents_self a)
    (represents_multiply (multiply w a) (RationalDivision.reciprocal b) _ _ _ _
      (represents_multiply w a _ _ _ _ (represents_self w) (represents_self a))
      (represents_self _))
  have r2 : Γ ⊢[PRAAx] _ := represents_multiply (divide w b) (multiply a a) _ _ _ _
    (represents_multiply w (RationalDivision.reciprocal b) _ _ _ _
      (represents_self w) (represents_self _))
    (represents_multiply a a _ _ _ _ (represents_self a) (represents_self a))
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _) r1 r2
    (by ipra_pos with [denominator_positive a, denominator_positive w, denominator_positive (RationalDivision.reciprocal b)])
    (by ipra_pos with [denominator_positive a, denominator_positive w, denominator_positive (RationalDivision.reciprocal b)]) ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  ring

/-- **Trace positivity of the square of a `G`-self-adjoint matrix**:
if `G` is symmetric with positive Schur pivots and `G A = Aᵀ G`, then `0 ≤ tr(A²)`.
Proved without square roots via `G = Lᵀ D L`, similarity `B = L A L⁻¹`, `D B = Bᵀ D`,
and `B_{i,j} B_{j,i} = (d_i / d_j) B_{i,j}² ≥ 0`. -/
theorem matTrace_self_adjoint_sq_nonneg (G A m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hSA : Γ ⊢[PRAAx] matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul A A m m m) m) := by
  let L := scaledFactor G m
  let Linv := ratInv L m
  let D := metric pivotWeight m (pairT G m)
  let W := weightList pivotWeight m (pairT G m)
  let B := matMul (matMul L A m m m) Linv m m m
  have hLnz : Γ ⊢[PRAAx] nonzero (determinant L m) := positive_pivots_factor_nonzero G m hGsym hGpos
  have hFac : Γ ⊢[PRAAx] matEq G (matMul (matMul (transpose L m m) D m m m) L m m m) m m :=
    pd_factor_matEq G m hGsym hGpos
  -- Step 1: `tr(A²) = tr(B²)` by cyclicity
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul B B m m m) m ≐ matTrace (matMul A A m m m) m := by
    have hBB : Γ ⊢[PRAAx] matEq (matMul B B m m m)
        (matMul L (matMul (matMul A A m m m) Linv m m m) m m m) m m := by
      have s1 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul L A m m m) Linv B m m m m
      have s2 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul L A m m m) m m m
        (matEq_trans (matEq_symm (matMul_assoc Linv (matMul L A m m m) Linv m m m m))
          (matMul_congr_left Linv m m m
            (matEq_trans (matEq_symm (matMul_assoc Linv L A m m m m))
              (matEq_trans (matMul_congr_left A m m m (ratInv_mul_left L m hLnz))
                (matMul_id_left A m m)))))
      have s3 : Γ ⊢[PRAAx] _ := matMul_assoc L A (matMul A Linv m m m) m m m m
      have s4 : Γ ⊢[PRAAx] _ := matMul_congr_right L m m m
        (matEq_symm (matMul_assoc A A Linv m m m m))
      exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4))
    have hCycle : Γ ⊢[PRAAx] matTrace (matMul L (matMul (matMul A A m m m) Linv m m m) m m m) m ≐
        matTrace (matMul (matMul (matMul A A m m m) Linv m m m) L m m m) m :=
      matTrace_mul_cyclic L (matMul (matMul A A m m m) Linv m m m) m m
    have hId : Γ ⊢[PRAAx] matEq (matMul (matMul (matMul A A m m m) Linv m m m) L m m m)
        (matMul A A m m m) m m :=
      matEq_trans (matMul_assoc (matMul A A m m m) Linv L m m m m)
        (matEq_trans (matMul_congr_right _ m m m (ratInv_mul_left L m hLnz))
          (matMul_id_right (matMul A A m m m) m m))
    exact (matTrace_congr_matEq hBB).eqTrans (hCycle.eqTrans (matTrace_congr_matEq hId))
  -- Step 2: `D B = Bᵀ D`
  have hDB : Γ ⊢[PRAAx] matEq (matMul D B m m m) (matMul (transpose B m m) D m m m) m m := by
    let LinvT := transpose Linv m m
    have hLLT : Γ ⊢[PRAAx] matEq (matMul LinvT (transpose L m m) m m m) (identityMat m) m m :=
      matEq_trans (matEq_symm (transpose_matMul L Linv m m m))
        (matEq_trans (transpose_congr_matEq (ratInv_mul_right L m hLnz)) (transpose_identityMat m))
    have hBT : Γ ⊢[PRAAx] matEq (transpose B m m)
        (matMul LinvT (matMul (transpose A m m) (transpose L m m) m m m) m m m) m m := by
      have p1 : Γ ⊢[PRAAx] _ := transpose_matMul (matMul L A m m m) Linv m m m
      have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right LinvT m m m (transpose_matMul L A m m m)
      exact matEq_trans p1 p2
    have hMid : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose L m m) D m m m) B m m m)
        (matMul (transpose L m m) (matMul (transpose B m m) D m m m) m m m) m m := by
      have l1 : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose L m m) D m m m) B m m m)
          (matMul (matMul G A m m m) Linv m m m) m m := by
        have e1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul (transpose L m m) D m m m) (matMul L A m m m) Linv m m m m)
        have e2 : Γ ⊢[PRAAx] _ := matMul_congr_left Linv m m m
          (matEq_symm (matMul_assoc (matMul (transpose L m m) D m m m) L A m m m m))
        have e3 : Γ ⊢[PRAAx] _ := matMul_congr_left Linv m m m
          (matMul_congr_left A m m m (matEq_symm hFac))
        exact matEq_trans e1 (matEq_trans e2 e3)
      have l2 : Γ ⊢[PRAAx] matEq (matMul (matMul G A m m m) Linv m m m)
          (matMul (matMul (transpose A m m) G m m m) Linv m m m) m m :=
        matMul_congr_left Linv m m m hSA
      have l3 : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose A m m) G m m m) Linv m m m)
          (matMul (matMul (transpose A m m) (transpose L m m) m m m) D m m m) m m := by
        have f1 : Γ ⊢[PRAAx] _ := matMul_congr_left Linv m m m
          (matEq_trans (matMul_congr_right (transpose A m m) m m m hFac)
            (matEq_symm (matMul_assoc (transpose A m m) (matMul (transpose L m m) D m m m) L m m m m)))
        have f2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul (transpose A m m) (matMul (transpose L m m) D m m m) m m m) L Linv m m m m
        have f3 : Γ ⊢[PRAAx] _ := matEq_trans
          (matMul_congr_right (matMul (transpose A m m) (matMul (transpose L m m) D m m m) m m m) m m m
            (ratInv_mul_right L m hLnz))
          (matMul_id_right (matMul (transpose A m m) (matMul (transpose L m m) D m m m) m m m) m m)
        have f4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose A m m) (transpose L m m) D m m m m)
        exact matEq_trans f1 (matEq_trans f2 (matEq_trans f3 f4))
      have r1 : Γ ⊢[PRAAx] matEq (matMul (transpose L m m) (matMul (transpose B m m) D m m m) m m m)
          (matMul (matMul (transpose A m m) (transpose L m m) m m m) D m m m) m m := by
        have g1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose L m m) (transpose B m m) D m m m m)
        have g2 : Γ ⊢[PRAAx] _ := matMul_congr_left D m m m (matMul_congr_right (transpose L m m) m m m hBT)
        have g3 : Γ ⊢[PRAAx] _ := matMul_congr_left D m m m
          (matEq_symm (matMul_assoc (transpose L m m) LinvT (matMul (transpose A m m) (transpose L m m) m m m) m m m m))
        have g4 : Γ ⊢[PRAAx] matEq (matMul (transpose L m m) LinvT m m m) (identityMat m) m m :=
          matEq_trans (matEq_symm (transpose_matMul Linv L m m m))
            (matEq_trans (transpose_congr_matEq (ratInv_mul_left L m hLnz)) (transpose_identityMat m))
        have g5 : Γ ⊢[PRAAx] _ := matMul_congr_left D m m m
          (matEq_trans
            (matMul_congr_left (matMul (transpose A m m) (transpose L m m) m m m) m m m g4)
            (matMul_id_left (matMul (transpose A m m) (transpose L m m) m m m) m m))
        exact matEq_trans g1 (matEq_trans g2 (matEq_trans g3 g5))
      exact matEq_trans l1 (matEq_trans l2 (matEq_trans l3 (matEq_symm r1)))
    have hL1 : Γ ⊢[PRAAx] matEq (matMul D B m m m)
        (matMul LinvT (matMul (matMul (transpose L m m) D m m m) B m m m) m m m) m m := by
      have e1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc LinvT (transpose L m m) (matMul D B m m m) m m m m)
      have e2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul D B m m m) m m m hLLT
      have e3 : Γ ⊢[PRAAx] _ := matMul_id_left (matMul D B m m m) m m
      have e4 : Γ ⊢[PRAAx] _ := matMul_congr_right LinvT m m m
        (matEq_symm (matMul_assoc (transpose L m m) D B m m m m))
      exact matEq_trans (matEq_symm (matEq_trans e1 (matEq_trans e2 e3))) e4
    have hR1 : Γ ⊢[PRAAx] matEq
        (matMul LinvT (matMul (transpose L m m) (matMul (transpose B m m) D m m m) m m m) m m m)
        (matMul (transpose B m m) D m m m) m m := by
      have e1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc LinvT (transpose L m m) (matMul (transpose B m m) D m m m) m m m m)
      have e2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul (transpose B m m) D m m m) m m m hLLT
      exact matEq_trans e1 (matEq_trans e2 (matMul_id_left (matMul (transpose B m m) D m m m) m m))
    exact matEq_trans hL1 (matEq_trans (matMul_congr_right LinvT m m m hMid) hR1)
  -- Step 3: `0 ≤ tr(B²)` because every `(B²)_{i,i} = ∑_j (d_i / d_j) B_{i,j}² ≥ 0`
  have hBBnn : Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul B B m m m) m) := by
    apply sum_nonnegative
    unfold nonnegativeRows
    refine .allI (.impI ?_)
    let G₁ := Syn.shift G
    let m₁ := Syn.shift m
    let B₁ := Syn.shift B
    let W₁ := weightList pivotWeight m₁ (pairT G₁ m₁)
    let D₁ := metric pivotWeight m₁ (pairT G₁ m₁)
    let i : PTm (n + 1) := var 0
    let Δ := lt i m₁ :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i m₁ := Prf.hyp0
    have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
      simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_positivePivots]
        using hGpos.shift.wk
    have hDB₁ : Δ ⊢[PRAAx] matEq (matMul D₁ B₁ m₁ m₁ m₁) (matMul (transpose B₁ m₁ m₁) D₁ m₁ m₁ m₁) m₁ m₁ := by
      simpa only [Δ, D₁, B₁, B, G₁, m₁, L, Linv, W, D, Fm.shift, Syn.shift, subst_matEq, subst_matMul,
        subst_metric, subst_pairT, subst_transpose, subst_ratInv, subst_scaledFactor] using hDB.shift.wk
    have hs : Δ ⊢[PRAAx] inst2 diagSumBody i (Syn.shift (matMul B B m m m)) ≐
        cell (matMul B₁ B₁ m₁ m₁ m₁) i i := by
      rw [inst2_diagSumBody]
      have hss : Syn.shift (matMul B B m m m) = matMul B₁ B₁ m₁ m₁ m₁ := by
        simp only [B₁, B, G₁, m₁, L, Linv, Syn.shift, subst_matMul, subst_ratInv, subst_scaledFactor]
      rw [hss]
      exact .eqRefl _
    have hEmbed : Δ ⊢[PRAAx] embed (sum matSqRowBody m₁ (pairT B₁ i)) ≐
        embed (cell (matMul B₁ B₁ m₁ m₁ m₁) i i) := by
      have hL : Δ ⊢[PRAAx] embed (sum matSqRowBody m₁ (pairT B₁ i)) ≐
          scalarDot (matrix B₁ m₁ m₁) (matrix B₁ m₁ m₁) m₁ i i := by
        have hs0 : Δ ⊢[PRAAx] _ := embed_sum matSqRowBody m₁ (pairT B₁ i)
        refine hs0.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
        let B₂ := Syn.shift B₁
        let m₂ := Syn.shift m₁
        let i₂ := Syn.shift i
        let j : PTm (n + 1 + 1) := var 0
        let Δ₂ := lt j m₂ :: Δ.map Fm.shift
        have hj : Δ₂ ⊢[PRAAx] lt j m₂ := Prf.hyp0
        have hi₂ : Δ₂ ⊢[PRAAx] lt i₂ m₂ := (Order.shift_lt hi).wk
        have hEntry : Δ₂ ⊢[PRAAx] inst2 matSqRowBody j (Syn.shift (pairT B₁ i)) ≐
            multiply (cell B₂ i₂ j) (cell B₂ j i₂) := by
          have hs' : Syn.shift (pairT B₁ i) = pairT B₂ i₂ := by
            simp only [B₂, i₂, Syn.shift, subst_pairT]
          rw [hs']
          simp only [matSqRowBody, inst2, subst_multiply, subst_cell, subst_fstT, subst_sndT,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact multiply_congr (cell_congr (fst_pair _ _) (snd_pair _ _) (.eqRefl j))
            (cell_congr (fst_pair _ _) (.eqRefl j) (snd_pair _ _))
        have hEmb : Δ₂ ⊢[PRAAx] inst2 (embedBody matSqRowBody) j (Syn.shift (pairT B₁ i)) ≐
            qmul (embed (cell B₂ i₂ j)) (embed (cell B₂ j i₂)) := by
          simp only [embedBody, inst2, subst_embed]
          rw [show Syn.subst ![j, Syn.shift (pairT B₁ i)] matSqRowBody =
              inst2 matSqRowBody j (Syn.shift (pairT B₁ i)) by rfl]
          exact (embed_congr hEntry).eqTrans (embed_multiply _ _)
        have hB1 : Δ₂ ⊢[PRAAx] cell (matrix B₂ m₂ m₂) i₂ j ≐ embed (cell B₂ i₂ j) :=
          matrix_lookup B₂ m₂ m₂ i₂ j hi₂ hj
        have hB2 : Δ₂ ⊢[PRAAx] cell (matrix B₂ m₂ m₂) j i₂ ≐ embed (cell B₂ j i₂) :=
          matrix_lookup B₂ m₂ m₂ j i₂ hj hi₂
        have hR : Δ₂ ⊢[PRAAx] inst2 scalarBody j
            (Syn.shift (scalarData (matrix B₁ m₁ m₁) (matrix B₁ m₁ m₁) i i)) ≐
            qmul (embed (cell B₂ i₂ j)) (embed (cell B₂ j i₂)) := by
          have hsData : Syn.shift (scalarData (matrix B₁ m₁ m₁) (matrix B₁ m₁ m₁) i i) =
              scalarData (matrix B₂ m₂ m₂) (matrix B₂ m₂ m₂) i₂ i₂ := by
            simp only [B₂, m₂, i₂, Syn.shift, subst_scalarData, subst_matrix]
          rw [hsData]
          exact (scalar_body_at (Γ := Δ₂) (matrix B₂ m₂ m₂) (matrix B₂ m₂ m₂) i₂ i₂ j).eqTrans
            (qmul_congr hB1 hB2)
        exact hEmb.eqTrans hR.eqSymm
      have hMat : Δ ⊢[PRAAx] _ := matMul_cell_embedding B₁ B₁ m₁ m₁ m₁ i i hi hi
      exact hL.eqTrans hMat.eqSymm
    have hRat : Δ ⊢[PRAAx] rationalEq (sum matSqRowBody m₁ (pairT B₁ i))
        (cell (matMul B₁ B₁ m₁ m₁ m₁) i i) :=
      (embed_eq_iff _ _).iffMp hEmbed
    have hSumNN : Δ ⊢[PRAAx] rationalLE scalarZero (sum matSqRowBody m₁ (pairT B₁ i)) := by
      apply sum_nonnegative
      unfold nonnegativeRows
      refine .allI (.impI ?_)
      let G₂ := Syn.shift G₁
      let m₂ := Syn.shift m₁
      let B₂ := Syn.shift B₁
      let W₂ := weightList pivotWeight m₂ (pairT G₂ m₂)
      let D₂ := metric pivotWeight m₂ (pairT G₂ m₂)
      let i₂ := Syn.shift i
      let j : PTm (n + 1 + 1) := var 0
      let Δ₂ := lt j m₂ :: Δ.map Fm.shift
      have hj : Δ₂ ⊢[PRAAx] lt j m₂ := Prf.hyp0
      have hi₂ : Δ₂ ⊢[PRAAx] lt i₂ m₂ := (Order.shift_lt hi).wk
      have hGpos₂ : Δ₂ ⊢[PRAAx] positivePivots G₂ m₂ := by
        simpa only [Δ₂, G₂, m₂, Fm.shift, Syn.shift, RationalSymmetricFactorization.subst_positivePivots]
          using hGpos₁.shift.wk
      have hDB₂ : Δ₂ ⊢[PRAAx] matEq (matMul D₂ B₂ m₂ m₂ m₂)
          (matMul (transpose B₂ m₂ m₂) D₂ m₂ m₂ m₂) m₂ m₂ := by
        simpa only [Δ₂, D₂, B₂, B₁, G₂, m₂, W₁, D₁, Fm.shift, Syn.shift, subst_matEq, subst_matMul,
          subst_metric, subst_pairT, subst_transpose] using hDB₁.shift.wk
      have hM : Δ₂ ⊢[PRAAx] matEq (matMul (diagMat m₂ W₂) B₂ m₂ m₂ m₂)
          (matMul (transpose B₂ m₂ m₂) (diagMat m₂ W₂) m₂ m₂ m₂) m₂ m₂ :=
        matEq_trans (matMul_congr_left B₂ m₂ m₂ m₂ (matEq_symm (metric_eq_diagMat pivotWeight m₂ (pairT G₂ m₂))))
          (matEq_trans hDB₂
            (matMul_congr_right (transpose B₂ m₂ m₂) m₂ m₂ m₂ (metric_eq_diagMat pivotWeight m₂ (pairT G₂ m₂))))
      have hCellEq : Δ₂ ⊢[PRAAx] rationalEq (multiply (entry W₂ i₂) (cell B₂ i₂ j))
          (multiply (cell B₂ j i₂) (entry W₂ j)) := by
        have c0 : Δ₂ ⊢[PRAAx] _ := matEq_at hM hi₂ hj
        have cL : Δ₂ ⊢[PRAAx] _ := matMul_diag_left W₂ B₂ m₂ m₂ i₂ j hi₂ hj
        have cR : Δ₂ ⊢[PRAAx] rationalEq
            (cell (matMul (transpose B₂ m₂ m₂) (diagMat m₂ W₂) m₂ m₂ m₂) i₂ j)
            (multiply (cell B₂ j i₂) (entry W₂ j)) :=
          rationalEq_trans (matMul_diag_right (transpose B₂ m₂ m₂) W₂ m₂ m₂ i₂ j hi₂ hj)
            (rationalEq_of_eq (multiply_congr
              (transpose_lookup B₂ m₂ m₂ i₂ j hi₂ hj) (.eqRefl (entry W₂ j))))
        exact rationalEq_trans (rationalEq_symm cL) (rationalEq_trans c0 cR)
      have hWi : Δ₂ ⊢[PRAAx] positive (entry W₂ i₂) := weight_at_positive G₂ m₂ i₂ hGpos₂ hi₂
      have hWj : Δ₂ ⊢[PRAAx] positive (entry W₂ j) := weight_at_positive G₂ m₂ j hGpos₂ hj
      have hWjNZ : Δ₂ ⊢[PRAAx] nonzero (entry W₂ j) := positive_nonzero hWj
      have hBji : Δ₂ ⊢[PRAAx] rationalEq (cell B₂ j i₂)
          (divide (multiply (entry W₂ i₂) (cell B₂ i₂ j)) (entry W₂ j)) := by
        have d1 : Δ₂ ⊢[PRAAx] divide (multiply (cell B₂ j i₂) (entry W₂ j)) (entry W₂ j) ≐
            recode (cell B₂ j i₂) :=
          (RationalDivision.divide_multiply_right (cell B₂ j i₂) (entry W₂ j) (entry W₂ j)).eqTrans
            ((multiply_congr (.eqRefl _) (RationalDivision.divide_self (entry W₂ j) hWjNZ)).eqTrans
              (multiply_one_right _))
        exact rationalEq_trans
          (rationalEq_trans (rationalEq_symm (rationalEq_recode _)) (rationalEq_of_eq d1.eqSymm))
          (rationalEq_of_eq (RationalDivision.divide_rationalEq_congr hWjNZ (rationalEq_symm hCellEq) (rationalEq_refl _)))
      have hProdEq : Δ₂ ⊢[PRAAx] rationalEq
          (multiply (cell B₂ i₂ j) (cell B₂ j i₂))
          (multiply (divide (entry W₂ i₂) (entry W₂ j)) (multiply (cell B₂ i₂ j) (cell B₂ i₂ j))) := by
        have e1 : Δ₂ ⊢[PRAAx] rationalEq (multiply (cell B₂ i₂ j) (cell B₂ j i₂))
            (multiply (cell B₂ i₂ j) (divide (multiply (entry W₂ i₂) (cell B₂ i₂ j)) (entry W₂ j))) :=
          rationalEq_multiply_congr (rationalEq_refl _) hBji
        have e2 : Δ₂ ⊢[PRAAx] multiply (cell B₂ i₂ j) (divide (multiply (entry W₂ i₂) (cell B₂ i₂ j)) (entry W₂ j)) ≐
            multiply (divide (entry W₂ i₂) (entry W₂ j)) (multiply (cell B₂ i₂ j) (cell B₂ i₂ j)) :=
          mul_div_mul_eq (Γ := Δ₂) (cell B₂ i₂ j) (entry W₂ i₂) (entry W₂ j)
        exact rationalEq_trans e1 (rationalEq_of_eq e2)
      have hTermNN : Δ₂ ⊢[PRAAx] rationalLE scalarZero (multiply (cell B₂ i₂ j) (cell B₂ j i₂)) := by
        have hWdiv : Δ₂ ⊢[PRAAx] rationalLE scalarZero (divide (entry W₂ i₂) (entry W₂ j)) :=
          positive_nonneg (positive_mul hWi (positive_reciprocal hWj))
        exact rationalLE_of_rationalEq_right (rationalEq_symm hProdEq)
          (product_nonneg' hWdiv (sq_nonneg (cell B₂ i₂ j)))
      have hs' : Syn.shift (pairT B₁ i) = pairT B₂ i₂ := by
        simp only [B₂, i₂, Syn.shift, subst_pairT]
      rw [hs']
      have he : Δ₂ ⊢[PRAAx] inst2 matSqRowBody j (pairT B₂ i₂) ≐ multiply (cell B₂ i₂ j) (cell B₂ j i₂) := by
        simp only [matSqRowBody, inst2, subst_multiply, subst_cell, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact multiply_congr (cell_congr (fst_pair _ _) (snd_pair _ _) (.eqRefl j))
          (cell_congr (fst_pair _ _) (.eqRefl j) (snd_pair _ _))
      exact rationalLE_of_rationalEq_right (rationalEq_symm (rationalEq_of_eq he)) hTermNN
    exact rationalLE_of_rationalEq_right (rationalEq_trans hRat (rationalEq_of_eq hs.eqSymm)) hSumNN
  exact rationalLE_of_rationalEq_right (rationalEq_of_eq hCyc) hBBnn

#print axioms matSub_self
#print axioms matAdd_sub_cancel
#print axioms matMul_sub_left
#print axioms matMul_sub_right
#print axioms matTrace_zero
#print axioms matTrace_id
#print axioms matTrace_add
#print axioms matTrace_neg
#print axioms matTrace_sub
#print axioms matTrace_scale
#print axioms matTrace_transpose
#print axioms matTrace_mul_cyclic
#print axioms matTrace_gram_nonneg
#print axioms matTrace_metric_gram_nonneg
#print axioms metricGram_symmetric
#print axioms metricProjector_mul_V
#print axioms metricProjector_idempotent
#print axioms metricComplement_idempotent
#print axioms metricProjector_complement_zero
#print axioms metricComplement_mul_V
#print axioms metricProjector_self_adjoint
#print axioms metricComplement_self_adjoint
#print axioms metricProjector_trace
#print axioms metricComplement_trace
#print axioms metricProjector_pythagoras
#print axioms metricProjector_energy_le
#print axioms metricAdjoint_invol
#print axioms metricAdjoint_mul
#print axioms metricAdjoint_eq_of_self_adjoint
#print axioms metricAdjoint_projector
#print axioms matTrace_self_adjoint_sq_nonneg

end LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
