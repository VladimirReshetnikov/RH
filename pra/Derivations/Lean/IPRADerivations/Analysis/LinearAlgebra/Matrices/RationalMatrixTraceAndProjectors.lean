import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-!
# Trace, orthogonal projectors and metric adjoints of rational matrices

For a matrix `A` of size `M × N`, the adjoint for metrics `G₁` and `G₂` is
`A* = G₂⁻¹ Aᵀ G₁`. The proof of `hsNormSq_nonneg` establishes that
`tr(A* A) ≥ 0` when both metrics are symmetric with positive Schur pivots.
Taking the same metric on both sides gives the square adjoint laws.
For a self-adjoint matrix this also proves `0 ≤ tr(A²)`.

The projection arguments use the Gram matrix `K = Vᵀ G V`. When `K` is
invertible the projector `P = V K⁻¹ Vᵀ G` fixes `V`. For any rectangular
`A`, `metricGram_pythagoras` splits `Aᵀ G A` into the contributions from
`P A` and `(I - P) A`. A single column gives the quadratic form identity.

The rectangular adjoints and Hilbert–Schmidt lemmas live in the
`RationalMetricTraceInequalities` namespace. The remaining results,
including matrix subtraction, transpose linearity and rectangular trace
cyclicity, live in `RationalMatrixTraceAndProjectors`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Order (zero_lt_one)
open LeanProofs.IPRA (one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody subst_scalarData scalar_body_at)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode add_monotone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianEuclideanDistanceName (fraction)
open RationalAlgebra (add_congr multiply_congr negative_congr multiply_commutative multiply_negative)
open RationalArgmin (rationalLE rationalEq reflexive)
open RationalArithmetic (add multiply negative recode multiply_guard negative_guard subst_add
  subst_multiply subst_negative)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg matNeg_at
  matNeg_congr_matEq matAdd subst_matAdd matAdd_at matAdd_congr_matEq matAdd_zero_left
  matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc transpose_identityMat)
open RationalDivision (subtract subst_subtract rationalEq_of_eq rationalEq_symm rationalEq_trans
  rationalEq_recode recode_eq_of_rationalEq rationalEq_negative_congr add_zero_right multiply_zero_left
  multiply_one_left multiply_one_right positive positive_nonzero)
open RationalFiniteFubini (row column rowFirst columnFirst rowSumBody columnSumBody
  row_sum_at column_sum_at)
open RationalFiniteSum (sum subst_sum term sum_ext sum_well_formed termwiseEq)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_congr embed_eq_iff embed_multiply
  subst_scalarZero subst_scalarOne subst_embed)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalGramDiagonal (metric weightList subst_metric subst_weightList)
open RationalLocalExceptional (matMul_add_right matMul_add_left matNeg_eq_scaleMat matMul_neg_left
  matMul_neg_right)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalMatrixAlgebra
  (cell_congr identityMat subst_identityMat identityMat_diag matMul_diag_left matEq matEq_intro matEq_at
   matEq_refl matEq_symm matEq_trans subst_matEq matMul subst_matMul matMul_cell_embedding matEq_matMul
   matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left matMul_id_right)
open RationalNonnegativeFiniteSums (sum_nonnegative product_nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalNormalForm (normalize_well_formed normalize_fixed_point wellFormed)
open RationalPositiveDefiniteInverse (weight_at_positive ratInv subst_ratInv ratInv_mul_right
  ratInv_mul_left ratInv_symmetric metric_eq_diagMat symmetric_to_matEq_transpose sq_nonneg
  positive_nonneg positive_reciprocal rationalLE_of_rationalEq rationalLE_of_rationalEq_right
  bilinearForm subst_bilinearForm quadForm subst_quadForm bilinearForm_stdBasisVec quadForm_nonneg
  stdBasisVec subst_stdBasisVec)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSumAdditivity (addedBody sum_additive)
open RationalSumConstants (constantBody term_constant sum_constant)
open RationalSumLinearity (scaledBody sum_homogeneous)
open RationalSymmetricFactorization (symmetric positivePivots scaledFactor subst_scaledFactor
  pivotWeight symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMatrixTraceAndProjectors

private theorem subst_up_shift' {l : ℕ} (σ : Fin n → PTm l) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift, Syn.shift_subst]; simp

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
      (matEq_matMul hGT (transpose_transpose V m r))
  have p3 : Γ ⊢[PRAAx] matEq
      (matMul (transpose V m r) (matMul G V m m r) r m r)
      (metricGram G V m r) r r :=
    matEq_symm (matMul_assoc (transpose V m r) G V r m m r)
  exact RationalPositiveDefiniteInverse.symmetric_of_matEq_transpose
    (matEq_trans p1 (matEq_trans (matMul_congr_right (transpose V m r) r m r p2) p3))

private theorem metricGram_basis_diag (G V m r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (matMul V (stdBasisVec r j) m r one) m)
      (cell (metricGram G V m r) j j) := by
  refine rationalEq_trans ?_ (bilinearForm_stdBasisVec (metricGram G V m r) r j j hj hj)
  unfold quadForm bilinearForm metricGram
  refine matEq_at ?_ zero_lt_one zero_lt_one
  ipra_mat_mul [transpose_matMul (Γ := Γ) V (stdBasisVec r j) m r one]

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
  have hDiag := metricGram_basis_diag G₁ V₁ m₁ r₁ j hj
  have hs : Δ ⊢[PRAAx] inst2 diagSumBody j (Syn.shift (metricGram G V m r)) ≐ cell K₁ j j := by
    rw [inst2_diagSumBody]
    simp only [K₁, G₁, V₁, m₁, r₁, Syn.shift, subst_metricGram]
    exact .eqRefl _
  have hNN : Δ ⊢[PRAAx] rationalLE scalarZero (quadForm G₁ vj m₁) :=
    quadForm_nonneg G₁ vj m₁ hGsym₁ hGpos₁
  exact rationalLE_of_rationalEq_right (rationalEq_trans hDiag (rationalEq_of_eq hs.eqSymm)) hNN

theorem metricProjector_mul_V (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] matEq (matMul (metricProjector G V m r) V m m r) V m r := by
  have cancel := ratInv_mul_left (metricGram G V m r) r hGramNZ
  unfold metricProjector
  unfold metricGram at cancel ⊢
  ipra_mat_mul [cancel]

theorem metricProjector_idempotent (G V m r : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul P P m m m) P m m := by
  intro P
  have hPV := metricProjector_mul_V G V m r hGramNZ
  dsimp only [P, metricProjector] at hPV ⊢
  ipra_mat_mul [hPV]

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
    matEq_trans (transpose_matMul M G m m m) (matEq_matMul hGT hMT)
  exact matEq_symm (matEq_trans (matMul_congr_left G m m m hPT)
    (matMul_assoc G M G m m m m))

end RationalMatrixTraceAndProjectors

/-! ## Rectangular adjoints and Hilbert–Schmidt positivity

These results also give the square adjoint identities and trace positivity below.
We keep the namespace shared with the subsequent trace inequalities. -/

namespace RationalMetricTraceInequalities

open RationalMatrixTraceAndProjectors
open RationalArgmin (subst_rationalLE)
open RationalLocalInversion (diagInvVec diagInvVec_at diagInvMat subst_diagInvMat)
open RationalPositiveDefiniteInverse (pd_inv_factor_matEq)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)

/-- Rectangular `G₁, G₂`-metric adjoint `A* := G₂⁻¹ Aᵀ G₁ : N × M` for `A : M × N`. -/
def rectMetricAdjoint (G₁ G₂ A M N : PTm n) : PTm n :=
  matMul (matMul (ratInv G₂ N) (transpose A M N) N N M) G₁ N M M

/-- Metric Hilbert–Schmidt inner product `⟨A, B⟩_{G₁,G₂} := tr(A* B)` for `M × N` matrices. -/
def hsInner (G₁ G₂ A B M N : PTm n) : PTm n :=
  matTrace (matMul (rectMetricAdjoint G₁ G₂ A M N) B N M N) N

/-- Metric Hilbert–Schmidt squared norm `‖A‖²_{G₁,G₂} := ⟨A, A⟩_{G₁,G₂}`. -/
def hsNormSq (G₁ G₂ A M N : PTm n) : PTm n := hsInner G₁ G₂ A A M N

/-- Predicate that square `m × m` matrix `A` is `G`-self-adjoint: `G A = Aᵀ G`. -/
def selfAdjoint (G A m : PTm n) : Fm PTm n :=
  matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m

/-- Predicate that square `m × m` matrix `P` is a `G`-orthogonal projector: `P² = P ∧ G P = Pᵀ G`. -/
def orthProjector (G P m : PTm n) : Fm PTm n :=
  matEq (matMul P P m m m) P m m ⋏ selfAdjoint G P m

ipra_subst rectMetricAdjoint [subst_matMul, subst_ratInv, subst_transpose]
ipra_subst hsInner [subst_matTrace, subst_matMul, subst_rectMetricAdjoint]
ipra_subst hsNormSq [subst_hsInner]
ipra_subst selfAdjoint [subst_matEq, subst_matMul, subst_transpose]
ipra_subst orthProjector [Fm.subst_and, subst_matEq, subst_matMul, subst_selfAdjoint]

/-- The metric adjoint satisfies G₂ A* = Aᵀ G₁. -/
theorem rectMetricAdjoint_pair (G₁ G₂ A M N : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] matEq (matMul G₂ (rectMetricAdjoint G₁ G₂ A M N) N N M)
      (matMul (transpose A M N) G₁ N M M) N M := by
  unfold rectMetricAdjoint
  ipra_mat_mul [ratInv_mul_right G₂ N hG₂nz]

/-- An invertible domain metric determines the adjoint uniquely. -/
theorem rectMetricAdjoint_eq_of_pair {G₁ G₂ A U M N : PTm n}
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N))
    (h : Γ ⊢[PRAAx] matEq (matMul G₂ U N N M) (matMul (transpose A M N) G₁ N M M) N M) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₂ A M N) U N M := by
  unfold rectMetricAdjoint
  ipra_mat_mul [matEq_symm h, ratInv_mul_left G₂ N hG₂nz]

/-- Transposition exchanges the two sides of an adjoint pair for symmetric metrics. -/
theorem adjoint_pair_flip {G₁ G₂ A U M N : PTm n}
    (hG₁ : Γ ⊢[PRAAx] symmetric G₁ M) (hG₂ : Γ ⊢[PRAAx] symmetric G₂ N)
    (h : Γ ⊢[PRAAx] matEq (matMul G₂ U N N M) (matMul (transpose A M N) G₁ N M M) N M) :
    Γ ⊢[PRAAx] matEq (matMul G₁ A M M N) (matMul (transpose U N M) G₂ M N N) M N := by
  have left := matEq_trans (transpose_matMul (transpose A M N) G₁ N M M)
    (matEq_matMul (symmetric_to_matEq_transpose hG₁) (transpose_transpose A M N))
  have right := matEq_trans (transpose_matMul G₂ U N N M)
    (matMul_congr_right (transpose U N M) M N N (symmetric_to_matEq_transpose hG₂))
  exact matEq_trans (matEq_symm left) (matEq_trans (transpose_congr_matEq (matEq_symm h)) right)

/-- Adjoint pairs compose in reverse order, even when the metrics are singular. -/
theorem adjoint_pair_mul {G₁ G₂ G₃ A B U V M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq (matMul G₂ U K K M) (matMul (transpose A M K) G₁ K M M) K M)
    (hB : Γ ⊢[PRAAx] matEq (matMul G₃ V N N K) (matMul (transpose B K N) G₂ N K K) N K) :
    Γ ⊢[PRAAx] matEq (matMul G₃ (matMul V U N K M) N N M)
      (matMul (transpose (matMul A B M K N) M N) G₁ N M M) N M := by
  ipra_mat_mul [hB, hA, transpose_matMul (Γ := Γ) A B M K N]

/-- A supplied adjoint of the first factor suffices to reverse a product. -/
theorem rectMetricAdjoint_mul_of_pair (G₁ G₂ G₃ A B U M K N : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul G₂ U K K M) (matMul (transpose A M K) G₁ K M M) K M) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₃ (matMul A B M K N) M N)
      (matMul (rectMetricAdjoint G₂ G₃ B K N) U N K M) N M := by
  unfold rectMetricAdjoint
  ipra_mat_mul [transpose_matMul (Γ := Γ) A B M K N, h]

theorem rectMetricAdjoint_invol (G₁ G₂ A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁nz : Γ ⊢[PRAAx] nonzero (determinant G₁ M))
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N) (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₂ G₁ (rectMetricAdjoint G₁ G₂ A M N) N M) A M N :=
  rectMetricAdjoint_eq_of_pair hG₁nz
    (adjoint_pair_flip hG₁sym hG₂sym (rectMetricAdjoint_pair G₁ G₂ A M N hG₂nz))

theorem rectMetricAdjoint_mul (G₁ G₂ G₃ A B M K N : PTm n)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ K)) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G₁ G₃ (matMul A B M K N) M N)
      (matMul (rectMetricAdjoint G₂ G₃ B K N) (rectMetricAdjoint G₁ G₂ A M K) N K M) N M :=
  rectMetricAdjoint_mul_of_pair G₁ G₂ G₃ A B _ M K N (rectMetricAdjoint_pair G₁ G₂ A M K hG₂nz)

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
    Γ ⊢[PRAAx] matTrace (matMul A A m m m) m ≐ hsNormSq G G A m m :=
  matTrace_congr_matEq (matMul_congr_left A m m m
    (matEq_symm (rectMetricAdjoint_eq_of_pair hGnz hSA)))

private theorem positive_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b)
    (ha : Γ ⊢[PRAAx] positive a) : Γ ⊢[PRAAx] positive b := by
  ipra_eqSubsts (positive (var 0) : Fm PTm 1) with [h] from ha
    using [RationalDivision.subst_positive]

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
    dsimp only [rectMetricAdjoint, P₂, C]
    ipra_mat_mul [hG₂inv, transpose_matMul (Γ := Γ) A L₂inv M N N]
  have hCyc : Γ ⊢[PRAAx] matTrace (matMul L₂inv P₂ N N N) N ≐
      matTrace (matMul P₂ L₂inv N N N) N :=
    matTrace_mul_cyclic L₂inv P₂ N N
  have hRHS : Γ ⊢[PRAAx] matEq (matMul P₂ L₂inv N N N) (matMul D₂inv K N N N) N N := by
    dsimp only [P₂, K, metricGram, C]
    ipra_mat_mul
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
    have hDiag := metricGram_basis_diag G₁s Cs Ms Ns j hj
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
      rationalLE_of_rationalEq_right hDiag hv
    have hCellNN : Δ ⊢[PRAAx] rationalLE scalarZero (cell (matMul D₂invs Ks Ns Ns Ns) j j) :=
      rationalLE_of_rationalEq_right (rationalEq_symm hDiagCell) (product_nonnegative _ _ hInvNN hKjjNN)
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

end RationalMetricTraceInequalities

namespace RationalMatrixTraceAndProjectors

open RationalMetricTraceInequalities (orthProjector orthProjector_complement orthProjector_metricProjector
  rectMetricAdjoint_invol rectMetricAdjoint_mul rectMetricAdjoint_eq_of_pair
  matTrace_selfAdjoint_sq_eq_hsNormSq hsNormSq_nonneg)

/-! ## Complementary projections and the metric Pythagorean identity -/

theorem metricComplement_self_adjoint (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let Q := metricComplementProjector G V m r
    Γ ⊢[PRAAx] matEq (matMul G Q m m m) (matMul (transpose Q m m) G m m m) m m :=
  (orthProjector_complement (orthProjector_metricProjector G V m r hGsym hGramNZ)).andE₂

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

/-- Splitting just the right factor of `Aᵀ G A` suffices. For either projector
`R`, self-adjointness and idempotence give `Aᵀ G R A = (R A)ᵀ G (R A)`. -/
theorem metricGram_pythagoras (G P A M N : PTm n)
    (hP : Γ ⊢[PRAAx] orthProjector G P M) :
    let Q := matSub (identityMat M) P M M
    Γ ⊢[PRAAx] matEq (metricGram G A M N)
      (matAdd (metricGram G (matMul P A M M N) M N)
              (metricGram G (matMul Q A M M N) M N) N N) N N := by
  intro Q
  let L := matMul (transpose A M N) G N M M
  have split : Γ ⊢[PRAAx] matEq A (matAdd (matMul P A M M N) (matMul Q A M M N) M N) M N := by
    have sum : Γ ⊢[PRAAx] matEq (matAdd P Q M M) (identityMat M) M M :=
      matEq_trans (matAdd_comm P Q M M) (matAdd_sub_cancel (identityMat M) P M M)
    exact matEq_trans (matEq_symm (matMul_id_left A M N))
      (matEq_trans (matMul_congr_left A M M N (matEq_symm sum)) (matMul_add_left P Q A M M N))
  have project (R : PTm n) (hR : Γ ⊢[PRAAx] orthProjector G R M) :
      Γ ⊢[PRAAx] matEq (matMul L (matMul R A M M N) N M N)
        (metricGram G (matMul R A M M N) M N) N N := by
    dsimp only [L, metricGram]
    ipra_mat_mul [transpose_matMul (Γ := Γ) R A M M N, matEq_symm hR.andE₂, hR.andE₁]
  exact matEq_trans (matMul_congr_right L N M N split)
    (matEq_trans (matMul_add_right L _ _ N M N)
      (matAdd_congr_matEq (project P hP) (project Q (orthProjector_complement hP))))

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
  have split := metricGram_pythagoras G P u m one (orthProjector_metricProjector G V m r hGsym hGramNZ)
  exact rationalEq_trans (matEq_at split zero_lt_one zero_lt_one)
    (rationalEq_of_eq (matAdd_at (metricGram G p m one) (metricGram G q m one)
      one one zero zero zero_lt_one zero_lt_one))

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
    Γ ⊢[PRAAx] matEq (metricAdjoint G (metricAdjoint G A m) m) A m m :=
  rectMetricAdjoint_invol G G A m m hGsym hGnz hGsym hGnz

theorem metricAdjoint_mul (G A B m : PTm n) (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G (matMul A B m m m) m)
      (matMul (metricAdjoint G B m) (metricAdjoint G A m) m m m) m m :=
  rectMetricAdjoint_mul G G G A B m m m hGnz

theorem metricAdjoint_eq_of_self_adjoint (G A m : PTm n)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hSA : Γ ⊢[PRAAx] matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m) :
    Γ ⊢[PRAAx] matEq (metricAdjoint G A m) A m m :=
  rectMetricAdjoint_eq_of_pair hGnz hSA

theorem metricAdjoint_projector (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    let P := metricProjector G V m r
    Γ ⊢[PRAAx] matEq (metricAdjoint G P m) P m m :=
  metricAdjoint_eq_of_self_adjoint G _ m hGnz (metricProjector_self_adjoint G V m r hGsym hGramNZ)

/-- For a self-adjoint matrix, `tr(A²)` is its squared Hilbert–Schmidt norm. -/
theorem matTrace_self_adjoint_sq_nonneg (G A m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hSA : Γ ⊢[PRAAx] matEq (matMul G A m m m) (matMul (transpose A m m) G m m m) m m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (matTrace (matMul A A m m m) m) := by
  have nz := symmetric_positive_nonzero G m hGsym hGpos
  have heq := matTrace_selfAdjoint_sq_eq_hsNormSq G A m nz hSA
  exact rationalLE_of_rationalEq_right (rationalEq_of_eq heq.eqSymm)
    (hsNormSq_nonneg G G A m m hGsym hGpos hGsym hGpos)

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

end RationalMatrixTraceAndProjectors

end LeanProofs.IPRA.Analysis
