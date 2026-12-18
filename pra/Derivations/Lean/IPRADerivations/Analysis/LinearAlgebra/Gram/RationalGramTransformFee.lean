import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Foundations.SignedPriceAccounting

/-!
# Exact Gram-Factor Column & Local-Witness Transformation and Stack-Fee Invariance

Formalizes in embedded iPRA (`Prf PRAAx`) the exact transformation of Gram metrics,
columns, and local projector witnesses (`sections/rh_global.tex`, Proposition lines 321–331),
together with literal canonical determinant-code preservation and signed `stackFee` /
`principalAccounting` invariance:

1. **Scaled Frame & Natural-Weight Certificate (`Cᵀ W C = H₀`)**:
   For positive natural sequences `a, b : PTm 2` (`1 ≤ a_i, 1 ≤ b_i` for `i < m`) and
   square matrix `U` (e.g. `U = Lᵀ` for unit lower-triangular `L`), setting
   `D_rat = pivotRatioDiag a b m x = diag(a_i / b_i)`,
   `W = metric (abWeight a b) m x = diag(a_i b_i)`, and
   `C = scaledFrame b U m x = diag(1 / b_i) U`,
   proves `sameCells (certified (abWeight a b) C m x) (gramMatrix D_rat U m) m`.
   Hence `H₀ = Uᵀ diag(a_i / b_i) U` (`L diag(a_i / b_i) Lᵀ`) satisfies
   `sameCells H₀ (certified (abWeight a b) C m x) m`.

2. **Transformed Columns & Replayed Local Witnesses (`Y' = C Y`, `D_p' = D_p C⁻¹`)**:
   - `(Y')ᵀ W Y'` and `Yᵀ H₀ Y` agree cell by cell (`sameCells`) and have literally
     identical canonical runtime determinant codes
     (`determinant (gramMatrix W Y' m) m ≐ determinant (gramMatrix H₀ Y m) m`).
   - `(D_p' Y') V_p` and `(D_p Y) V_p` agree literally cell by cell on `m × m`, so
     `integralMatrix p` and `integerMatrix` are strictly equivalent without extra guards.

3. **Exact Prime-Valuation Shifts (`j_p = ∑_{i < m} v_p(b_i)`) and Fee Invariance**:
   When `U` is unit upper-triangular (or `U = Lᵀ` with `L` unit lower-triangular),
   `v_p(det C) = -j_p`, `v_p(det C⁻¹) = j_p`, `v_p(det D_p') = v_p(det D_p) + j_p`,
   and `v_p(det W) = v_p(det H₀) + 2 j_p`. Under `(t, g) ↦ (t + j_p, g + 2 j_p)`,
   the `gram_matrix_floor` lower bound, `stackFeeSigned`, and `principalAccounting`
   are unchanged.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalGramTransformFee

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_one val_congr)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode
  subst_sequence)
open LeanProofs.IPRA.Foundations.SignedPriceAccounting (principalAccounting stackFeeSigned
  fee_invariance stack_fee_invariance principal_accounting_fee_invariance)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open RationalAlgebra (multiply_congr positive_product)
open RationalArgmin (rationalEq subst_rationalEq denominator_positive)
open RationalArithmetic (multiply represents multiply_value product_denominator_positive
  subst_multiply)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix gram_matrix_value gram_matrix_floor)
open RationalDeterminantPrimeIntegral (integral subst_integral integralMatrix subst_integralMatrix
  integralRow subst_integralRow integerMatrix subst_integerMatrix integerRow subst_integerRow)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_multiply_congr multiply_zero_right)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne
  rational_cross)
open RationalGramBound (ratio ratio_represents)
open RationalGramCertificate (sameCells sameRow cell_at subst_sameCells)
open RationalGramDiagonal (weightList metric positiveWeights weight_read certified metric_nonzero
  subst_metric subst_weightList subst_positiveWeights subst_certified)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra (diagMat subst_diagMat diagMat_diag diagMat_off matMul_diag_left
  identityMat subst_identityMat matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans
  subst_matEq matMul subst_matMul matMul_cell matMul_congr matMul_congr_left matMul_congr_right
  matMul_assoc matMul_id_left matMul_id_right matEq_matMul_product determinant_congr_matEq
  determinant_matMul determinant_identityMat wellFormed_congr wellFormedRect wellFormedRect_intro
  wellFormedRect_at)
open RationalMatrixProductDeterminant (product subst_product product_cell determinant_product)
open RationalMonicSplitPlaceComparison (diagonal subst_diagonal nonzeroEntries subst_nonzeroEntries
  diagonalValuation diagonal_determinant_valuation)
open RationalNormalForm (wellFormed well_formed_unique normalize_well_formed)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right ratInv_mul_left
  ratInv_nonzero_det sameCells_to_matEq metric_eq_diagMat)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value value_of_representation
  congr_value value_multiply)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalRepresentations (represents_multiply)
open RationalRowSpanGaussianEmbedding (columnBody)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant signedBody)
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf)
open RationalTriangularDeterminant (upperTriangular upperTriangularRow lowerTriangular
  lowerTriangularRow nonzeroDiagonal unitDiagonal rowScale row_scale_cell
  row_scale_upper_triangular row_scale_upper_triangular_nonzero unit_upper_triangular_determinant
  unit_upper_triangular_nonzero subst_upperTriangular subst_upperTriangularRow
  subst_lowerTriangular subst_nonzeroDiagonal subst_unitDiagonal subst_rowScale)

open private diagonalEntry diagonal_cell valueBody value_body_at from
  IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison
open private lower_triangular_at unit_diagonal_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_one' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_two' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (two : PTm n) = two := by
  simp only [two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_ratio {l : ℕ} (σ : Fin n → PTm l) (A B : PTm n) :
    Syn.subst σ (ratio A B) = ratio (Syn.subst σ A) (Syn.subst σ B) := by
  simp only [ratio, subst_normalize, ZT.subst_ofNat]

private theorem positiveWeights_at {w : PTm 2} {m x i : PTm n}
    (hw : Γ ⊢[PRAAx] positiveWeights w m x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le one (inst2 w i x) := by
  have h : Γ ⊢[PRAAx] lt i m ⟶ le one (inst2 w i x) := by
    simpa only [positiveWeights, Fm.subst_imp, subst_lt, subst_le, subst_inst2, subst_one',
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hw.allE i
  exact h.impE hi

private theorem matEq_to_sameCells {A B m : PTm n} (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] sameCells A B m := h

/-! ## Section 1: Scaled Frame, Pivot-Ratio Diagonal, and Certificate Conversion (`Cᵀ W C = H₀`) -/

/-- Product natural weight `(i, x) ↦ a(i, x) * b(i, x)`. -/
def abWeight (a b : PTm 2) : PTm 2 := a * b

theorem abWeight_at (a b : PTm 2) (i x : PTm n) :
    inst2 (abWeight a b) i x = inst2 a i x * inst2 b i x := by
  simp only [abWeight, inst2, PTm.subst_mul]

theorem positiveWeights_abWeight (a b : PTm 2) (m x : PTm n)
    (ha : Γ ⊢[PRAAx] positiveWeights a m x) (hb : Γ ⊢[PRAAx] positiveWeights b m x) :
    Γ ⊢[PRAAx] positiveWeights (abWeight a b) m x := by
  unfold positiveWeights
  ipra_enter [hi] with [ha' := ha, hb' := hb] using [subst_positiveWeights, subst_le, subst_one']
  rw [abWeight_at]
  exact positive_product (positiveWeights_at ha' hi) (positiveWeights_at hb' hi)

/-- Rational pivot body `(i, x) ↦ a(i, x) / b(i, x)`. -/
def pivotRatioBody (a b : PTm 2) : PTm 2 := ratio a b

/-- Sequence of rational pivot ratios `[a_0 / b_0, ..., a_{m-1} / b_{m-1}]`. -/
def pivotRatioList (a b : PTm 2) (m x : PTm n) : PTm n :=
  sequence (pivotRatioBody a b) m x

ipra_subst pivotRatioList [subst_sequence]

/-- Diagonal rational matrix `diag(a_0 / b_0, ..., a_{m-1} / b_{m-1})`. -/
def pivotRatioDiag (a b : PTm 2) (m x : PTm n) : PTm n :=
  diagonal (pivotRatioList a b m x) m

ipra_subst pivotRatioDiag [subst_diagonal, subst_pivotRatioList]

theorem pivotRatioList_read (a b : PTm 2) (m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (pivotRatioList a b m x) i ≐ ratio (inst2 a i x) (inst2 b i x) := by
  simpa only [pivotRatioList, pivotRatioBody, inst2, subst_ratio] using
    sequence_decode (pivotRatioBody a b) (x := x) hi

/-- Inverse natural row-scale body `(i, x) ↦ 1 / b(i, x)`. -/
def invScaleBody (b : PTm 2) : PTm 2 := ratio one b

theorem invScaleBody_at (b : PTm 2) (i x : PTm n) :
    inst2 (invScaleBody b) i x = ratio one (inst2 b i x) := by
  simp only [invScaleBody, inst2, subst_ratio, subst_one']

/-- Sequence `[1 / b_0, ..., 1 / b_{m-1}]`. -/
def invScaleList (b : PTm 2) (m x : PTm n) : PTm n :=
  sequence (invScaleBody b) m x

ipra_subst invScaleList [subst_sequence]

/-- Diagonal matrix `diag(1 / b_0, ..., 1 / b_{m-1})`. -/
def invScaleDiag (b : PTm 2) (m x : PTm n) : PTm n :=
  diagMat m (invScaleList b m x)

ipra_subst invScaleDiag [subst_diagMat, subst_invScaleList]

theorem invScaleList_read (b : PTm 2) (m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (invScaleList b m x) i ≐ ratio one (inst2 b i x) := by
  simpa only [invScaleList, invScaleBody_at] using
    sequence_decode (invScaleBody b) (x := x) hi

/-- Row-scaled frame `C = diag(1 / b_i) U`. -/
def scaledFrame (b : PTm 2) (U m x : PTm n) : PTm n :=
  rowScale (invScaleBody b) U m x

ipra_subst scaledFrame [subst_rowScale]

/-- Row-scaled frame `C = diag(1 / b_i) Lᵀ` associated to a lower-triangular factor `L`. -/
def scaledFrameFromLower (b : PTm 2) (L m x : PTm n) : PTm n :=
  scaledFrame b (transpose L m m) m x

ipra_subst scaledFrameFromLower [subst_scaledFrame, subst_transpose]

/-- Transposing a lower-triangular matrix produces an upper-triangular matrix. -/
theorem transpose_lower_to_upper_triangular (L m : PTm n)
    (hL : Γ ⊢[PRAAx] lowerTriangular L m) :
    Γ ⊢[PRAAx] upperTriangular (transpose L m m) m := by
  unfold upperTriangular upperTriangularRow
  ipra_enter [hr, hc, hcr] with [hL' := hL] using [subst_lowerTriangular, subst_transpose,
    subst_cell, subst_rationalEq, subst_scalarZero]
  let L₂ := Syn.shift (Syn.shift L)
  let m₂ := Syn.shift (Syn.shift m)
  have hT := transpose_lookup L₂ m₂ m₂ (var 1) (var 0) hr hc
  have hZ := lower_triangular_at hL' hc hr hcr
  exact rationalEq_trans (rationalEq_of_eq hT) hZ

/-- Transposing a matrix preserves `unitDiagonal`. -/
theorem transpose_unit_diagonal (L m : PTm n)
    (hU : Γ ⊢[PRAAx] unitDiagonal L m) :
    Γ ⊢[PRAAx] unitDiagonal (transpose L m m) m := by
  unfold unitDiagonal
  ipra_enter [hi] with [hU' := hU] using [subst_unitDiagonal, subst_transpose, subst_cell,
    subst_rationalEq, subst_scalarOne]
  let L₁ := Syn.shift L
  let m₁ := Syn.shift m
  have hT := transpose_lookup L₁ m₁ m₁ (var 0) (var 0) hi hi
  exact rationalEq_trans (rationalEq_of_eq hT) (unit_diagonal_at hU' hi)

/-- `unitDiagonal` implies `nonzeroDiagonal`. -/
theorem nonzero_diagonal_of_unit (U m : PTm n)
    (hU : Γ ⊢[PRAAx] unitDiagonal U m) :
    Γ ⊢[PRAAx] nonzeroDiagonal U m := by
  have hOneNZ : Γ ⊢[PRAAx] nonzero scalarOne :=
    (value_of_representation two scalarOne one (ZT.ofNat one) prime_two
      (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one))
      (le_refl one) (normalize_preserves_value (ZT.ofNat one) one (le_refl one))).andE₁
  unfold nonzeroDiagonal
  ipra_enter [hi] with [hU' := hU, h1 := hOneNZ] using [subst_unitDiagonal, subst_nonzero,
    subst_cell, subst_scalarOne]
  exact nonzero_of_rationalEq h1 (unit_diagonal_at hU' hi)

/-- `diagonal S m` and `diagMat m S` have equal rational cells. -/
theorem diagonal_eq_diagMat (S m : PTm n) :
    Γ ⊢[PRAAx] matEq (diagonal S m) (diagMat m S) m m := by
  refine matEq_intro _ _ _ _ ?_
  let S₂ := Syn.shift (Syn.shift S)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hD : Δ ⊢[PRAAx] cell (diagonal S₂ m₂) (var 1) (var 0) ≐
      diagonalEntry S₂ (var 1) (var 0) :=
    diagonal_cell S₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hres : Δ ⊢[PRAAx] rationalEq (cell (diagonal S₂ m₂) (var 1) (var 0))
      (cell (diagMat m₂ S₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · have hc := RationalArithmetic.select_one (Γ := (var 1 ≐ var 0) :: Δ)
        _ scalarZero (entry S₂ (var 1)) (eqb_of_eq Prf.hyp0)
      have hd := diagMat_diag (Γ := (var 1 ≐ var 0) :: Δ)
        m₂ S₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      exact rationalEq_of_eq ((hD.wk.eqTrans hc).eqTrans hd.eqSymm)
    · have hc := RationalArithmetic.select_zero (Γ := neg (var 1 ≐ var 0) :: Δ)
        _ scalarZero (entry S₂ (var 1)) (eqb_of_ne Prf.hyp0)
      have hd := diagMat_off (Γ := neg (var 1 ≐ var 0) :: Δ)
        m₂ S₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      exact rationalEq_of_eq ((hD.wk.eqTrans hc).eqTrans hd.eqSymm)
  simpa only [Δ, S₂, m₂, Syn.shift, subst_diagonal, subst_diagMat] using hres

/-- Every diagonal matrix `diagMat m S` is symmetric under transpose. -/
theorem transpose_diagMat (m S : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (diagMat m S) m m) (diagMat m S) m m := by
  refine matEq_intro _ _ _ _ ?_
  let m₂ := Syn.shift (Syn.shift m)
  let S₂ := Syn.shift (Syn.shift S)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hT := transpose_lookup (Γ := Δ) (diagMat m₂ S₂) m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hres : Δ ⊢[PRAAx] rationalEq (cell (transpose (diagMat m₂ S₂) m₂ m₂) (var 1) (var 0))
      (cell (diagMat m₂ S₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · have hL := diagMat_diag (Γ := (var 1 ≐ var 0) :: Δ) m₂ S₂ (var 0) (var 1)
        Prf.hyp0.wk Prf.hyp1.wk Prf.hyp0.eqSymm
      have hR := diagMat_diag (Γ := (var 1 ≐ var 0) :: Δ) m₂ S₂ (var 1) (var 0)
        Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      have hE : ((var 1 ≐ var 0) :: Δ) ⊢[PRAAx] entry S₂ (var 0) ≐ entry S₂ (var 1) :=
        Foundations.SequenceComposition.entry_congr (.eqRefl S₂) Prf.hyp0.eqSymm
      exact rationalEq_of_eq (((hT.wk.eqTrans hL).eqTrans hE).eqTrans hR.eqSymm)
    · have hneSymm : (neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx] neg (var 0 ≐ var 1) :=
        .impI (.impE (Prf.hyp0 : (neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx] _).wk Prf.hyp0.eqSymm)
      have hL := diagMat_off (Γ := neg (var 1 ≐ var 0) :: Δ) m₂ S₂ (var 0) (var 1)
        Prf.hyp0.wk Prf.hyp1.wk hneSymm
      have hR := diagMat_off (Γ := neg (var 1 ≐ var 0) :: Δ) m₂ S₂ (var 1) (var 0)
        Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      exact rationalEq_of_eq ((hT.wk.eqTrans hL).eqTrans hR.eqSymm)
  simpa only [Δ, m₂, S₂, Syn.shift, subst_transpose, subst_diagMat] using hres

/-- `scaledFrame b U m x` agrees cellwise with the matrix product `invScaleDiag b m x * U`. -/
theorem scaledFrame_eq_matMul (b : PTm 2) (U m x : PTm n) :
    Γ ⊢[PRAAx] matEq (scaledFrame b U m x) (matMul (invScaleDiag b m x) U m m m) m m := by
  refine matEq_intro _ _ _ _ ?_
  let U₂ := Syn.shift (Syn.shift U)
  let m₂ := Syn.shift (Syn.shift m)
  let x₂ := Syn.shift (Syn.shift x)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hRow := row_scale_cell (Γ := Δ) (invScaleBody b) U₂ m₂ x₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hDiag := matMul_diag_left (Γ := Δ) (invScaleList b m₂ x₂) U₂ m₂ m₂ (var 1) (var 0)
    Prf.hyp1 Prf.hyp0
  have hEntry : Δ ⊢[PRAAx]
      multiply (inst2 (invScaleBody b) (var 1) x₂) (cell U₂ (var 1) (var 0)) ≐
        multiply (entry (invScaleList b m₂ x₂) (var 1)) (cell U₂ (var 1) (var 0)) := by
    rw [invScaleBody_at]
    exact multiply_congr (invScaleList_read b m₂ x₂ (var 1) Prf.hyp1).eqSymm (.eqRefl _)
  have hres := rationalEq_trans (rationalEq_of_eq (hRow.eqTrans hEntry)) (rationalEq_symm hDiag)
  simpa only [Δ, U₂, m₂, x₂, scaledFrame, invScaleDiag, Syn.shift, subst_rowScale, subst_matMul,
    subst_diagMat, subst_invScaleList] using hres

private theorem ratio_sandwich_scalar (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (multiply (ratio one B) (natCode (A * B))) (ratio one B))
      (ratio A B) := by
  have rInv := ratio_represents one B hB
  have rNat := natCode_represents (Γ := Γ) (A * B)
  have rAB := ratio_represents A B hB
  have r12 := represents_multiply _ _ _ _ _ _ rInv rNat
  have r123 := represents_multiply _ _ _ _ _ _ r12 rInv
  have hBB : Γ ⊢[PRAAx] le one ((B * one) * B) :=
    positive_product (positive_product hB (le_refl one)) hB
  have cross : Γ ⊢[PRAAx]
      ZT.eq (numeratorOf (multiply (multiply (ratio one B) (natCode (A * B))) (ratio one B)) *
          ZT.ofNat (denominatorOf (ratio A B)))
        (numeratorOf (ratio A B) *
          ZT.ofNat (denominatorOf (multiply (multiply (ratio one B) (natCode (A * B))) (ratio one B)))) := by
    have hL := ZT.toZ_eq r123
    have hR := ZT.toZ_eq rAB
    have hCancel : Γ ⊢[PRAAx]
        ZT.eq
          ((numeratorOf (multiply (multiply (ratio one B) (natCode (A * B))) (ratio one B)) *
              ZT.ofNat (denominatorOf (ratio A B))) * ZT.ofNat ((B * one) * B))
          ((numeratorOf (ratio A B) *
              ZT.ofNat (denominatorOf (multiply (multiply (ratio one B) (natCode (A * B))) (ratio one B)))) *
            ZT.ofNat ((B * one) * B)) := by
      apply ZT.derive
      simp only [RationalArithmetic.represents, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul,
        Q.mk_one, map_one] at hL hR ⊢
      linear_combination - 𝔞(denominatorOf (ratio A B)) * hL +
        𝔞(denominatorOf (multiply (multiply (ratio one B) (natCode (A * B))) (ratio one B))) * 𝔞(B) * hR
    exact RationalNormalForm.positive_integer_cancel _ _ _ hBB hCancel
  have wfL : Γ ⊢[PRAAx] wellFormed
      (multiply (multiply (ratio one B) (natCode (A * B))) (ratio one B)) :=
    RationalArithmetic.multiply_guard _ _
  have wfR : Γ ⊢[PRAAx] wellFormed (ratio A B) :=
    normalize_well_formed (ZT.ofNat A) B hB
  exact rationalEq_of_eq (well_formed_unique _ _ wfL wfR cross)

/-- Diagonal identity `diag(1 / b_i) * diag(a_i b_i) * diag(1 / b_i) = diag(a_i / b_i)`. -/
theorem invScale_metric_sandwich (a b : PTm 2) (m x : PTm n)
    (hb : Γ ⊢[PRAAx] positiveWeights b m x) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (invScaleDiag b m x) (metric (abWeight a b) m x) m m m)
        (invScaleDiag b m x) m m m)
      (pivotRatioDiag a b m x) m m := by
  let Dinv := invScaleDiag b m x
  let Wdiag := diagMat m (weightList (abWeight a b) m x)
  have hW : Γ ⊢[PRAAx] matEq (metric (abWeight a b) m x) Wdiag m m :=
    metric_eq_diagMat (abWeight a b) m x
  have hCongr : Γ ⊢[PRAAx] matEq
      (matMul (matMul Dinv (metric (abWeight a b) m x) m m m) Dinv m m m)
      (matMul (matMul Dinv Wdiag m m m) Dinv m m m) m m :=
    matMul_congr_left Dinv m m m (matMul_congr_right Dinv m m m hW)
  have hProd : Γ ⊢[PRAAx] matEq
      (matMul (matMul Dinv Wdiag m m m) Dinv m m m)
      (diagMat m (pivotRatioList a b m x)) m m := by
    refine matEq_intro _ _ _ _ ?_
    let m₂ := Syn.shift (Syn.shift m)
    let x₂ := Syn.shift (Syn.shift x)
    let Sinv := invScaleList b m₂ x₂
    let Sw := weightList (abWeight a b) m₂ x₂
    let Spiv := pivotRatioList a b m₂ x₂
    let Dinv₂ := diagMat m₂ Sinv
    let Wdiag₂ := diagMat m₂ Sw
    let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hb₂ : Δ ⊢[PRAAx] positiveWeights b m₂ x₂ := by
      simpa only [Δ, m₂, x₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_positiveWeights, Syn.shift] using hb.shift.shift.wk.wk
    have hAssoc : Δ ⊢[PRAAx]
        rationalEq (cell (matMul (matMul Dinv₂ Wdiag₂ m₂ m₂ m₂) Dinv₂ m₂ m₂ m₂) (var 1) (var 0))
          (cell (matMul Dinv₂ (matMul Wdiag₂ Dinv₂ m₂ m₂ m₂) m₂ m₂ m₂) (var 1) (var 0)) :=
      matEq_at (matMul_assoc Dinv₂ Wdiag₂ Dinv₂ m₂ m₂ m₂ m₂) Prf.hyp1 Prf.hyp0
    have hStep1 := matMul_diag_left (Γ := Δ) Sinv (matMul Wdiag₂ Dinv₂ m₂ m₂ m₂) m₂ m₂
      (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hStep2 := matMul_diag_left (Γ := Δ) Sw Dinv₂ m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hComb : Δ ⊢[PRAAx]
        rationalEq (cell (matMul (matMul Dinv₂ Wdiag₂ m₂ m₂ m₂) Dinv₂ m₂ m₂ m₂) (var 1) (var 0))
          (multiply (entry Sinv (var 1))
            (multiply (entry Sw (var 1)) (cell Dinv₂ (var 1) (var 0)))) :=
      rationalEq_trans hAssoc
        (rationalEq_trans hStep1 (rationalEq_multiply_congr (rationalEq_refl _) hStep2))
    have hres : Δ ⊢[PRAAx]
        rationalEq (cell (matMul (matMul Dinv₂ Wdiag₂ m₂ m₂ m₂) Dinv₂ m₂ m₂ m₂) (var 1) (var 0))
          (cell (diagMat m₂ Spiv) (var 1) (var 0)) := by
      refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
      · let Δe := (var 1 ≐ var 0) :: Δ
        have hbi : Δe ⊢[PRAAx] le one (inst2 b (var 1) x₂) :=
          (positiveWeights_at hb₂ Prf.hyp1).wk
        have hD2 : Δe ⊢[PRAAx] cell Dinv₂ (var 1) (var 0) ≐ entry Sinv (var 1) :=
          diagMat_diag m₂ Sinv (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
        have hR1 : Δe ⊢[PRAAx] entry Sinv (var 1) ≐ ratio one (inst2 b (var 1) x₂) :=
          (invScaleList_read b m₂ x₂ (var 1) Prf.hyp1).wk
        have hRw : Δe ⊢[PRAAx] entry Sw (var 1) ≐
            natCode (inst2 a (var 1) x₂ * inst2 b (var 1) x₂) := by
          simpa only [abWeight_at] using (weight_read (abWeight a b) m₂ x₂ (var 1) Prf.hyp1).wk
        have hRp : Δe ⊢[PRAAx] cell (diagMat m₂ Spiv) (var 1) (var 0) ≐
            ratio (inst2 a (var 1) x₂) (inst2 b (var 1) x₂) :=
          (diagMat_diag m₂ Spiv (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqTrans
            (pivotRatioList_read a b m₂ x₂ (var 1) Prf.hyp1).wk
        have hMid : Δe ⊢[PRAAx]
            rationalEq
              (multiply (entry Sinv (var 1))
                (multiply (entry Sw (var 1)) (cell Dinv₂ (var 1) (var 0))))
              (multiply (multiply (ratio one (inst2 b (var 1) x₂))
                (natCode (inst2 a (var 1) x₂ * inst2 b (var 1) x₂)))
                (ratio one (inst2 b (var 1) x₂))) := by
          have e1 : Δe ⊢[PRAAx]
              multiply (entry Sinv (var 1))
                (multiply (entry Sw (var 1)) (cell Dinv₂ (var 1) (var 0))) ≐
              multiply (ratio one (inst2 b (var 1) x₂))
                (multiply (natCode (inst2 a (var 1) x₂ * inst2 b (var 1) x₂))
                  (ratio one (inst2 b (var 1) x₂))) :=
            multiply_congr hR1 (multiply_congr hRw (hD2.eqTrans hR1))
          exact rationalEq_of_eq (e1.eqTrans (RationalAlgebra.multiply_associative _ _ _).eqSymm)
        exact rationalEq_trans hComb.wk
          (rationalEq_trans hMid
            (rationalEq_trans (ratio_sandwich_scalar _ _ hbi) (rationalEq_of_eq hRp.eqSymm)))
      · let Δn := neg (var 1 ≐ var 0) :: Δ
        have hD0 : Δn ⊢[PRAAx] cell Dinv₂ (var 1) (var 0) ≐ scalarZero :=
          diagMat_off m₂ Sinv (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
        have hP0 : Δn ⊢[PRAAx] cell (diagMat m₂ Spiv) (var 1) (var 0) ≐ scalarZero :=
          diagMat_off m₂ Spiv (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
        have hZ : Δn ⊢[PRAAx]
            multiply (entry Sinv (var 1))
              (multiply (entry Sw (var 1)) (cell Dinv₂ (var 1) (var 0))) ≐ scalarZero :=
          (multiply_congr (.eqRefl _)
            ((multiply_congr (.eqRefl _) hD0).eqTrans (multiply_zero_right _))).eqTrans
            (multiply_zero_right _)
        exact rationalEq_trans hComb.wk (rationalEq_of_eq (hZ.eqTrans hP0.eqSymm))
    simpa only [Δ, m₂, x₂, Dinv, Wdiag, Dinv₂, Wdiag₂, Sinv, Sw, Spiv, invScaleDiag, Syn.shift,
      subst_matMul, subst_diagMat, subst_invScaleList, subst_weightList, subst_pivotRatioList]
      using hres
  exact matEq_trans hCongr (matEq_trans hProd (matEq_symm (diagonal_eq_diagMat _ m)))

private theorem gramMatrix_eq_matMul (H B m : PTm n) :
    Γ ⊢[PRAAx] matEq (gramMatrix H B m)
      (matMul (matMul (transpose B m m) H m m m) B m m m) m m := by
  let P := product (transpose B m m) H m
  have hp1 : Γ ⊢[PRAAx] matEq P (matMul (transpose B m m) H m m m) m m :=
    matEq_symm (matEq_matMul_product (transpose B m m) H m)
  have hp2 : Γ ⊢[PRAAx] matEq (gramMatrix H B m) (matMul P B m m m) m m :=
    matEq_symm (matEq_matMul_product P B m)
  exact matEq_trans hp2 (matMul_congr_left B m m m hp1)

private theorem matMul_congr_matEq {A A' B B' m : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' m m) (hB : Γ ⊢[PRAAx] matEq B B' m m) :
    Γ ⊢[PRAAx] matEq (matMul A B m m m) (matMul A' B' m m m) m m :=
  matEq_trans (matMul_congr_left B m m m hA) (matMul_congr_right A' m m m hB)

private theorem gramMatrix_congr_matEq {H H' B B' m : PTm n}
    (hH : Γ ⊢[PRAAx] matEq H H' m m) (hB : Γ ⊢[PRAAx] matEq B B' m m) :
    Γ ⊢[PRAAx] matEq (gramMatrix H B m) (gramMatrix H' B' m) m m := by
  have hBT : Γ ⊢[PRAAx] matEq (transpose B m m) (transpose B' m m) m m :=
    transpose_congr_matEq hB
  have hMid : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose B m m) H m m m) B m m m)
      (matMul (matMul (transpose B' m m) H' m m m) B' m m m) m m :=
    matMul_congr_matEq (matMul_congr_matEq hBT hH) hB
  exact matEq_trans (gramMatrix_eq_matMul H B m)
    (matEq_trans hMid (matEq_symm (gramMatrix_eq_matMul H' B' m)))

/-- **Scaled-Frame Certificate Identity (`Cᵀ W C = Uᵀ diag(a_i / b_i) U`)**:
For `1 ≤ b_i` (`i < m`), `W = metric (abWeight a b) m x`, and `C = scaledFrame b U m x`,
`certified (abWeight a b) C m x` agrees cellwise with `gramMatrix (pivotRatioDiag a b m x) U m`. -/
theorem scaled_frame_certificate (a b : PTm 2) (U m x : PTm n)
    (hb : Γ ⊢[PRAAx] positiveWeights b m x) :
    Γ ⊢[PRAAx] sameCells
      (certified (abWeight a b) (scaledFrame b U m x) m x)
      (gramMatrix (pivotRatioDiag a b m x) U m) m := by
  let W := metric (abWeight a b) m x
  let C := scaledFrame b U m x
  let Dinv := invScaleDiag b m x
  let Drat := pivotRatioDiag a b m x
  have hC : Γ ⊢[PRAAx] matEq C (matMul Dinv U m m m) m m := scaledFrame_eq_matMul b U m x
  have hCT : Γ ⊢[PRAAx] matEq (transpose C m m) (matMul (transpose U m m) Dinv m m m) m m :=
    matEq_trans (transpose_congr_matEq hC)
      (matEq_trans (transpose_matMul Dinv U m m m)
        (matMul_congr_right (transpose U m m) m m m (transpose_diagMat m (invScaleList b m x))))
  have s1 : Γ ⊢[PRAAx] matEq (certified (abWeight a b) C m x)
      (matMul (matMul (matMul (transpose U m m) Dinv m m m) W m m m) (matMul Dinv U m m m) m m m) m m :=
    matEq_trans (gramMatrix_eq_matMul W C m) (matMul_congr_matEq (matMul_congr_left W m m m hCT) hC)
  have a1 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose U m m) Dinv m m m) W m m m)
      (matMul (transpose U m m) (matMul Dinv W m m m) m m m) m m :=
    matMul_assoc (transpose U m m) Dinv W m m m m
  have a2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose U m m) (matMul Dinv W m m m) m m m) (matMul Dinv U m m m) m m m)
      (matMul (transpose U m m) (matMul (matMul Dinv W m m m) (matMul Dinv U m m m) m m m) m m m) m m :=
    matMul_assoc (transpose U m m) (matMul Dinv W m m m) (matMul Dinv U m m m) m m m m
  have a3 : Γ ⊢[PRAAx] matEq
      (matMul (matMul Dinv W m m m) (matMul Dinv U m m m) m m m)
      (matMul (matMul (matMul Dinv W m m m) Dinv m m m) U m m m) m m :=
    matEq_symm (matMul_assoc (matMul Dinv W m m m) Dinv U m m m m)
  have a4 : Γ ⊢[PRAAx] matEq
      (matMul (transpose U m m) (matMul (matMul (matMul Dinv W m m m) Dinv m m m) U m m m) m m m)
      (matMul (matMul (transpose U m m) (matMul (matMul Dinv W m m m) Dinv m m m) m m m) U m m m) m m :=
    matEq_symm (matMul_assoc (transpose U m m) (matMul (matMul Dinv W m m m) Dinv m m m) U m m m m)
  have s2 : Γ ⊢[PRAAx] matEq (certified (abWeight a b) C m x)
      (matMul (matMul (transpose U m m) (matMul (matMul Dinv W m m m) Dinv m m m) m m m) U m m m) m m :=
    matEq_trans s1
      (matEq_trans (matMul_congr_left (matMul Dinv U m m m) m m m a1)
        (matEq_trans a2
          (matEq_trans (matMul_congr_right (transpose U m m) m m m a3) a4)))
  have s3 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose U m m) (matMul (matMul Dinv W m m m) Dinv m m m) m m m) U m m m)
      (gramMatrix Drat U m) m m :=
    matEq_trans
      (matMul_congr_left U m m m
        (matMul_congr_right (transpose U m m) m m m (invScale_metric_sandwich a b m x hb)))
      (matEq_symm (gramMatrix_eq_matMul Drat U m))
  exact matEq_to_sameCells (matEq_trans s2 s3)

/-- If `H₀` agrees cellwise with `Uᵀ diag(a_i / b_i) U`, then `H₀` is certified by the natural
weights `a_i * b_i` and the row-scaled frame `C = scaledFrame b U m x`. -/
theorem scaled_frame_matches_metric (a b : PTm 2) (H0 U m x : PTm n)
    (hb : Γ ⊢[PRAAx] positiveWeights b m x)
    (hH0 : Γ ⊢[PRAAx] sameCells H0 (gramMatrix (pivotRatioDiag a b m x) U m) m) :
    Γ ⊢[PRAAx] sameCells H0 (certified (abWeight a b) (scaledFrame b U m x) m x) m :=
  matEq_to_sameCells (matEq_trans (sameCells_to_matEq hH0)
    (matEq_symm (sameCells_to_matEq (scaled_frame_certificate a b U m x hb))))

/-- Lower-triangular presentation `H₀ = L diag(a_i / b_i) Lᵀ` (`U = Lᵀ`). -/
theorem scaled_frame_lower_matches_metric (a b : PTm 2) (H0 L m x : PTm n)
    (hb : Γ ⊢[PRAAx] positiveWeights b m x)
    (hH0 : Γ ⊢[PRAAx] sameCells H0 (gramMatrix (pivotRatioDiag a b m x) (transpose L m m) m) m) :
    Γ ⊢[PRAAx] sameCells H0 (certified (abWeight a b) (scaledFrameFromLower b L m x) m x) m :=
  scaled_frame_matches_metric a b H0 (transpose L m m) m x hb hH0

theorem invScaleBody_nonzero_all (b : PTm 2) (m x : PTm n)
    (hb : Γ ⊢[PRAAx] positiveWeights b m x) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (inst2 (invScaleBody b) (var 0) (Syn.shift x))) := by
  ipra_enter [hi] with [hb' := hb] using [subst_positiveWeights, subst_nonzero]
  rw [invScaleBody_at]
  have hbi := positiveWeights_at hb' hi
  exact (value_of_representation two (ratio one (inst2 b (var 0) (Syn.shift x)))
    (inst2 b (var 0) (Syn.shift x)) (ZT.ofNat one) prime_two
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one))
    hbi (ratio_represents one _ hbi)).andE₁

theorem scaled_frame_upper_triangular (b : PTm 2) (U m x : PTm n)
    (hTri : Γ ⊢[PRAAx] upperTriangular U m) :
    Γ ⊢[PRAAx] upperTriangular (scaledFrame b U m x) m :=
  row_scale_upper_triangular (invScaleBody b) U m x hTri

theorem scaled_frame_nonzero (b : PTm 2) (U m x : PTm n)
    (hb : Γ ⊢[PRAAx] positiveWeights b m x)
    (hTri : Γ ⊢[PRAAx] upperTriangular U m) (hDiag : Γ ⊢[PRAAx] nonzeroDiagonal U m) :
    Γ ⊢[PRAAx] nonzero (determinant (scaledFrame b U m x) m) :=
  row_scale_upper_triangular_nonzero (invScaleBody b) U m x
    (invScaleBody_nonzero_all b m x hb) hTri hDiag

/-! ## Section 2: General Column & Witness Transformation (`Y' = C Y`, `D_p' = D_p C⁻¹`) -/

/-- Transformed columns `Y' = C Y`. -/
def transformedColumns (C Y m : PTm n) : PTm n := product C Y m

ipra_subst transformedColumns [subst_product]

/-- Transformed local projector witness `D_p' = D_p C⁻¹`. -/
def transformedWitness (Dp C m : PTm n) : PTm n := product Dp (ratInv C m) m

ipra_subst transformedWitness [subst_product, subst_ratInv]

/-- Every runtime rational determinant `determinant A m` is `wellFormed`. -/
theorem wellFormed_determinant (A m : PTm n) :
    Γ ⊢[PRAAx] wellFormed (determinant A m) :=
  RationalFiniteSum.sum_well_formed signedBody (Foundations.RuntimePermutationWords.count m)
    (pairT A m)

/-- Any two matrices whose runtime determinants are `rationalEq` have *literally equal*
canonical determinant codes `determinant A m ≐ determinant B m` (same numerator and denominator). -/
theorem determinant_code_eq_of_rationalEq {A B m : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (determinant A m) (determinant B m)) :
    Γ ⊢[PRAAx] determinant A m ≐ determinant B m :=
  well_formed_unique (determinant A m) (determinant B m)
    (wellFormed_determinant A m) (wellFormed_determinant B m)
    (rational_cross (determinant A m) (determinant B m) h)

/-- Any two matrices with `sameCells A B m` have literally equal canonical determinant codes. -/
theorem determinant_code_eq_of_sameCells {A B m : PTm n}
    (h : Γ ⊢[PRAAx] sameCells A B m) :
    Γ ⊢[PRAAx] determinant A m ≐ determinant B m :=
  determinant_code_eq_of_rationalEq (determinant_congr_matEq A B m (sameCells_to_matEq h))

/-- Every square matrix product `product A B m` has canonical `wellFormed` entries on `m × m`. -/
theorem wellFormedRect_product (A B m : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (product A B m) m m := by
  refine wellFormedRect_intro _ _ _ ?_
  simp only [Syn.shift, subst_product]
  exact wellFormed_congr (product_cell _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
    (RationalFiniteSum.sum_well_formed columnBody _ _)

/-- Two `product` matrices that agree up to `sameCells` have *literally equal* cell codes
`cell (product A B m) i j ≐ cell (product C D m) i j` for all `i, j < m`. -/
theorem product_cell_code_eq {A B C D m i j : PTm n}
    (h : Γ ⊢[PRAAx] sameCells (product A B m) (product C D m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (product A B m) i j ≐ cell (product C D m) i j :=
  well_formed_unique _ _
    (wellFormedRect_at (wellFormedRect_product A B m) hi hj)
    (wellFormedRect_at (wellFormedRect_product C D m) hi hj)
    (rational_cross _ _ (cell_at _ _ m i j h hi hj))

private theorem integralMatrix_of_product_sameCells (p A B C D m : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (product A B m) (product C D m) m)
    (hCD : Γ ⊢[PRAAx] integralMatrix p (product C D m) m) :
    Γ ⊢[PRAAx] integralMatrix p (product A B m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi, hj] with [hs := h, hCD' := hCD]
    using [subst_sameCells, subst_integralMatrix, subst_integral, subst_cell, subst_product]
  let s2 (t : PTm n) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t)
  let Δ := lt (var 0) (s2 m) :: lt (var 1) (s2 m) :: Γ.map (Fm.shift ∘ Fm.shift)
  have ceq := product_cell_code_eq hs hi hj
  have row : Δ ⊢[PRAAx] integralRow (s2 p) (product (s2 C) (s2 D) (s2 m)) (s2 m) (var 1) := by
    ipra_elim hCD' at (var 1) with [hi] using [integralMatrix, subst_integralRow]
  have cellInt : Δ ⊢[PRAAx] integral (s2 p) (cell (product (s2 C) (s2 D) (s2 m)) (var 1) (var 0)) := by
    ipra_elim row at (var 0) with [hj] using [integralRow, subst_integral, subst_cell]
  exact RationalMatrixAlgebra.integral_congr (.eqRefl _) ceq.eqSymm cellInt

private theorem integerMatrix_of_product_sameCells (A B C D m : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (product A B m) (product C D m) m)
    (hCD : Γ ⊢[PRAAx] integerMatrix (product C D m) m) :
    Γ ⊢[PRAAx] integerMatrix (product A B m) m := by
  unfold integerMatrix integerRow
  ipra_enter [hi, hj] with [hs := h, hCD' := hCD]
    using [subst_sameCells, subst_integerMatrix, subst_denominatorOf, subst_cell, subst_product,
      subst_one']
  let s2 (t : PTm n) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t)
  let Δ := lt (var 0) (s2 m) :: lt (var 1) (s2 m) :: Γ.map (Fm.shift ∘ Fm.shift)
  have ceq := product_cell_code_eq hs hi hj
  have row : Δ ⊢[PRAAx] integerRow (product (s2 C) (s2 D) (s2 m)) (s2 m) (var 1) := by
    ipra_elim hCD' at (var 1) with [hi] using [integerMatrix, subst_integerRow]
  have cellDen : Δ ⊢[PRAAx]
      denominatorOf (cell (product (s2 C) (s2 D) (s2 m)) (var 1) (var 0)) ≐ one := by
    ipra_elim row at (var 0) with [hj] using [integerRow, subst_denominatorOf, subst_cell, one]
  exact (RationalMatrixAlgebra.denominatorOf_congr ceq).eqTrans cellDen

/-- **Transformed Gram Identity (`(Y')ᵀ W Y' = Yᵀ H₀ Y`)**:
Whenever `sameCells H₀ (gramMatrix W C m) m` (in particular `sameCells H₀ (certified w C m x) m`
for `W = metric w m x`), `Y' = transformedColumns C Y m` satisfies
`sameCells (gramMatrix W Y' m) (gramMatrix H₀ Y m) m`. -/
theorem transformed_gram_sameCells (H0 W C Y m : PTm n)
    (hCert : Γ ⊢[PRAAx] sameCells H0 (gramMatrix W C m) m) :
    Γ ⊢[PRAAx] sameCells (gramMatrix W (transformedColumns C Y m) m) (gramMatrix H0 Y m) m := by
  let Y' := transformedColumns C Y m
  have hY' : Γ ⊢[PRAAx] matEq Y' (matMul C Y m m m) m m :=
    matEq_symm (matEq_matMul_product C Y m)
  have hY'T : Γ ⊢[PRAAx] matEq (transpose Y' m m)
      (matMul (transpose Y m m) (transpose C m m) m m m) m m :=
    matEq_trans (transpose_congr_matEq hY') (transpose_matMul C Y m m m)
  have s1 : Γ ⊢[PRAAx] matEq (gramMatrix W Y' m)
      (matMul (matMul (matMul (transpose Y m m) (transpose C m m) m m m) W m m m)
        (matMul C Y m m m) m m m) m m :=
    matEq_trans (gramMatrix_eq_matMul W Y' m)
      (matMul_congr_matEq (matMul_congr_left W m m m hY'T) hY')
  have a1 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose Y m m) (transpose C m m) m m m) W m m m)
      (matMul (transpose Y m m) (matMul (transpose C m m) W m m m) m m m) m m :=
    matMul_assoc (transpose Y m m) (transpose C m m) W m m m m
  have a2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose Y m m) (matMul (transpose C m m) W m m m) m m m)
        (matMul C Y m m m) m m m)
      (matMul (transpose Y m m)
        (matMul (matMul (transpose C m m) W m m m) (matMul C Y m m m) m m m) m m m) m m :=
    matMul_assoc (transpose Y m m) (matMul (transpose C m m) W m m m) (matMul C Y m m m) m m m m
  have a3 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose C m m) W m m m) (matMul C Y m m m) m m m)
      (matMul (matMul (matMul (transpose C m m) W m m m) C m m m) Y m m m) m m :=
    matEq_symm (matMul_assoc (matMul (transpose C m m) W m m m) C Y m m m m)
  have a4 : Γ ⊢[PRAAx] matEq
      (matMul (transpose Y m m)
        (matMul (matMul (matMul (transpose C m m) W m m m) C m m m) Y m m m) m m m)
      (matMul (matMul (transpose Y m m)
        (matMul (matMul (transpose C m m) W m m m) C m m m) m m m) Y m m m) m m :=
    matEq_symm (matMul_assoc (transpose Y m m)
      (matMul (matMul (transpose C m m) W m m m) C m m m) Y m m m m)
  have hCWC : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose C m m) W m m m) C m m m) H0 m m :=
    matEq_trans (matEq_symm (gramMatrix_eq_matMul W C m)) (matEq_symm (sameCells_to_matEq hCert))
  have s2 : Γ ⊢[PRAAx] matEq (gramMatrix W Y' m)
      (matMul (matMul (transpose Y m m)
        (matMul (matMul (transpose C m m) W m m m) C m m m) m m m) Y m m m) m m :=
    matEq_trans s1
      (matEq_trans (matMul_congr_left (matMul C Y m m m) m m m a1)
        (matEq_trans a2
          (matEq_trans (matMul_congr_right (transpose Y m m) m m m a3) a4)))
  have s3 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose Y m m)
        (matMul (matMul (transpose C m m) W m m m) C m m m) m m m) Y m m m)
      (gramMatrix H0 Y m) m m :=
    matEq_trans (matMul_congr_left Y m m m (matMul_congr_right (transpose Y m m) m m m hCWC))
      (matEq_symm (gramMatrix_eq_matMul H0 Y m))
  exact matEq_to_sameCells (matEq_trans s2 s3)

/-- Literal canonical determinant-code equality
`determinant (gramMatrix W (transformedColumns C Y m) m) m ≐ determinant (gramMatrix H₀ Y m) m`. -/
theorem transformed_gram_determinant_eq (H0 W C Y m : PTm n)
    (hCert : Γ ⊢[PRAAx] sameCells H0 (gramMatrix W C m) m) :
    Γ ⊢[PRAAx] determinant (gramMatrix W (transformedColumns C Y m) m) m ≐
      determinant (gramMatrix H0 Y m) m :=
  determinant_code_eq_of_sameCells (transformed_gram_sameCells H0 W C Y m hCert)

/-- Cancellation `D_p' Y' = (D_p C⁻¹)(C Y) = D_p Y` up to `sameCells`. -/
theorem transformed_witness_columns_sameCells (Dp C Y m : PTm n)
    (hC : Γ ⊢[PRAAx] nonzero (determinant C m)) :
    Γ ⊢[PRAAx] sameCells
      (product (transformedWitness Dp C m) (transformedColumns C Y m) m)
      (product Dp Y m) m := by
  let Dp' := transformedWitness Dp C m
  let Y' := transformedColumns C Y m
  let Cinv := ratInv C m
  have hDp' : Γ ⊢[PRAAx] matEq Dp' (matMul Dp Cinv m m m) m m :=
    matEq_symm (matEq_matMul_product Dp Cinv m)
  have hY' : Γ ⊢[PRAAx] matEq Y' (matMul C Y m m m) m m :=
    matEq_symm (matEq_matMul_product C Y m)
  have s1 : Γ ⊢[PRAAx] matEq (product Dp' Y' m)
      (matMul (matMul Dp Cinv m m m) (matMul C Y m m m) m m m) m m :=
    matEq_trans (matEq_symm (matEq_matMul_product Dp' Y' m)) (matMul_congr_matEq hDp' hY')
  have s2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul Dp Cinv m m m) (matMul C Y m m m) m m m)
      (matMul Dp (matMul (matMul Cinv C m m m) Y m m m) m m m) m m :=
    matEq_trans (matMul_assoc Dp Cinv (matMul C Y m m m) m m m m)
      (matMul_congr_right Dp m m m (matEq_symm (matMul_assoc Cinv C Y m m m m)))
  have s3 : Γ ⊢[PRAAx] matEq
      (matMul Dp (matMul (matMul Cinv C m m m) Y m m m) m m m)
      (product Dp Y m) m m :=
    matEq_trans
      (matMul_congr_right Dp m m m
        (matEq_trans (matMul_congr_left Y m m m (ratInv_mul_left C m hC))
          (matMul_id_left Y m m)))
      (matEq_matMul_product Dp Y m)
  exact matEq_to_sameCells (matEq_trans s1 (matEq_trans s2 s3))

/-- **Replayed Entry Invariance (`(D_p' Y') V_p = (D_p Y) V_p`)**:
All replayed cells of `(D_p' Y') V_p` agree with `(D_p Y) V_p` (`sameCells`, and literally cell by cell). -/
theorem transformed_replay_sameCells (Dp C Y Vp m : PTm n)
    (hC : Γ ⊢[PRAAx] nonzero (determinant C m)) :
    Γ ⊢[PRAAx] sameCells
      (product (product (transformedWitness Dp C m) (transformedColumns C Y m) m) Vp m)
      (product (product Dp Y m) Vp m) m := by
  let P' := product (transformedWitness Dp C m) (transformedColumns C Y m) m
  let P := product Dp Y m
  have hP : Γ ⊢[PRAAx] matEq P' P m m :=
    sameCells_to_matEq (transformed_witness_columns_sameCells Dp C Y m hC)
  exact matEq_to_sameCells
    (matEq_trans (matEq_symm (matEq_matMul_product P' Vp m))
      (matEq_trans (matMul_congr_left Vp m m m hP) (matEq_matMul_product P Vp m)))

/-- Literal cellwise code equality `cell ((D_p' Y') V_p) i j ≐ cell ((D_p Y) V_p) i j` for `i, j < m`. -/
theorem transformed_replay_cell_eq (Dp C Y Vp m i j : PTm n)
    (hC : Γ ⊢[PRAAx] nonzero (determinant C m))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx]
      cell (product (product (transformedWitness Dp C m) (transformedColumns C Y m) m) Vp m) i j ≐
        cell (product (product Dp Y m) Vp m) i j :=
  product_cell_code_eq (transformed_replay_sameCells Dp C Y Vp m hC) hi hj

/-- Exact equivalence of `integralMatrix p` on replayed entries `(D_p' Y') V_p` and `(D_p Y) V_p`. -/
theorem transformed_replay_integral_iff (p Dp C Y Vp m : PTm n)
    (hC : Γ ⊢[PRAAx] nonzero (determinant C m)) :
    Γ ⊢[PRAAx] Fm.iff
      (integralMatrix p
        (product (product (transformedWitness Dp C m) (transformedColumns C Y m) m) Vp m) m)
      (integralMatrix p (product (product Dp Y m) Vp m) m) := by
  have hs := transformed_replay_sameCells Dp C Y Vp m hC
  have hsSymm : Γ ⊢[PRAAx] sameCells (product (product Dp Y m) Vp m)
      (product (product (transformedWitness Dp C m) (transformedColumns C Y m) m) Vp m) m :=
    matEq_to_sameCells (matEq_symm (sameCells_to_matEq hs))
  exact .andI
    (.impI (integralMatrix_of_product_sameCells p _ _ _ _ m hsSymm.wk Prf.hyp0))
    (.impI (integralMatrix_of_product_sameCells p _ _ _ _ m hs.wk Prf.hyp0))

/-- Exact equivalence of `integerMatrix` on replayed entries `(D_p' Y') V_p` and `(D_p Y) V_p`. -/
theorem transformed_replay_integer_iff (Dp C Y Vp m : PTm n)
    (hC : Γ ⊢[PRAAx] nonzero (determinant C m)) :
    Γ ⊢[PRAAx] Fm.iff
      (integerMatrix
        (product (product (transformedWitness Dp C m) (transformedColumns C Y m) m) Vp m) m)
      (integerMatrix (product (product Dp Y m) Vp m) m) := by
  have hs := transformed_replay_sameCells Dp C Y Vp m hC
  have hsSymm : Γ ⊢[PRAAx] sameCells (product (product Dp Y m) Vp m)
      (product (product (transformedWitness Dp C m) (transformedColumns C Y m) m) Vp m) m :=
    matEq_to_sameCells (matEq_symm (sameCells_to_matEq hs))
  exact .andI
    (.impI (integerMatrix_of_product_sameCells _ _ _ _ m hsSymm.wk Prf.hyp0))
    (.impI (integerMatrix_of_product_sameCells _ _ _ _ m hs.wk Prf.hyp0))

/-! ## Section 3: Exact Prime-Valuation Shifts (`j_p = ∑_{i < m} v_p(b_i)`) and Fee Invariance -/

/-- Natural body `(i, p ⊕ x) ↦ val p (b(i, x))`. -/
def scaleValuationBody (b : PTm 2) : PTm 2 :=
  val (fstT (var 1)) (inst2 b (var 0) (sndT (var 1)))

/-- Natural exponent sum `∑_{i < m} val p (b(i, x))`. -/
def scaleValuationSum (b : PTm 2) (p m x : PTm n) : PTm n :=
  ap2 (sumF (scaleValuationBody b)) m (pairT p x)

/-- Signed valuation shift `j_p = ZT.ofNat (∑_{i < m} val p (b(i, x)))`. -/
def scaleValuationShift (b : PTm 2) (p m x : PTm n) : ZT n :=
  ZT.ofNat (scaleValuationSum b p m x)

private theorem scaleValuationBody_at (b : PTm 2) (p x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaleValuationBody b) i (pairT p x) ≐ val p (inst2 b i x) := by
  have eqLhs : inst2 (scaleValuationBody b) i (pairT p x) =
      val (fstT (pairT p x)) (inst2 b i (sndT (pairT p x))) := by
    change Syn.subst ![i, pairT p x] (val (fstT (var 1)) (inst2 b (var 0) (sndT (var 1)))) = _
    simp only [AnalyticNumberTheory.FactorVector.subst_val,
      subst_fstT, subst_sndT, subst_inst2, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [eqLhs]
  have hbCongr : Γ ⊢[PRAAx] inst2 b i (sndT (pairT p x)) ≐ inst2 b i x := by
    ipra_congr (inst2 b (var 0) (var 1) : PTm 2) with [.eqRefl i, snd_pair p x] using [subst_inst2]
  ipra_congr (val (var 0) (var 1) : PTm 2) with [fst_pair p x, hbCongr]
    using [AnalyticNumberTheory.FactorVector.subst_val]

private theorem value_scalarOne (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero scalarOne ⋏ ZT.eq (value p scalarOne) (ZT.ofNat zero) := by
  have h := value_of_representation p scalarOne one (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one) (normalize_preserves_value (ZT.ofNat one) one (le_refl one))
  have num0 : Γ ⊢[PRAAx] val p (zabs (ZT.ofNat one)) ≐ zero :=
    (val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)
  have den0 : Γ ⊢[PRAAx] val p one ≐ zero := val_one hp.andE₁
  have h0 : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat one)), val p one⟩ : ZT n) (ZT.ofNat zero) :=
    ZT.eq_of_parts num0 den0
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq h0)))

/-- Prime valuation of `det(C⁻¹)` equals `- v_p(det C)`. -/
theorem ratInv_determinant_valuation (p C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hC : Γ ⊢[PRAAx] nonzero (determinant C m)) :
    Γ ⊢[PRAAx] nonzero (determinant (ratInv C m) m) ⋏
      ZT.eq (value p (determinant (ratInv C m) m)) (- value p (determinant C m)) := by
  have hCinv := ratInv_nonzero_det C m hC
  have hEqOne : Γ ⊢[PRAAx]
      rationalEq (multiply (determinant C m) (determinant (ratInv C m) m)) scalarOne :=
    rationalEq_trans (rationalEq_symm (determinant_matMul C (ratInv C m) m))
      (rationalEq_trans (determinant_congr_matEq _ _ m (ratInv_mul_right C m hC))
        (determinant_identityMat m))
  have hOne := value_scalarOne p hp
  have hMul := value_multiply p (determinant C m) (determinant (ratInv C m) m) hp hC hCinv
  have hVal := congr_value p _ scalarOne hp hOne.andE₁ hEqOne
  refine .andI hCinv (ZT.derive ?_)
  have e1 := ZT.toZ_eq hMul.andE₂
  have e2 := (ZT.toZ_eq hVal.andE₂).trans (ZT.toZ_eq hOne.andE₂)
  simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e1 e2 ⊢
  linear_combination e2 - e1

/-- Prime valuation of `det(D_p') = det(D_p C⁻¹)` equals `v_p(det D_p) - v_p(det C)`. -/
theorem transformed_witness_valuation (p Dp C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hDp : Γ ⊢[PRAAx] nonzero (determinant Dp m))
    (hC : Γ ⊢[PRAAx] nonzero (determinant C m)) :
    Γ ⊢[PRAAx] nonzero (determinant (transformedWitness Dp C m) m) ⋏
      ZT.eq (value p (determinant (transformedWitness Dp C m) m))
        (value p (determinant Dp m) - value p (determinant C m)) := by
  have hInv := ratInv_determinant_valuation p C m hp hC
  have hMul := value_multiply p (determinant Dp m) (determinant (ratInv C m) m) hp hDp hInv.andE₁
  have hProd := congr_value p (determinant (transformedWitness Dp C m) m) _ hp hMul.andE₁
    (determinant_product Dp (ratInv C m) m)
  refine .andI hProd.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hProd.andE₂
  have e2 := ZT.toZ_eq hMul.andE₂
  have e3 := ZT.toZ_eq hInv.andE₂
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg] at e1 e2 e3 ⊢
  linear_combination e1 + e2 + e3

/-- Whenever `sameCells H₀ (gramMatrix W C m) m`, `v_p(det W) = v_p(det H₀) - 2 v_p(det C)`. -/
theorem certified_metric_valuation_shift (p H0 W C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hCert : Γ ⊢[PRAAx] sameCells H0 (gramMatrix W C m) m)
    (hW : Γ ⊢[PRAAx] nonzero (determinant W m))
    (hC : Γ ⊢[PRAAx] nonzero (determinant C m)) :
    Γ ⊢[PRAAx] nonzero (determinant H0 m) ⋏
      ZT.eq (value p (determinant W m))
        (value p (determinant H0 m) - ZT.ofNat two * value p (determinant C m)) := by
  have hGram := gram_matrix_value p W C m hp hW hC
  have hEq := congr_value p (determinant H0 m) (determinant (gramMatrix W C m) m) hp hGram.andE₁
    (determinant_congr_matEq H0 (gramMatrix W C m) m (sameCells_to_matEq hCert))
  refine .andI hEq.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hEq.andE₂
  have e2 := ZT.toZ_eq hGram.andE₂
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul] at e1 e2 ⊢
  linear_combination - e1 - e2

private theorem value_invScale (p B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] nonzero (ratio one B) ⋏
      ZT.eq (value p (ratio one B)) (- ZT.ofNat (val p B)) := by
  have h := value_of_representation p (ratio one B) B (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one))
    hB (ratio_represents one B hB)
  have num0 : Γ ⊢[PRAAx] val p (zabs (ZT.ofNat one)) ≐ zero :=
    (val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)
  have hNeg : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat one)), val p B⟩ : ZT n)
      (- ZT.ofNat (val p B)) :=
    ZT.eq_of_parts num0 (.eqRefl (val p B))
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq hNeg)))

private theorem invScaleDiag_valuation (b : PTm 2) (p m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] positiveWeights b m x) :
    Γ ⊢[PRAAx] nonzero (determinant (invScaleDiag b m x) m) ⋏
      ZT.eq (value p (determinant (invScaleDiag b m x) m)) (- scaleValuationShift b p m x) := by
  let S := invScaleList b m x
  have hNZ : Γ ⊢[PRAAx] nonzeroEntries S m := by
    unfold nonzeroEntries
    ipra_enter [hi] with [hb' := hb] using [S, subst_invScaleList, subst_positiveWeights,
      subst_nonzero, subst_entry]
    let m₁ := Syn.shift m
    let x₁ := Syn.shift x
    have hbi := positiveWeights_at hb' hi
    have hRead := invScaleList_read b m₁ x₁ (var 0) hi
    have hV := value_invScale two (inst2 b (var 0) x₁) prime_two hbi
    exact (congr_value two _ _ prime_two hV.andE₁ (rationalEq_of_eq hRead)).andE₁
  have hDiagVal := diagonal_determinant_valuation p S m hp hNZ
  have hDetEq : Γ ⊢[PRAAx] rationalEq (determinant (invScaleDiag b m x) m)
      (determinant (diagonal S m) m) :=
    determinant_congr_matEq (invScaleDiag b m x) (diagonal S m) m
      (matEq_symm (diagonal_eq_diagMat S m))
  have hValEq := congr_value p (determinant (invScaleDiag b m x) m) (determinant (diagonal S m) m)
    hp hDiagVal.andE₁ hDetEq
  have hSumEq : ZT.toZ Γ (diagonalValuation p S m) =
      ZT.toZ Γ ((- ZB.ofNat (scaleValuationBody b)).sum m (pairT p x)) := by
    refine ZB.toZ_sum_congr valueBody (- ZB.ofNat (scaleValuationBody b))
      (pairT p S) (pairT p x) m ?_
    ipra_enter [hi] with [hp' := hp, hb' := hb]
      using [S, ZB.subst_val, subst_pairT, subst_invScaleList,
        AnalyticNumberTheory.Fermat.subst_prime, subst_positiveWeights]
    let p₁ := Syn.subst (fun i => var i.succ) p
    let m₁ := Syn.subst (fun i => var i.succ) m
    let x₁ := Syn.subst (fun i => var i.succ) x
    let S₁ := invScaleList b m₁ x₁
    let Δ₁ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hVbody := value_body_at (Γ := Δ₁) p₁ S₁ (var 0)
    have hRead := invScaleList_read b m₁ x₁ (var 0) hi
    have hbi := positiveWeights_at hb' hi
    have hInv := value_invScale p₁ (inst2 b (var 0) x₁) hp' hbi
    have hEntryVal := congr_value p₁ (entry S₁ (var 0)) (ratio one (inst2 b (var 0) x₁))
      hp' hInv.andE₁ (rationalEq_of_eq hRead)
    have hPos0 : Δ₁ ⊢[PRAAx] zero ≐ ((- ZB.ofNat (scaleValuationBody b)).val (var 0) (pairT p₁ x₁)).pos := by
      change Δ₁ ⊢[PRAAx] zero ≐ inst2 (zero : PTm 2) (var 0) (pairT p₁ x₁)
      simp only [inst2, ConciseIPRA.PTm.subst_zero]
      exact .eqRefl zero
    have hScaleAt : Δ₁ ⊢[PRAAx]
        val p₁ (inst2 b (var 0) x₁) ≐
          ((- ZB.ofNat (scaleValuationBody b)).val (var 0) (pairT p₁ x₁)).neg :=
      (scaleValuationBody_at (Γ := Δ₁) b p₁ x₁ (var 0)).eqSymm
    have hRhsEq : Δ₁ ⊢[PRAAx]
        ZT.eq (- ZT.ofNat (val p₁ (inst2 b (var 0) x₁)))
          ((- ZB.ofNat (scaleValuationBody b)).val (var 0) (pairT p₁ x₁)) :=
      ZT.eq_of_parts hPos0 hScaleAt
    exact ZT.derive ((ZT.toZ_eq hVbody).trans
      ((ZT.toZ_eq hEntryVal.andE₂).trans ((ZT.toZ_eq hInv.andE₂).trans (ZT.toZ_eq hRhsEq))))
  refine .andI hValEq.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq hValEq.andE₂, ZT.toZ_eq hDiagVal.andE₂, hSumEq,
    ZB.toZ_sum_neg, ZB.toZ_sum_ofNat]
  simp only [scaleValuationShift, scaleValuationSum, ZT.toZ_neg, ZT.toZ_ofNat]

/-- **Prime Valuation of `det C` (`v_p(det C) = - j_p`)**:
For unit upper-triangular `U` (`upperTriangular U m`, `unitDiagonal U m`) and positive `b_i`,
`C = scaledFrame b U m x` has `nonzero (determinant C m)` and
`value p (determinant C m) = - scaleValuationShift b p m x`. -/
theorem scaled_frame_determinant_valuation (b : PTm 2) (p U m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] positiveWeights b m x)
    (hTri : Γ ⊢[PRAAx] upperTriangular U m) (hUnit : Γ ⊢[PRAAx] unitDiagonal U m) :
    Γ ⊢[PRAAx] nonzero (determinant (scaledFrame b U m x) m) ⋏
      ZT.eq (value p (determinant (scaledFrame b U m x) m))
        (- scaleValuationShift b p m x) := by
  let Dinv := invScaleDiag b m x
  have hD := invScaleDiag_valuation b p m x hp hb
  have hUdet := unit_upper_triangular_determinant U m hTri hUnit
  have hUNZ := unit_upper_triangular_nonzero U m hTri hUnit
  have hOne := value_scalarOne p hp
  have hUVal := congr_value p (determinant U m) scalarOne hp hOne.andE₁ hUdet
  have hMul := value_multiply p (determinant Dinv m) (determinant U m) hp hD.andE₁ hUNZ
  have hCeq : Γ ⊢[PRAAx] rationalEq (determinant (scaledFrame b U m x) m)
      (multiply (determinant Dinv m) (determinant U m)) :=
    rationalEq_trans (determinant_congr_matEq _ _ m (scaledFrame_eq_matMul b U m x))
      (determinant_matMul Dinv U m)
  have hCVal := congr_value p (determinant (scaledFrame b U m x) m) _ hp hMul.andE₁ hCeq
  refine .andI hCVal.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hCVal.andE₂
  have e2 := ZT.toZ_eq hMul.andE₂
  have e3 := ZT.toZ_eq hD.andE₂
  have e4 := (ZT.toZ_eq hUVal.andE₂).trans (ZT.toZ_eq hOne.andE₂)
  simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e1 e2 e3 e4 ⊢
  linear_combination e1 + e2 + e3 + e4

/-- Prime valuation of `det(C⁻¹)` equals `+ j_p`. -/
theorem scaled_frame_inv_determinant_valuation (b : PTm 2) (p U m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] positiveWeights b m x)
    (hTri : Γ ⊢[PRAAx] upperTriangular U m) (hUnit : Γ ⊢[PRAAx] unitDiagonal U m) :
    Γ ⊢[PRAAx] nonzero (determinant (ratInv (scaledFrame b U m x) m) m) ⋏
      ZT.eq (value p (determinant (ratInv (scaledFrame b U m x) m) m))
        (scaleValuationShift b p m x) := by
  have hC := scaled_frame_determinant_valuation b p U m x hp hb hTri hUnit
  have hInv := ratInv_determinant_valuation p (scaledFrame b U m x) m hp hC.andE₁
  refine .andI hInv.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hInv.andE₂
  have e2 := ZT.toZ_eq hC.andE₂
  simp only [ZT.toZ_neg] at e1 e2 ⊢
  linear_combination e1 - e2

/-- Prime valuation of `det(D_p') = det(D_p C⁻¹)` equals `v_p(det D_p) + j_p`. -/
theorem scaled_frame_witness_valuation (b : PTm 2) (p Dp U m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] positiveWeights b m x)
    (hTri : Γ ⊢[PRAAx] upperTriangular U m) (hUnit : Γ ⊢[PRAAx] unitDiagonal U m)
    (hDp : Γ ⊢[PRAAx] nonzero (determinant Dp m)) :
    Γ ⊢[PRAAx] nonzero (determinant (transformedWitness Dp (scaledFrame b U m x) m) m) ⋏
      ZT.eq (value p (determinant (transformedWitness Dp (scaledFrame b U m x) m) m))
        (value p (determinant Dp m) + scaleValuationShift b p m x) := by
  have hC := scaled_frame_determinant_valuation b p U m x hp hb hTri hUnit
  have hW := transformed_witness_valuation p Dp (scaledFrame b U m x) m hp hDp hC.andE₁
  refine .andI hW.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hW.andE₂
  have e2 := ZT.toZ_eq hC.andE₂
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg] at e1 e2 ⊢
  linear_combination e1 - e2

/-- Prime valuation of `det W = det(diag(a_i b_i))` equals `v_p(det H₀) + 2 j_p`. -/
theorem scaled_frame_weight_valuation (a b : PTm 2) (p H0 U m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] positiveWeights a m x) (hb : Γ ⊢[PRAAx] positiveWeights b m x)
    (hTri : Γ ⊢[PRAAx] upperTriangular U m) (hUnit : Γ ⊢[PRAAx] unitDiagonal U m)
    (hH0 : Γ ⊢[PRAAx] sameCells H0 (gramMatrix (pivotRatioDiag a b m x) U m) m) :
    Γ ⊢[PRAAx] nonzero (determinant (metric (abWeight a b) m x) m) ⋏
      (nonzero (determinant H0 m) ⋏
        ZT.eq (value p (determinant (metric (abWeight a b) m x) m))
          (value p (determinant H0 m) + ZT.ofNat two * scaleValuationShift b p m x)) := by
  let W := metric (abWeight a b) m x
  let C := scaledFrame b U m x
  have hWNZ : Γ ⊢[PRAAx] nonzero (determinant W m) :=
    metric_nonzero (abWeight a b) m x (positiveWeights_abWeight a b m x ha hb)
  have hC := scaled_frame_determinant_valuation b p U m x hp hb hTri hUnit
  have hCert := scaled_frame_matches_metric a b H0 U m x hb hH0
  have hShift := certified_metric_valuation_shift p H0 W C m hp hCert hWNZ hC.andE₁
  refine .andI hWNZ (.andI hShift.andE₁ (ZT.derive ?_))
  have e1 := ZT.toZ_eq hShift.andE₂
  have e2 := ZT.toZ_eq hC.andE₂
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_neg] at e1 e2 ⊢
  linear_combination e1 - ZT.toZ Γ (ZT.ofNat two) * e2

/-- **Full Proposition (`sections/rh_global.tex`, lines 321–331)**:
Under the exact transformation `W = diag(a_i b_i)`, `C = diag(1 / b_i) U` (`U = Lᵀ`),
`Y' = C Y`, `D_p' = D_p C⁻¹`, `j_p = ∑_{i < m} v_p(b_i)`, `t' = t + j_p`, and `g' = g + 2 j_p`:
1. `(Y')ᵀ W Y'` has literally the same determinant code as `Yᵀ H₀ Y`;
2. `(D_p' Y') V_p` is `p`-integral (`integralMatrix p`);
3. `W` and `D_p'` satisfy the shifted valuation bounds `g' ≤ v_p(det W)` and `v_p(det D_p') ≤ t'`,
   yielding `gram_matrix_floor` at `(g', t', e, gain)` with
   `g' + 2 (gain - e - t') = g + 2 (gain - e - t)`;
4. `stackFeeSigned` (and `principalAccounting`) at `(t', g')` equals `stackFeeSigned` at `(t, g)`. -/
theorem gram_transform_floor_and_fee_invariance
    (a b : PTm 2) (p H0 U Dp Y Vp m x : PTm n)
    (g t e gain H S h r m_rk X L k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] positiveWeights a m x) (hb : Γ ⊢[PRAAx] positiveWeights b m x)
    (hTri : Γ ⊢[PRAAx] upperTriangular U m) (hUnit : Γ ⊢[PRAAx] unitDiagonal U m)
    (hH0 : Γ ⊢[PRAAx] sameCells H0 (gramMatrix (pivotRatioDiag a b m x) U m) m)
    (hDp : Γ ⊢[PRAAx] nonzero (determinant Dp m))
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hVp : Γ ⊢[PRAAx] nonzero (determinant Vp m))
    (hInt : Γ ⊢[PRAAx] integralMatrix p (product (product Dp Y m) Vp m) m)
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H0 m)))
    (ht : Γ ⊢[PRAAx] zle (value p (determinant Dp m)) t)
    (he : Γ ⊢[PRAAx] zle (value p (determinant Vp m)) (e - gain)) :
    let W := metric (abWeight a b) m x
    let C := scaledFrame b U m x
    let Y' := transformedColumns C Y m
    let Dp' := transformedWitness Dp C m
    let jp := scaleValuationShift b p m x
    let t' := t + jp
    let g' := g + ZT.ofNat two * jp
    Γ ⊢[PRAAx]
      (determinant (gramMatrix W Y' m) m ≐ determinant (gramMatrix H0 Y m) m) ⋏
      (integralMatrix p (product (product Dp' Y' m) Vp m) m ⋏
        (zle (g' + ZT.ofNat two * (gain - e - t')) (value p (determinant (gramMatrix W Y' m) m)) ⋏
          (ZT.eq (g' + ZT.ofNat two * (gain - e - t')) (g + ZT.ofNat two * (gain - e - t)) ⋏
            ZT.eq (stackFeeSigned H S h r m_rk X L k e t' g')
              (stackFeeSigned H S h r m_rk X L k e t g)))) := by
  intro W C Y' Dp' jp t' g'
  have hCert := scaled_frame_matches_metric a b H0 U m x hb hH0
  have hDetCode := transformed_gram_determinant_eq H0 W C Y m hCert
  have hCVal := scaled_frame_determinant_valuation b p U m x hp hb hTri hUnit
  have hInt' : Γ ⊢[PRAAx] integralMatrix p (product (product Dp' Y' m) Vp m) m :=
    (transformed_replay_integral_iff p Dp C Y Vp m hCVal.andE₁).andE₂.impE hInt
  have hWVal := scaled_frame_weight_valuation a b p H0 U m x hp ha hb hTri hUnit hH0
  have hDp'Val := scaled_frame_witness_valuation b p Dp U m x hp hb hTri hUnit hDp
  have hY'NZ : Γ ⊢[PRAAx] nonzero (determinant Y' m) :=
    (congr_value p (determinant Y' m) _ hp
      (value_multiply p (determinant C m) (determinant Y m) hp hCVal.andE₁ hY).andE₁
      (determinant_product C Y m)).andE₁
  have hg' : Γ ⊢[PRAAx] zle g' (value p (determinant W m)) := by
    have eW := ZT.toZ_eq hWVal.andE₂.andE₂
    refine zle_of_comb (zsl hg) ?_ (nn_zsl hg)
    rw [zsl_def]
    simp only [g', jp, ZT.toZ_add, ZT.toZ_mul] at eW ⊢
    linear_combination eW
  have ht' : Γ ⊢[PRAAx] zle (value p (determinant Dp' m)) t' := by
    have eD := ZT.toZ_eq hDp'Val.andE₂
    refine zle_of_comb (zsl ht) ?_ (nn_zsl ht)
    rw [zsl_def]
    simp only [t', jp, ZT.toZ_add] at eD ⊢
    linear_combination -eD
  have hFloor' := gram_matrix_floor p W Dp' Y' Vp m g' t' e gain hp
    hWVal.andE₁ hDp'Val.andE₁ hY'NZ hVp hInt' hg' ht' he
  have hFloorEq : Γ ⊢[PRAAx]
      ZT.eq (g' + ZT.ofNat two * (gain - e - t')) (g + ZT.ofNat two * (gain - e - t)) :=
    ZT.derive (by simp only [g', t', ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul]; ring)
  have hFeeEq := stack_fee_invariance (Γ := Γ) H S h r m_rk X L k e t g jp
  exact .andI hDetCode (.andI hInt' (.andI hFloor' (.andI hFloorEq hFeeEq)))

end LeanProofs.IPRA.Analysis.RationalGramTransformFee
