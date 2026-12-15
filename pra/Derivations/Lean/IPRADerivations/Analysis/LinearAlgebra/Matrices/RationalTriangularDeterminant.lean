import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductDeterminant
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # Determinants of rational triangular matrices and row scaling

Establishes rational triangular determinant formulas (`det A = ∏_i A_{ii}`),
nonvanishing from nonzero diagonal entries, unit upper triangular determinants
(`det A = 1`), and invariance of upper triangularity and diagonal nonvanishing
under left multiplication by a diagonal scaling vector `rowScale s U m x`. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalTriangularDeterminant

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalFiniteSum (termsEqual)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarTriangularDeterminant (belowZeros aboveZeros upper_triangular_det
  lower_triangular_det)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_recode multiply_rationalEq_congr multiply_zero_right multiply_one_left)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_congr embed_equal embed_eq_iff
  embed_zero subst_scalarZero subst_scalarOne)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalPrimeValuation (nonzero subst_nonzero congr_value value_of_representation value_multiply)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant product subst_product
  product_zero product_succ product_embedding determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Row `r` of `A` has zero entries strictly below the diagonal (`j < r`). -/
def upperTriangularRow (A m r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lt (var 0) (Syn.shift r) ⟶
    rationalEq (cell (Syn.shift A) (Syn.shift r) (var 0)) scalarZero)

/-- `A` is upper triangular (`A_{rj} = 0` for `j < r < m`). -/
def upperTriangular (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ upperTriangularRow (Syn.shift A) (Syn.shift m) (var 0))

/-- Row `r` of `A` has zero entries strictly above the diagonal (`r < j`). -/
def lowerTriangularRow (A m r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lt (Syn.shift r) (var 0) ⟶
    rationalEq (cell (Syn.shift A) (Syn.shift r) (var 0)) scalarZero)

/-- `A` is lower triangular (`A_{rj} = 0` for `r < j < m`). -/
def lowerTriangular (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lowerTriangularRow (Syn.shift A) (Syn.shift m) (var 0))

/-- Every diagonal cell `A_{ii}` (`i < m`) is nonzero. -/
def nonzeroDiagonal (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift A) (var 0) (var 0)))

/-- Every diagonal cell `A_{ii}` (`i < m`) equals `1`. -/
def unitDiagonal (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ rationalEq (cell (Syn.shift A) (var 0) (var 0)) scalarOne)

/-- Body `(i, A) ↦ A_{ii}` for `product`. -/
def diagCellBody : PTm 2 := cell (var 1) (var 0) (var 0)

/-- Product of the diagonal rational entries `∏_{i < m} A_{ii}`. -/
def diagonalProduct (A m : PTm n) : PTm n := product diagCellBody m A

/-- Body `(i, j, U ⊕ x) ↦ s(i, x) * U_{ij}` for scaling row `i` by `s(i, x)`. -/
def rowScaleBody (s : PTm 2) : PTm 3 :=
  multiply (inst2 s (var 0) (sndT (var 2))) (cell (fstT (var 2)) (var 0) (var 1))

/-- Row-scaled matrix `rowScale s U m x` with `(i, j)`-entry `s(i, x) * U_{ij}`. -/
def rowScale (s : PTm 2) (U m x : PTm n) : PTm n :=
  table (rowScaleBody s) m m (pairT U x)

ipra_subst upperTriangularRow [RationalArgmin.subst_rationalEq, subst_cell, subst_scalarZero,
  Syn.subst_shift, Syn.shift_subst]
ipra_subst upperTriangular [subst_upperTriangularRow, Syn.subst_shift, Syn.shift_subst]
ipra_subst lowerTriangularRow [RationalArgmin.subst_rationalEq, subst_cell, subst_scalarZero,
  Syn.subst_shift, Syn.shift_subst]
ipra_subst lowerTriangular [subst_lowerTriangularRow, Syn.subst_shift, Syn.shift_subst]
ipra_subst nonzeroDiagonal [subst_nonzero, subst_cell, Syn.subst_shift, Syn.shift_subst]
ipra_subst unitDiagonal [RationalArgmin.subst_rationalEq, subst_cell, subst_scalarOne,
  Syn.subst_shift, Syn.shift_subst]
ipra_subst diagonalProduct [subst_product]
ipra_subst rowScale [subst_pairT]

private theorem upper_triangular_at {A m r c : PTm n} (h : Γ ⊢[PRAAx] upperTriangular A m)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) (hcr : Γ ⊢[PRAAx] lt c r) :
    Γ ⊢[PRAAx] rationalEq (cell A r c) scalarZero := by
  have row : Γ ⊢[PRAAx] upperTriangularRow A m r := by
    ipra_elim h at r with [hr] using [upperTriangular]
  have step : Γ ⊢[PRAAx] lt c r ⟶ rationalEq (cell A r c) scalarZero := by
    ipra_elim row at c with [hc] using [upperTriangularRow]
  exact step.impE hcr

private theorem lower_triangular_at {A m r c : PTm n} (h : Γ ⊢[PRAAx] lowerTriangular A m)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) (hrc : Γ ⊢[PRAAx] lt r c) :
    Γ ⊢[PRAAx] rationalEq (cell A r c) scalarZero := by
  have row : Γ ⊢[PRAAx] lowerTriangularRow A m r := by
    ipra_elim h at r with [hr] using [lowerTriangular]
  have step : Γ ⊢[PRAAx] lt r c ⟶ rationalEq (cell A r c) scalarZero := by
    ipra_elim row at c with [hc] using [lowerTriangularRow]
  exact step.impE hrc

private theorem nonzero_diagonal_at {A m i : PTm n} (h : Γ ⊢[PRAAx] nonzeroDiagonal A m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] nonzero (cell A i i) := by
  ipra_elim h at i with [hi] using [nonzeroDiagonal]

private theorem unit_diagonal_at {A m i : PTm n} (h : Γ ⊢[PRAAx] unitDiagonal A m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] rationalEq (cell A i i) scalarOne := by
  ipra_elim h at i with [hi] using [unitDiagonal]

private theorem diag_terms_equal (A m : PTm n) :
    Γ ⊢[PRAAx] termsEqual GaussianScalarTriangularDeterminant.diagonalBody
      (RationalGaussianRealPart.embedBody diagCellBody) m (matrix A m m) A := by
  unfold termsEqual
  ipra_enter [hi] using [subst_matrix]
  have e := (matrix_lookup (Syn.shift A) (Syn.shift m) (Syn.shift m) (var 0) (var 0) hi hi)
  simpa only [GaussianScalarTriangularDeterminant.diagonal_body_at,
    RationalGaussianRealPart.embedBody, diagCellBody, inst2,
    RationalGaussianEmbedding.subst_embed, subst_cell, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Syn.shift, subst_matrix] using e

/-- Determinant of a rational upper triangular matrix equals its diagonal product. -/
theorem upper_triangular_determinant (A m : PTm n) (h : Γ ⊢[PRAAx] upperTriangular A m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) (diagonalProduct A m) := by
  let M := matrix A m m
  have hz : Γ ⊢[PRAAx] belowZeros M m := by
    unfold belowZeros
    ipra_enter [hr, hc, hcut] with [hs := h] using [M, subst_matrix, subst_cell, subst_upperTriangular]
    have z := upper_triangular_at hs hr hc hcut
    have e := ((matrix_lookup _ _ _ _ _ hr hc).eqTrans (embed_equal _ _ z)).eqTrans embed_zero
    simpa only [M, Syn.shift, subst_matrix] using
      (GaussianTranslatedNonconstant.recode_congr e).eqTrans GaussianRationalMonicReconstruction.recode_zero
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding A m).eqTrans
    ((upper_triangular_det M m hz).eqTrans
      ((product_congr_bounded _ _ _ _ _ (diag_terms_equal A m)).eqTrans
        (product_embedding diagCellBody m A).eqSymm)))

/-- Determinant of a rational lower triangular matrix equals its diagonal product. -/
theorem lower_triangular_determinant (A m : PTm n) (h : Γ ⊢[PRAAx] lowerTriangular A m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) (diagonalProduct A m) := by
  let M := matrix A m m
  have hz : Γ ⊢[PRAAx] aboveZeros M m := by
    unfold aboveZeros
    ipra_enter [hr, hc, hcut] with [hs := h] using [M, subst_matrix, subst_cell, subst_lowerTriangular]
    have z := lower_triangular_at hs hr hc hcut
    have e := ((matrix_lookup _ _ _ _ _ hr hc).eqTrans (embed_equal _ _ z)).eqTrans embed_zero
    simpa only [M, Syn.shift, subst_matrix] using
      (GaussianTranslatedNonconstant.recode_congr e).eqTrans GaussianRationalMonicReconstruction.recode_zero
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding A m).eqTrans
    ((lower_triangular_det M m hz).eqTrans
      ((product_congr_bounded _ _ _ _ _ (diag_terms_equal A m)).eqTrans
        (product_embedding diagCellBody m A).eqSymm)))

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (value_of_representation two scalarOne one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl _) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one) (normalize_preserves_value (ZT.ofNat one) one (le_refl one))).andE₁

private theorem diag_cell_at (A i : PTm n) : inst2 diagCellBody i A = cell A i i := by
  simp only [diagCellBody, inst2, subst_cell, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A finite product of nonzero rational diagonal entries is nonzero. -/
theorem diagonal_product_nonzero (A m : PTm n) (h : Γ ⊢[PRAAx] nonzeroDiagonal A m) :
    Γ ⊢[PRAAx] nonzero (diagonalProduct A m) := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift m) ⟶
      nonzero (diagonalProduct (Syn.shift A) (var 0))) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_nonzero, subst_diagonalProduct]
    · exact .impI (congr_value two _ scalarOne prime_two scalar_one_nonzero
        (rationalEq_of_eq (product_zero diagCellBody _))).andE₁
    · refine .impI ?_
      let Δ := le (succ (var 0)) (Syn.shift m) ::
        (le (var 0) (Syn.shift m) ⟶ nonzero (diagonalProduct (Syn.shift A) (var 0))) ::
        Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift m) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] nonzero (diagonalProduct (Syn.shift A) (var 0)) :=
        Prf.hyp1.impE (le_trans (le_succ_self (var 0)) hk)
      have hDiag' : Δ ⊢[PRAAx] nonzeroDiagonal (Syn.shift A) (Syn.shift m) := by
        simpa only [Fm.shift, Syn.shift, subst_nonzeroDiagonal] using h.shift.wk.wk
      have hcell : Δ ⊢[PRAAx] nonzero (cell (Syn.shift A) (var 0) (var 0)) :=
        nonzero_diagonal_at hDiag' hk
      have mulNZ := (value_multiply two _ _ prime_two ih hcell).andE₁
      have eqProd : Δ ⊢[PRAAx] diagonalProduct (Syn.shift A) (succ (var 0)) ≐
          multiply (diagonalProduct (Syn.shift A) (var 0))
            (cell (Syn.shift A) (var 0) (var 0)) := by
        simpa only [diagonalProduct, diag_cell_at] using
          product_succ diagCellBody (var 0) (Syn.shift A)
      exact (congr_value two _ _ prime_two mulNZ (rationalEq_of_eq eqProd)).andE₁
  have hit : Γ ⊢[PRAAx] le m m ⟶ nonzero (diagonalProduct A m) := by
    ipra_simpa_inst [Fm.subst_imp, subst_le, subst_nonzero, subst_diagonalProduct] using all.allE m
  exact hit.impE (le_refl m)

/-- An upper triangular rational matrix with nonzero diagonal entries is nonsingular. -/
theorem upper_triangular_nonzero (A m : PTm n)
    (hTri : Γ ⊢[PRAAx] upperTriangular A m) (hDiag : Γ ⊢[PRAAx] nonzeroDiagonal A m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) :=
  (congr_value two _ _ prime_two (diagonal_product_nonzero A m hDiag)
    (upper_triangular_determinant A m hTri)).andE₁

/-- A lower triangular rational matrix with nonzero diagonal entries is nonsingular. -/
theorem lower_triangular_nonzero (A m : PTm n)
    (hTri : Γ ⊢[PRAAx] lowerTriangular A m) (hDiag : Γ ⊢[PRAAx] nonzeroDiagonal A m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) :=
  (congr_value two _ _ prime_two (diagonal_product_nonzero A m hDiag)
    (lower_triangular_determinant A m hTri)).andE₁

/-- An upper triangular matrix with `1`s on the diagonal has determinant `1`. -/
theorem unit_upper_triangular_determinant (A m : PTm n)
    (hTri : Γ ⊢[PRAAx] upperTriangular A m) (hUnit : Γ ⊢[PRAAx] unitDiagonal A m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) scalarOne := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift m) ⟶
      rationalEq (diagonalProduct (Syn.shift A) (var 0)) scalarOne) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_le, RationalArgmin.subst_rationalEq,
      subst_diagonalProduct, subst_scalarOne]
    · exact .impI (rationalEq_of_eq (product_zero diagCellBody _))
    · refine .impI ?_
      let Δ := le (succ (var 0)) (Syn.shift m) ::
        (le (var 0) (Syn.shift m) ⟶ rationalEq (diagonalProduct (Syn.shift A) (var 0)) scalarOne) ::
        Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift m) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] rationalEq (diagonalProduct (Syn.shift A) (var 0)) scalarOne :=
        Prf.hyp1.impE (le_trans (le_succ_self (var 0)) hk)
      have hUnit' : Δ ⊢[PRAAx] unitDiagonal (Syn.shift A) (Syn.shift m) := by
        simpa only [Fm.shift, Syn.shift, subst_unitDiagonal] using hUnit.shift.wk.wk
      have hcell : Δ ⊢[PRAAx] rationalEq (cell (Syn.shift A) (var 0) (var 0)) scalarOne :=
        unit_diagonal_at hUnit' hk
      have mulEq := multiply_rationalEq_congr ih hcell
      have eqProd : Δ ⊢[PRAAx] diagonalProduct (Syn.shift A) (succ (var 0)) ≐
          multiply (diagonalProduct (Syn.shift A) (var 0))
            (cell (Syn.shift A) (var 0) (var 0)) := by
        simpa only [diagonalProduct, diag_cell_at] using
          product_succ diagCellBody (var 0) (Syn.shift A)
      have step := eqProd.eqTrans (mulEq.eqTrans (multiply_one_left scalarOne))
      exact rationalEq_trans (rationalEq_of_eq step) (rationalEq_recode scalarOne)
  have hit : Γ ⊢[PRAAx] le m m ⟶ rationalEq (diagonalProduct A m) scalarOne := by
    ipra_simpa_inst [Fm.subst_imp, subst_le, RationalArgmin.subst_rationalEq,
      subst_diagonalProduct, subst_scalarOne] using all.allE m
  exact rationalEq_trans (upper_triangular_determinant A m hTri) (hit.impE (le_refl m))

/-- A unit upper triangular matrix is nonsingular. -/
theorem unit_upper_triangular_nonzero (A m : PTm n)
    (hTri : Γ ⊢[PRAAx] upperTriangular A m) (hUnit : Γ ⊢[PRAAx] unitDiagonal A m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) :=
  (congr_value two _ _ prime_two scalar_one_nonzero
    (unit_upper_triangular_determinant A m hTri hUnit)).andE₁

/-! ## Row scaling preserves upper triangularity and diagonal nonvanishing -/

/-- Entry `(i, j)` of `rowScale s U m x` is `s(i, x) * U_{ij}`. -/
theorem row_scale_cell (s : PTm 2) (U m x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (rowScale s U m x) i j ≐ multiply (inst2 s i x) (cell U i j) := by
  refine (table_lookup (rowScaleBody s) m m (pairT U x) i j hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (rowScaleBody s) i j (pairT U x) ≐ multiply (inst2 s i x) (cell U i j)
  have lhsEq : inst3 (rowScaleBody s) i j (pairT U x) =
      multiply (inst2 s i (sndT (pairT U x))) (cell (fstT (pairT U x)) i j) := by
    simp only [rowScaleBody, inst3, subst_multiply, subst_inst2, subst_cell,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [lhsEq]
  exact RationalAlgebra.multiply_congr
    (by ipra_congr (inst2 s (var 0) (var 1) : PTm 2) with [.eqRefl i, snd_pair U x]
          using [subst_inst2])
    (by ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [fst_pair U x, .eqRefl i, .eqRefl j]
          using [subst_cell])

/-- Scaling every row of an upper triangular matrix keeps it upper triangular. -/
theorem row_scale_upper_triangular (s : PTm 2) (U m x : PTm n)
    (hU : Γ ⊢[PRAAx] upperTriangular U m) :
    Γ ⊢[PRAAx] upperTriangular (rowScale s U m x) m := by
  unfold upperTriangular upperTriangularRow
  ipra_enter [hr, hc, hcut] with [hs := hU] using [subst_upperTriangular, subst_rowScale, subst_cell,
    RationalArgmin.subst_rationalEq, subst_scalarZero]
  have e := row_scale_cell s (Syn.shift (Syn.shift U)) (Syn.shift (Syn.shift m))
    (Syn.shift (Syn.shift x)) (var 1) (var 0) hr hc
  have z := upper_triangular_at hs hr hc hcut
  have r1 := rationalEq_of_eq e
  have r2 := rationalEq_of_eq ((multiply_rationalEq_congr
    (rationalEq_refl (inst2 s (var 1) (Syn.shift (Syn.shift x)))) z).eqTrans
    (multiply_zero_right _))
  exact rationalEq_trans r1 r2

/-- Scaling rows by nonzero scalars preserves `nonzeroDiagonal`. -/
theorem row_scale_nonzero_diagonal (s : PTm 2) (U m x : PTm n)
    (hs : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (inst2 s (var 0) (Syn.shift x))))
    (hU : Γ ⊢[PRAAx] nonzeroDiagonal U m) :
    Γ ⊢[PRAAx] nonzeroDiagonal (rowScale s U m x) m := by
  unfold nonzeroDiagonal
  ipra_enter [hi] with [hU_in := hU] using [subst_rowScale, subst_cell, subst_nonzero,
    subst_nonzeroDiagonal]
  have hsi : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      nonzero (inst2 s (var 0) (Syn.shift x)) := hs.allOpen.wk.impE hi
  have hui := nonzero_diagonal_at hU_in hi
  have mulNZ := (value_multiply two _ _ prime_two hsi hui).andE₁
  exact (congr_value two _ _ prime_two mulNZ
    (rationalEq_of_eq (row_scale_cell s (Syn.shift U) (Syn.shift m) (Syn.shift x) (var 0) (var 0) hi hi))).andE₁

/-- A row-scaled upper triangular matrix with nonzero scaling and nonzero diagonal is nonsingular. -/
theorem row_scale_upper_triangular_nonzero (s : PTm 2) (U m x : PTm n)
    (hs : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (inst2 s (var 0) (Syn.shift x))))
    (hTri : Γ ⊢[PRAAx] upperTriangular U m) (hDiag : Γ ⊢[PRAAx] nonzeroDiagonal U m) :
    Γ ⊢[PRAAx] nonzero (determinant (rowScale s U m x) m) :=
  upper_triangular_nonzero _ m
    (row_scale_upper_triangular s U m x hTri)
    (row_scale_nonzero_diagonal s U m x hs hDiag)

#print axioms upper_triangular_determinant
#print axioms lower_triangular_determinant
#print axioms diagonal_product_nonzero
#print axioms upper_triangular_nonzero
#print axioms lower_triangular_nonzero
#print axioms unit_upper_triangular_determinant
#print axioms unit_upper_triangular_nonzero
#print axioms row_scale_cell
#print axioms row_scale_upper_triangular
#print axioms row_scale_nonzero_diagonal
#print axioms row_scale_upper_triangular_nonzero

end LeanProofs.IPRA.Analysis.RationalTriangularDeterminant
