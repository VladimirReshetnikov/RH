import IPRADerivations.Algebra.QuadraticPullback
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclicInvolution
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticActionVector
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticConjugates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorStandardColumn

/-! # Conjugating quadratic vectors in the rational representation

For ω² = ω − t, conjugating both sides of a multiplication block gives the
block for its conjugate coefficient. Its first column is obtained by
conjugating only the output, since the input 1 is fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans)
open RationalIntegerNormalization (normalize)
open RationalKroneckerProduct (matMul_matKron)
open RationalLocalDefect (matMul_subMat_cols)
open RationalMatrixAlgebra
open RationalMetricGraph (tensor_vectors)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric algStar_unit stdCol subst_stdCol
  colOfMat matMul_stdCol blk_mul_blockMetric_left blk_mul_blockMetric_right)
open RationalTensorPower (matKron_stdCol)
open RationalTwoByTwo (low high)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : QBody} {A t x M K N r s : PTm n}

theorem fixed_even_column (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] matEq (matMul (blockMetric conjugation N two)
      (stdCol (N*two) (s*two)) (N*two) (N*two) one) (stdCol (N*two) (s*two)) (N*two) one := by
  have e := matKron_stdCol hs low
  ipra_rw [add_zero] at e using [subst_matEq,subst_stdCol]
  have m := matMul_matKron (Γ := Γ) (identityMat N) conjugation (stdCol N s)
    (stdCol two zero) N N one two two one
  ipra_rw [Common.mul_one_right (one : PTm n)] at m using [subst_matEq,subst_matMul]
  exact ipra_chain matEq_trans [
    matMul_congr_right (blockMetric conjugation N two) _ _ _ (matEq_symm e), m,
    tensor_vectors (matMul_id_left (stdCol N s) N one) (algStar_unit (star (zero : PTm n))), e]

private theorem conjugate_transpose_entry
    (g : Γ ⊢[PRAAx] actionGrid P.transpose (-ZT.ofNat t) (ZT.ofNat one) A x M N)
    (hr : Γ ⊢[PRAAx] lt r M) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] actionEntry P.conjugateTranspose (-ZT.ofNat t) (ZT.ofNat one)
      (matMul (blockMetric conjugation M two)
        (matMul A (blockMetric conjugation N two) (M*two) (N*two) (N*two)) (M*two) (M*two) (N*two))
      (QBody.conjArgs (ZT.ofNat one) x) r s := by
  unfold actionEntry
  have e := matEq_trans (action_at g hr hs)
    (matEq_of_eq (normAction_congr (-ZT.ofNat t) (ZT.ofNat one) (P.transpose_at s r x)))
  have h := (norm_conjugates (Γ := Γ) t (P.cell s r x)).andE₂.andE₂
  exact ipra_chain matEq_trans [
    blk_mul_blockMetric_left conjugation _ M N two r s hr hs,
    matMul_congr_right conjugation two two two (blk_mul_blockMetric_right A conjugation M N two r s hr hs),
    matMul_congr_right conjugation two two two (matMul_congr_left conjugation two two two e),
    matMul_replace_left conjugation two h,
    matMul_inverse_pair_right _ two involution,
    matEq_of_eq (normAction_congr (-ZT.ofNat t) (ZT.ofNat one)
      (P.conjugate_transpose_at (ZT.ofNat one) s r x)).eqSymm]

/-- Conjugate each coefficient of an already transposed grid. -/
theorem conjugate_transpose_grid
    (g : Γ ⊢[PRAAx] actionGrid P.transpose (-ZT.ofNat t) (ZT.ofNat one) A x M N) :
    Γ ⊢[PRAAx] actionGrid P.conjugateTranspose (-ZT.ofNat t) (ZT.ofNat one)
      (matMul (blockMetric conjugation M two)
        (matMul A (blockMetric conjugation N two) (M*two) (N*two) (N*two)) (M*two) (M*two) (N*two))
      (QBody.conjArgs (ZT.ofNat one) x) M N := by
  unfold actionGrid actionRow
  ipra_enter [hr,hs] with [g] using [subst_actionEntry,subst_actionGrid,liftZ,
    ZT.subst_neg,ZT.subst_ofNat,QBody.subst_conjArgs,subst_matMul,subst_blockMetric,subst_conjugation]
  exact conjugate_transpose_entry g hr hs

theorem conjugate_column
    (g : Γ ⊢[PRAAx] actionGrid P.transpose (-ZT.ofNat t) (ZT.ofNat one) A x M N)
    (hs : Γ ⊢[PRAAx] lt s N) :
    let B := blockMetric conjugation M two
    let C := blockMetric conjugation N two
    Γ ⊢[PRAAx] matEq (matMul B (P.rowVector M x s) (M*two) (M*two) one)
      (colOfMat (matMul B (matMul A C (M*two) (N*two) (N*two)) (M*two) (M*two) (N*two))
        (s*two) (M*two)) (M*two) one := by
  intro B C
  have ix := Order.mul_lt_mul_right Common.one_le_two hs
  have col := matEq_trans (matMul_replace_right A (M*two) (fixed_even_column hs))
    (matEq_trans (matMul_stdCol A _ _ _ ix) (column_of_action g hs))
  exact matEq_trans (matEq_symm (matMul_replace_right B (M*two) col))
    (matMul_stdCol _ _ _ _ ix)

/-- Apply a rational realization of P after conjugating row s of Q. -/
theorem action_on_conjugated_vector (Q : QBody) (s y : PTm n)
    (h : Γ ⊢[PRAAx] actionGrid P (-ZT.ofNat t) (ZT.ofNat one) A x M K)
    (hr : Γ ⊢[PRAAx] lt r M) :
    let D := matMul A (matMul (blockMetric conjugation K two)
      (Q.rowVector K y s) (K*two) (K*two) one) (M*two) (K*two) one
    let v := P.product Q.conjugateTranspose (-ZT.ofNat t) (ZT.ofNat one) K r s x
      (QBody.conjArgs (ZT.ofNat one) y)
    Γ ⊢[PRAAx] rationalEq (cell D (r*two) zero) (normalize v.re one) ⋏
      rationalEq (cell D (r*two+one) zero) (normalize v.im one) := by
  dsimp only
  have hs : Γ ⊢[PRAAx] lt s (succ s) := le_refl _
  have g := action_matrix_grid (Γ := Γ) Q.transpose (-ZT.ofNat t) (ZT.ofNat one) K (succ s) y
  have bound := le_congr (succ_eq_add_one (s*two)) (.eqRefl _)
    (Order.mul_lt_mul_right Common.one_le_two hs)
  have d := matEq_trans (matMul_congr_right A (M*two) (K*two) one (conjugate_column g hs))
    (matMul_subMat_cols _ _ _ _ _ _ _ bound)
  have p := pair_of_action (normAction_product_at h (conjugate_transpose_grid g) hr hs) hr
  exact .andI
    (rationalEq_trans (matEq_at d (Order.mul_lt_mul_right Common.one_le_two hr) (le_refl one)) p.andE₁)
    (rationalEq_trans (matEq_at d (Order.mul_add_lt_mul hr high) (le_refl one)) p.andE₂)

#print axioms fixed_even_column
#print axioms conjugate_transpose_grid
#print axioms conjugate_column
#print axioms action_on_conjugated_vector

end LeanProofs.IPRA.Analysis.RationalQuadratic
