import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleProjection

/-! # Evaluating a map supported on one weighted class

Moving the projection through the class metric selects the metric of
the indicated class and one reciprocal stabilizer weight. The resulting
evaluation formula also holds for a nonsymmetric or singular form. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalClassMetric (blocks weights weight_at)
open RationalDivision (reciprocal rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_of_eq rationalEq_multiply_one_right multiply_zero_right)
open RationalKroneckerProduct (matKron transpose_matKron matKron_congr_matEq matMul_matKron
  matKron_scale_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixTranspose (transpose_identityMat transpose_matMul)
open RationalMetricGraph (kron_one_left)
open RationalPositiveDefiniteInverse (stdBasisVec subst_stdBasisVec stdBasisVec_at matMul_stdBasisVec_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s i j : PTm n}

private theorem diagonal_row_at (d : PTm n)
    (hj : Γ ⊢[PRAAx] lt j s) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] rationalEq (cell (diagMat s d) j i)
      (cell (scaleMat (entry d j) (transpose (stdBasisVec s j) s one) one s) zero i) := by
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have proj := (transpose_lookup (stdBasisVec s j) s one zero i hz hi).eqTrans (stdBasisVec_at s j i hi)
  have e := (scaleMat_at (entry d j) (transpose (stdBasisVec s j) s one) one s zero i hz hi).eqTrans
    (multiply_congr (.eqRefl _) proj)
  ipra_cases eq_or_ne i j as [hit,miss] with [hi,hj,e]
  · have a := diagMat_diag s d j i hj hi hit.eqSymm
    have b := e.eqTrans (multiply_congr (.eqRefl _) (condVal_one (isEq_of_eq hit)))
    exact rationalEq_trans (rationalEq_of_eq a)
      (rationalEq_trans (rationalEq_symm (rationalEq_multiply_one_right _)) (rationalEq_of_eq b.eqSymm))
  · have a := diagMat_off s d j i hj hi (Order.ne_symm miss)
    have b := (e.eqTrans (multiply_congr (.eqRefl _) (condVal_zero (isEq_of_ne miss)))).eqTrans
      (multiply_zero_right _)
    exact rationalEq_of_eq (a.eqTrans b.eqSymm)

theorem basis_diagonal (d : PTm n) (hj : Γ ⊢[PRAAx] lt j s) :
    let R := transpose (stdBasisVec s j) s one
    Γ ⊢[PRAAx] matEq (matMul R (diagMat s d) one s s) (scaleMat (entry d j) R one s) one s := by
  intro R
  unfold matEq matEqRow R
  ipra_enter [hz,hi] with [hj] using [subst_cell,subst_rationalEq,subst_matMul,subst_diagMat,
    subst_stdBasisVec,subst_transpose,subst_scaleMat,subst_entry]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (matMul_stdBasisVec_left _ _ _ _ _ hj hi) (diagonal_row_at _ hj hi)

theorem read_kron (s m j : PTm n) :
    Γ ⊢[PRAAx] matEq (read s m j)
      (matKron (transpose (stdBasisVec s j) s one) (identityMat m) one s m m) m (s*m) := by
  have e := matEq_trans (transpose_matKron (Γ := Γ) (stdBasisVec s j) (identityMat m) s one m m)
    (matKron_congr_matEq (matEq_refl _ _ _) (transpose_identityMat m))
  ipra_rw [one_mul m] at e using [subst_matEq,subst_transpose]
  exact e

theorem class_read (o : PTm 2) (G m z : PTm n) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] matEq (matMul (read s m j) (blocks o G s m z) m (s*m) (s*m))
      (scaleMat (reciprocal (natCode (inst2 o j z))) (matMul G (read s m j) m m (s*m)) m (s*m))
      m (s*m) := by
  let D := weights o s z
  let R := transpose (stdBasisVec s j) s one
  have left := matEq_trans (matMul_matKron (Γ := Γ) R (identityMat m) (diagMat s D) G one s s m m m)
    (matEq_trans (matKron_congr_matEq (basis_diagonal D hj) (matMul_id_left _ _ _))
      (matKron_scale_left _ _ _ _ _ _ _))
  have right := matEq_trans (matMul_matKron (Γ := Γ) (identityMat one) G R (identityMat m) one one s m m m)
    (matKron_congr_matEq (matMul_id_left _ _ _) (matMul_id_right _ _ _))
  ipra_rw [one_mul m] at left using [subst_matEq,subst_matMul,subst_scaleMat]
  ipra_rw [one_mul m] at right using [subst_matEq,subst_matMul]
  have r := read_kron (Γ := Γ) s m j
  exact ipra_chain matEq_trans [matMul_congr_left _ _ _ _ r, left,
    scaleMat_congr_matEq (rationalEq_of_eq (weight_at o z hj)) (matEq_trans (matEq_symm right)
      (matEq_matMul (kron_one_left _ _ _) (matEq_symm r)))]

theorem class_evaluation (o : PTm 2) (G V m k z : PTm n) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] matEq
      (matMul (read s m j) (matMul (blocks o G s m z) V (s*m) (s*m) k) m (s*m) k)
      (scaleMat (reciprocal (natCode (inst2 o j z)))
        (matMul G (matMul (read s m j) V m (s*m) k) m m k) m k) m k :=
  ipra_chain matEq_trans with matEq_symm [← matMul_assoc _ _ _ _ _ _ _,
    matMul_congr_left _ _ _ _ (class_read o G m z hj),scaleMat_mul_right _ _ _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl _) (matMul_assoc _ _ _ _ _ _ _)]

theorem deposit_evaluation (o : PTm 2) (G B V m b k z : PTm n) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (matMul (inject s m j) B (s*m) m b) (s*m) b)
        (matMul (blocks o G s m z) V (s*m) (s*m) k) b (s*m) k)
      (scaleMat (reciprocal (natCode (inst2 o j z)))
        (matMul (matMul (transpose B m b) G b m m) (matMul (read s m j) V m (s*m) k) b m k) b k)
      b k :=
  ipra_chain matEq_trans [matMul_congr_left _ _ _ _ (transpose_matMul _ _ _ _ _),
    matMul_assoc _ _ _ _ _ _ _,matMul_congr_right _ _ _ _ (class_evaluation o G V m k z hj),
    scaleMat_mul_left _ _ _ _ _ _,scaleMat_congr_matEq (rationalEq_refl _)
      (matEq_symm (matMul_assoc _ _ _ _ _ _ _))]

#print axioms basis_diagonal
#print axioms read_kron
#print axioms class_read
#print axioms class_evaluation
#print axioms deposit_evaluation

end LeanProofs.IPRA.Analysis.RationalTensorColumn
