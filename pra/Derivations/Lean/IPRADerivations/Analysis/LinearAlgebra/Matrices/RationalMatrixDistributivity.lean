import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Core.Chain

/-! # Distributivity and uniqueness of matrix inverses over the rationals

Factor a sum through a row or column of two identity blocks. Associativity
then gives distributivity for arbitrary rectangular factors. Multiplication
by a scalar is the special case of multiplication by a scalar matrix.

All equalities use `matEq` so the laws need no canonical coding assumptions.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixDistributivity

open_ipra
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalAlgebra (add_congr multiply_commutative multiply_negative negative_congr negative_involution)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply negative recode subst_negative)
open RationalDivision (multiply_one_right rationalEq_of_eq rationalEq_symm rationalEq_trans
  rationalEq_recode rationalEq_negative_congr)
open RationalMatrixAlgebra (matEq matEqRow matEq_symm matEq_trans matMul identityMat
  matMul_id_left matMul_id_right matMul_congr_left matMul_congr_right
  matMul_inverse_pair_right rationalEq_of_lookups)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (matNeg subst_matNeg matNeg_at matNeg_congr_matEq matAdd
  matAdd_at matAdd_congr_matEq matEq_hcatMat matEq_vcatMat matMul_vcat_left matMul_hcat_vcat)
open RationalLocalLattice (matMul_hcat_right)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_mul_left
  scaleMat_mul_right scaleMat_eq_mul_left scalarMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Right-distributivity of matrix multiplication over matrix addition: `A (B + C) = A B + A C`. -/
theorem matMul_add_right (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matAdd B C K N) M K N)
      (matAdd (matMul A B M K N) (matMul A C M K N) M N) M N := by
  let IK := identityMat K
  have hBC : Γ ⊢[PRAAx] matEq (matAdd B C K N)
      (matMul (hcatMat IK IK K K K) (vcatMat B C K K N) K (K + K) N) K N :=
    matEq_symm (matEq_trans (matMul_hcat_vcat IK IK B C K K K N)
      (matAdd_congr_matEq (matMul_id_left B K N) (matMul_id_left C K N)))
  have hA_hcat : Γ ⊢[PRAAx] matEq (matMul A (hcatMat IK IK K K K) M K (K + K))
      (hcatMat A A M K K) M (K + K) :=
    matEq_trans (matMul_hcat_right A IK IK M K K K)
      (matEq_hcatMat (matMul_id_right A M K) (matMul_id_right A M K))
  refine matEq_trans ?_ (matMul_hcat_vcat A A B C M K K N)
  ipra_mat_mul [hBC, hA_hcat]

/-- Left-distributivity of matrix multiplication over matrix addition: `(A + B) C = A C + B C`. -/
theorem matMul_add_left (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matAdd A B M K) C M K N)
      (matAdd (matMul A C M K N) (matMul B C M K N) M N) M N := by
  let IK := identityMat K
  have hAB : Γ ⊢[PRAAx] matEq (matAdd A B M K)
      (matMul (hcatMat A B M K K) (vcatMat IK IK K K K) M (K + K) K) M K :=
    matEq_symm (matEq_trans (matMul_hcat_vcat A B IK IK M K K K)
      (matAdd_congr_matEq (matMul_id_right A M K) (matMul_id_right B M K)))
  have hC_vcat : Γ ⊢[PRAAx] matEq (matMul (vcatMat IK IK K K K) C (K + K) K N)
      (vcatMat C C K K N) (K + K) N :=
    matEq_trans (matMul_vcat_left IK IK C K K K N)
      (matEq_vcatMat (matMul_id_left C K N) (matMul_id_left C K N))
  refine matEq_trans ?_ (matMul_hcat_vcat A B C C M K K N)
  ipra_mat_mul [hAB, hC_vcat]

/-- Matrix negation is involutive up to entrywise rational equality. -/
theorem matNeg_neg (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg (matNeg A M N) M N) A M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matNeg]
  refine rationalEq_trans (rationalEq_of_eq (matNeg_at _ _ _ _ _ hi hj)) ?_
  refine rationalEq_trans (rationalEq_of_eq (negative_congr (matNeg_at _ _ _ _ _ hi hj))) ?_
  exact rationalEq_trans (rationalEq_of_eq (negative_involution _)) (rationalEq_recode _)

private theorem ratEq_mul_neg_one_left (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (negative x) (multiply (negative scalarOne) x) := by
  have h1 : Γ ⊢[PRAAx] rationalEq (multiply (negative scalarOne) x) (negative (recode x)) :=
    rationalEq_of_eq ((multiply_commutative (negative scalarOne) x).eqTrans
      ((multiply_negative x scalarOne).eqTrans (negative_congr (multiply_one_right x))))
  exact rationalEq_trans (rationalEq_negative_congr (rationalEq_symm (rationalEq_recode x)))
    (rationalEq_symm h1)

/-- Matrix negation equals scaling by `-1`. -/
theorem matNeg_eq_scaleMat (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg A M N) (scaleMat (negative scalarOne) A M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matNeg, subst_scaleMat,
    subst_negative, subst_scalarOne]
  refine rationalEq_of_lookups (matNeg_at _ _ _ _ _ hi hj)
    (scaleMat_at (negative scalarOne) _ _ _ _ _ hi hj) ?_
  exact ratEq_mul_neg_one_left _

/-- Left-multiplication commutes with matrix negation: `(-A) B = -(A B)`. -/
theorem matMul_neg_left (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matNeg A M K) B M K N) (matNeg (matMul A B M K N) M N) M N := by
  exact ipra_chain matEq_trans [
    matMul_congr_left B M K N (matNeg_eq_scaleMat A M K),
    scaleMat_mul_right (negative scalarOne) A B M K N,
    matEq_symm (matNeg_eq_scaleMat (matMul A B M K N) M N)]

/-- Right-multiplication commutes with matrix negation: `A (-B) = -(A B)`. -/
theorem matMul_neg_right (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matNeg B K N) M K N) (matNeg (matMul A B M K N) M N) M N := by
  exact ipra_chain matEq_trans [
    matMul_congr_right A M K N (matNeg_eq_scaleMat B K N),
    scaleMat_mul_left (negative scalarOne) A B M K N,
    matEq_symm (matNeg_eq_scaleMat (matMul A B M K N) M N)]

/-- Scalar multiplication distributes over matrix addition: `s (A + B) = s A + s B`. -/
theorem scaleMat_add (s A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (matAdd A B M N) M N)
      (matAdd (scaleMat s A M N) (scaleMat s B M N) M N) M N := by
  exact ipra_chain matEq_trans [
    scaleMat_eq_mul_left s (matAdd A B M N) M N,
    matMul_add_right (scalarMat s M) A B M M N,
    matAdd_congr_matEq (matEq_symm (scaleMat_eq_mul_left s A M N))
      (matEq_symm (scaleMat_eq_mul_left s B M N))]

/-- Scalar multiplication commutes with matrix negation: `s (-A) = -(s A)`. -/
theorem scaleMat_neg (s A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (matNeg A M N) M N) (matNeg (scaleMat s A M N) M N) M N := by
  exact ipra_chain matEq_trans [
    scaleMat_eq_mul_left s (matNeg A M N) M N,
    matMul_neg_right (scalarMat s M) A M M N,
    matNeg_congr_matEq (matEq_symm (scaleMat_eq_mul_left s A M N))]

/-- Uniqueness of two-sided matrix inverses: if `B A = I` and `A C = I`, then `B = C`. -/
theorem matInv_unique (A B C m : PTm n)
    (hBA : Γ ⊢[PRAAx] matEq (matMul B A m m m) (identityMat m) m m)
    (hAC : Γ ⊢[PRAAx] matEq (matMul A C m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq B C m m := by
  refine matEq_trans (matEq_symm (matMul_inverse_pair_right B m hAC)) ?_
  ipra_mat_mul [hBA]

theorem transpose_matAdd (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matAdd A B M N) M N)
      (matAdd (transpose A M N) (transpose B M N) N M) N M := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj]
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  refine (matAdd_at _ _ _ _ _ _ hj hi).eqTrans (.eqTrans ?_ (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)
  exact (add_congr (transpose_lookup _ _ _ _ _ hi hj) (transpose_lookup _ _ _ _ _ hi hj)).eqSymm

theorem transpose_matNeg (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matNeg A M N) M N) (matNeg (transpose A M N) N M) N M := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj]
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  refine (matNeg_at _ _ _ _ _ hj hi).eqTrans (.eqTrans ?_ (matNeg_at _ _ _ _ _ hi hj).eqSymm)
  exact (negative_congr (transpose_lookup _ _ _ _ _ hi hj)).eqSymm

#print axioms transpose_matAdd
#print axioms transpose_matNeg
#print axioms matNeg_neg
#print axioms matMul_add_right
#print axioms matMul_add_left
#print axioms matNeg_eq_scaleMat
#print axioms matMul_neg_left
#print axioms matMul_neg_right
#print axioms scaleMat_add
#print axioms scaleMat_neg
#print axioms matInv_unique

end LeanProofs.IPRA.Analysis.RationalMatrixDistributivity

namespace LeanProofs.IPRA.Analysis.RationalActionScale

open_ipra
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra (matEq matEq_trans matMul)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplying two scaled rectangular factors scales their product by the product of the scalars. -/
theorem scale_product (s t A B b k r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat s A b k) (scaleMat t B k r) b k r)
      (scaleMat (multiply s t) (matMul A B b k r) b r) b r :=
  matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left _ _ _ _ _ _))
      (scaleMat_scaleMat _ _ _ _ _))

#print axioms scale_product

end LeanProofs.IPRA.Analysis.RationalActionScale
