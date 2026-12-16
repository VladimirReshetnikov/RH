import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Factoring the left family in a pairing determinant

Writing X = K (A T) moves the transpose of A T to the left of
the pairing of K with W. This does not require a symmetric metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (determinant_transpose)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K X A T R G d a : PTm n}

theorem pair_factor (W : PTm n)
    (eq : Γ ⊢[PRAAx] matEq X (matMul K (matMul A T a a a) d a a) d a)
    (rows : Γ ⊢[PRAAx] matEq R (matMul (transpose X d a) G a d d) a d) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul R W a d a) a)
      (multiply (multiply (determinant A a) (determinant T a))
        (determinant (matMul (matMul (transpose K d a) G a d d) W a d a) a)) := by
  let B := matMul A T a a a
  let P := transpose B a a
  have adj := matEq_trans (transpose_congr_matEq eq) (transpose_matMul K B d a a)
  have left := matEq_trans rows (matEq_trans (matMul_congr_left G a d d adj)
    (matMul_assoc P (transpose K d a) G a a d d))
  have split := matEq_trans (matMul_congr_left W a d a left) (matMul_assoc P _ W a a d a)
  refine rationalEq_trans (determinant_congr_matEq _ _ a split) (rationalEq_trans (determinant_matMul P _ a) ?_)
  exact rationalEq_multiply_congr (rationalEq_trans (determinant_transpose B a) (determinant_matMul A T a))
    (rationalEq_refl _)

#print axioms pair_factor

end LeanProofs.IPRA.Analysis.RationalMetricGraph
