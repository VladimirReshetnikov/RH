import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! # Subproducts of rectangular rational matrices

An equality for two adjacent factors can be applied regardless of how
the triple product was parenthesized. An inverse on just one side suffices
to cancel the two factors. For square matrices a factorization also
determines the determinant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D M N K L : PTm n}

/-- Substitute `BC = D` in `(AB)C`. -/
theorem matMul_replace_right (A M : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul B C N K L) D N L) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B M N K) C M K L) (matMul A D M N L) M L :=
  matEq_trans (matMul_assoc A B C M N K L) (matMul_congr_right A M N L h)

/-- Substitute `AB = D` in `A(BC)`. -/
theorem matMul_replace_left (C L : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A B M N K) D M K) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul B C N K L) M N L) (matMul D C M K L) M L :=
  matEq_trans (matEq_symm (matMul_assoc A B C M N K L)) (matMul_congr_left C M K L h)

theorem matMul_inverse_pair_right (A M : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul B C N K N) (identityMat N) N N) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B M N K) C M K N) A M N :=
  matEq_trans (matMul_replace_right A M h) (matMul_id_right A M N)

theorem matMul_inverse_pair_left (C K : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A B M N M) (identityMat M) M M) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul B C N M K) M N K) C M K :=
  matEq_trans (matMul_replace_left C K h) (matMul_id_left C M K)

/-- Read off the determinant of `C` from a factorization `AB = C`. -/
theorem determinant_of_factorization {a b : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul A B M M M) C M M)
    (ha : Γ ⊢[PRAAx] rationalEq (determinant A M) a)
    (hb : Γ ⊢[PRAAx] rationalEq (determinant B M) b) :
    Γ ⊢[PRAAx] rationalEq (determinant C M) (multiply a b) :=
  rationalEq_trans (determinant_congr_matEq _ _ M (matEq_symm h))
    (rationalEq_trans (determinant_matMul A B M) (rationalEq_multiply_congr ha hb))

#print axioms determinant_of_factorization

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
