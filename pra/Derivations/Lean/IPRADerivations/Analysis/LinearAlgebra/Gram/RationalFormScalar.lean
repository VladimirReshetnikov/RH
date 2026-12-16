import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

/-! # The change between two forms with the same adjoints

The map carrying the first form to the second commutes with each
operator for which the two adjoint identities hold. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R T X Z h : PTm n}

def formScalar (R T h : PTm n) := matMul (ratInv R h) T h h h
ipra_subst formScalar [RationalPositiveDefiniteInverse.subst_ratInv,subst_matMul]

theorem form_factor (T : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant R h)) :
    Γ ⊢[PRAAx] matEq T (matMul R (formScalar R T h) h h h) h h :=
  matEq_symm (matEq_trans (matEq_symm (matMul_assoc R (ratInv R h) T h h h h))
    (matEq_trans (matMul_congr_left T h h h (ratInv_mul_right R h nz)) (matMul_id_left T h h)))

theorem form_commute (nz : Γ ⊢[PRAAx] nonzero (determinant R h))
    (a : Γ ⊢[PRAAx] matEq (matMul R X h h h) (matMul Z R h h h) h h)
    (b : Γ ⊢[PRAAx] matEq (matMul T X h h h) (matMul Z T h h h) h h) :
    let W := formScalar R T h
    Γ ⊢[PRAAx] matEq (matMul W X h h h) (matMul X W h h h) h h := by
  intro W
  let L := ratInv R h
  have split := form_factor T nz
  have left := matEq_trans (matMul_assoc L T X h h h h) (matMul_congr_right L h h h b)
  have move := matEq_trans (matMul_congr_right Z h h h split)
    (matEq_trans (matEq_symm (matMul_assoc Z R W h h h h)) (matMul_congr_left W h h h (matEq_symm a)))
  have read := matEq_trans (matEq_symm (matMul_assoc L R X h h h h))
    (matEq_trans (matMul_congr_left X h h h (ratInv_mul_left R h nz)) (matMul_id_left X h h))
  exact matEq_trans left (matEq_trans (matMul_congr_right L h h h move)
    (matEq_trans (matEq_symm (matMul_assoc L _ W h h h h)) (matMul_congr_left W h h h read)))

#print axioms form_commute

end LeanProofs.IPRA.Analysis.RationalMetricGraph
