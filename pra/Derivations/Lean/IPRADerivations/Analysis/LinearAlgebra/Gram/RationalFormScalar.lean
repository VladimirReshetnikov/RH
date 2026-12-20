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
  matEq_symm (matMul_inverse_pair_left T h (ratInv_mul_right R h nz))

theorem form_commute (nz : Γ ⊢[PRAAx] nonzero (determinant R h))
    (a : Γ ⊢[PRAAx] matEq (matMul R X h h h) (matMul Z R h h h) h h)
    (b : Γ ⊢[PRAAx] matEq (matMul T X h h h) (matMul Z T h h h) h h) :
    let W := formScalar R T h
    Γ ⊢[PRAAx] matEq (matMul W X h h h) (matMul X W h h h) h h := by
  intro W
  let L := ratInv R h
  have split := form_factor T nz
  have left := matMul_replace_right L h b
  have move := matEq_trans (matMul_congr_right Z h h h split)
    (matMul_replace_left W h (matEq_symm a))
  have read := matMul_inverse_pair_left X h (ratInv_mul_left R h nz)
  exact matEq_trans left (matEq_trans (matMul_congr_right L h h h move)
    (matMul_replace_left W h read))

#print axioms form_commute

end LeanProofs.IPRA.Analysis.RationalMetricGraph
