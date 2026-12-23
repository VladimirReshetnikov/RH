import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianCompletedVandermondeProduct

/-! # Left multiplication by the embedded rational identity

A bounded identity row selects a single entry in any column. The dot
product returns its canonical code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIdentityDot

open_ipra
open GaussianCompletedVandermondeProduct (deltaRow left_delta_dot)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (canonical)
open GaussianRationalMatrixFiniteSums (scalarDot)
open GaussianTranslatedNonconstant (recode recode_eq)
open RationalMatrixAlgebra (identityMat subst_identityMat embed_identity_entry)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i : PTm n}

theorem identity_dot_recode (Z j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scalarDot (matrix (identityMat N) N N) Z N i j ≐ recode (cell Z i j) := by
  apply left_delta_dot _ _ _ _ _ hi
  unfold deltaRow
  ipra_enter [ht] with [hi] using [subst_matrix, subst_identityMat]
  exact (matrix_lookup _ _ _ _ _ hi ht).eqTrans (embed_identity_entry hi ht)

theorem identity_dot (Z j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] canonical (cell Z i j)) :
    Γ ⊢[PRAAx] scalarDot (matrix (identityMat N) N N) Z N i j ≐ cell Z i j :=
  (identity_dot_recode Z j hi).eqTrans (recode_eq _ h)

#print axioms identity_dot_recode
#print axioms identity_dot

end LeanProofs.IPRA.Analysis.RationalIdentityDot
