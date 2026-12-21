import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Core.Chain

/-!
# Changes of coordinates for rational Gram matrices

For a rectangular matrix of columns `V`, the Gram matrix in the form `G`
is `Vᵀ G V`. Changing the columns by a right factor pulls the resulting
form back once more. For square matrices this works equally well with
the determinant library's product codes.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul transpose_identityMat)
open RationalMatrixAlgebra
  (matEq matEq_refl matEq_symm matEq_trans matMul subst_matMul matEq_matMul
   matEq_matMul_product matMul_congr_left identityMat)
open RationalMatrixProductDeterminant (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMatrixTraceAndProjectors

/-- The `r × r` `G`-metric Gram matrix `Vᵀ G V` of an `m × r` basis matrix `V`. -/
def metricGram (G V m r : PTm n) : PTm n :=
  matMul (matMul (transpose V m r) G r m m) V r m r

ipra_subst metricGram [subst_matMul, subst_transpose]

end RationalMatrixTraceAndProjectors

namespace RationalGramPullback

open RationalMatrixTraceAndProjectors (metricGram)

theorem metricGram_congr_matEq {G G' V V' m r : PTm n}
    (hG : Γ ⊢[PRAAx] matEq G G' m m) (hV : Γ ⊢[PRAAx] matEq V V' m r) :
    Γ ⊢[PRAAx] matEq (metricGram G V m r) (metricGram G' V' m r) r r :=
  matEq_matMul (matEq_matMul (transpose_congr_matEq hV) hG) hV

/-- Rectangular basis change inside a metric Gram matrix.
`(M B)ᵀ G (M B) = Bᵀ (Mᵀ G M) B`. -/
theorem metricGram_right_factor (G M B m r s : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul M B m r s) m s)
      (metricGram (metricGram G M m r) B r s) s s := by
  dsimp only [metricGram]
  ipra_mat_mul [transpose_matMul (Γ := Γ) M B m r s]

theorem metricGram_id_basis (G m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (identityMat m) m m) G m m := by
  dsimp only [metricGram]
  ipra_mat_mul [transpose_identityMat (Γ := Γ) m]

/-- The square determinant and rectangular product conventions agree cell by cell. -/
theorem matEq_gramMatrix_metricGram (G B m : PTm n) :
    Γ ⊢[PRAAx] matEq (gramMatrix G B m) (metricGram G B m m) m m := by
  exact matEq_trans (matEq_symm (matEq_matMul_product (product (transpose B m m) G m) B m))
    (matMul_congr_left B m m m (matEq_symm (matEq_matMul_product (transpose B m m) G m)))

/-- For `Z = C Y` and `H = Cᵀ W C`, the columns `Z` in the form `W` have
the same Gram matrix as `Y` in the form `H`. Both equalities are entrywise. -/
theorem gramMatrix_pullback {W C Y Z H m : PTm n}
    (columns : Γ ⊢[PRAAx] matEq Z (matMul C Y m m m) m m)
    (form : Γ ⊢[PRAAx] matEq (gramMatrix W C m) H m m) :
    Γ ⊢[PRAAx] matEq (gramMatrix W Z m) (gramMatrix H Y m) m m := by
  have pull := matEq_trans (matEq_symm (matEq_gramMatrix_metricGram W C m)) form
  exact ipra_chain matEq_trans [
    matEq_gramMatrix_metricGram W Z m,
    metricGram_congr_matEq (matEq_refl W m m) columns,
    metricGram_right_factor W C Y m m m,
    metricGram_congr_matEq pull (matEq_refl Y m m),
    matEq_symm (matEq_gramMatrix_metricGram H Y m)]

#print axioms gramMatrix_pullback

end RationalGramPullback
end LeanProofs.IPRA.Analysis
