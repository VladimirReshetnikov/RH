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
open LeanProofs.IPRA (two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix determinant_gram gram_matrix_value)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalPrimeValuation (value nonzero nonzero_mul_iff nonzero_iff_of_rationalEq congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul transpose_identityMat)
open RationalMatrixAlgebra
  (matEq matEq_refl matEq_symm matEq_trans matMul subst_matMul matEq_matMul
   matEq_matMul_product matMul_congr_left identityMat determinant_congr_matEq)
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

/-- A pullback identity holds after evaluating on any family of columns. -/
theorem metricGram_mul {W C H m r : PTm n} (Y k : PTm n)
    (form : Γ ⊢[PRAAx] matEq (metricGram W C m r) H r r) :
    Γ ⊢[PRAAx] matEq (metricGram W (matMul C Y m r k) m k) (metricGram H Y r k) k k :=
  matEq_trans (metricGram_right_factor W C Y m r k)
    (metricGram_congr_matEq form (matEq_refl Y r k))

/-- Compute the Gram matrix of a family given by its coordinates in a
rectangular map. Neither the map nor the form needs full rank. -/
theorem metricGram_pullback {W C Y Z H m r k : PTm n}
    (columns : Γ ⊢[PRAAx] matEq Z (matMul C Y m r k) m k)
    (form : Γ ⊢[PRAAx] matEq (metricGram W C m r) H r r) :
    Γ ⊢[PRAAx] matEq (metricGram W Z m k) (metricGram H Y r k) k k :=
  matEq_trans (metricGram_congr_matEq (matEq_refl W m m) columns) (metricGram_mul Y k form)

/-- Pulling the induced form back along any right inverse recovers the original form. -/
theorem metricGram_right_inverse {W C Y H m r : PTm n}
    (inv : Γ ⊢[PRAAx] matEq (matMul C Y m r m) (identityMat m) m m)
    (form : Γ ⊢[PRAAx] matEq (metricGram W C m r) H r r) :
    Γ ⊢[PRAAx] matEq (metricGram H Y r m) W m m :=
  matEq_trans (matEq_symm (metricGram_pullback (matEq_symm inv) form)) (metricGram_id_basis W m)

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
    metricGram_pullback columns pull,
    matEq_symm (matEq_gramMatrix_metricGram H Y m)]

/-- The determinant identity holds even for a singular form or a singular matrix of columns. -/
theorem determinant_metricGram (H B m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H B m m) m)
      (multiply (multiply (determinant B m) (determinant B m)) (determinant H m)) :=
  ipra_chain rationalEq_trans [
    determinant_congr_matEq _ _ m (matEq_symm (matEq_gramMatrix_metricGram H B m)),
    determinant_gram H B m,
    rationalEq_of_eq (multiply_commutative _ _)]

/-- A nonsingular square Gram matrix forces both the form and the columns to be nonsingular. -/
theorem metricGram_nonzero_factors {H B m : PTm n}
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H B m m) m)) :
    Γ ⊢[PRAAx] nonzero (determinant H m) ⋏ nonzero (determinant B m) := by
  have prod := (nonzero_iff_of_rationalEq (determinant_metricGram H B m)).iffMp h
  have parts := (nonzero_mul_iff _ _).iffMp prod
  exact .andI parts.andE₂ ((nonzero_mul_iff _ _).iffMp parts.andE₁).andE₁

/-- Changing basis adds twice the valuation of the basis determinant. -/
theorem metricGram_value (p H B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (metricGram H B m m) m) ⋏
      ZT.eq (value p (determinant (metricGram H B m m) m))
        (value p (determinant H m) + ZT.ofNat two * value p (determinant B m)) := by
  have gram := gram_matrix_value p H B m hp hH hB
  have eq := congr_value p _ _ hp gram.andE₁
    (determinant_congr_matEq _ _ m (matEq_symm (matEq_gramMatrix_metricGram H B m)))
  exact .andI eq.andE₁ (ZT.eq_trans eq.andE₂ gram.andE₂)

#print axioms metricGram_right_inverse
#print axioms gramMatrix_pullback
#print axioms determinant_metricGram
#print axioms metricGram_nonzero_factors
#print axioms metricGram_value

end RationalGramPullback
end LeanProofs.IPRA.Analysis
