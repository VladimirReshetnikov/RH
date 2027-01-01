import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalReducedComposition
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedNormalization

/-! # Recovering a rational coefficient column after normalization

Reading the first column, normalizing each rational and repacking into
singleton rows preserves the embedded matrix, including for noncanonical
input codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalReducedComposition

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalGaussianEmbedding (embed_congr embed_recode rational_equal_of_embed)
open RationalMatrixAlgebra (matrix_eq_iff matEq matEqRow)
open RationalPolynomialBuffersGaussianEmbedding (normalized normalized_at subst_normalized)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarRows (rows cell_at subst_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_strip_matrix (F m : PTm n) :
    Γ ⊢[PRAAx] matrix (rows (normalized (strip F m) m) m) m one ≐ matrix F m one := by
  refine (matrix_eq_iff _ _ _ _).iffMpr ?_
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_rows,subst_normalized,subst_strip]
  ipra_scope [i,_] _ _ shifting [F,m]
  ipra_rw [le_antisymm (Common.le_of_lt_succ hj) (zero_le _)] using [subst_rationalEq,subst_cell]
  apply rational_equal_of_embed
  have e := (cell_at (normalized (strip F' m') m') m' i hi).eqTrans (normalized_at _ _ _ hi)
  exact (embed_congr e).eqTrans ((embed_recode _).eqTrans (embed_congr (strip_at _ _ _ hi)))

#print axioms normalized_strip_matrix

end LeanProofs.IPRA.Analysis.RationalReducedComposition
