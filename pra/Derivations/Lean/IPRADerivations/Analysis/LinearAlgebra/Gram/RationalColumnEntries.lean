import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct

/-! # Entry bounds on individual columns and their images -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (embed_congr subst_embed)
open RationalIndependentColumns (column_mul)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec subst_colVec colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A V b m N j H : PTm n}

theorem entries_colVec (h : Γ ⊢[PRAAx] entries V m N H) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entries (colVec V m j) m one H := by
  unfold entries column
  ipra_enter [hz,hi] with [h,hj] using [subst_entries,subst_colVec,subst_cell,subst_embed,subst_bounded]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_cell,subst_embed,subst_bounded]
  exact bound_congr (embed_congr (colVec_at _ _ _ _ hi)).eqSymm (.eqRefl _) (.eqRefl _)
    (entries_at h hi hj)

theorem column_of_colVec (h : Γ ⊢[PRAAx] entries (colVec V m j) m one H) :
    Γ ⊢[PRAAx] column V m j H := by
  unfold column
  ipra_enter [hi] with [h] using [subst_entries,subst_colVec,subst_cell,subst_embed,subst_bounded]
  exact bound_congr (embed_congr (colVec_at _ _ _ _ hi)) (.eqRefl _) (.eqRefl _)
    (entries_at h hi (le_refl one))

theorem entries_mul_colVec (h : Γ ⊢[PRAAx] entries (matMul A V b m N) b N H)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entries (matMul A (colVec V m j) b m one) b one H :=
  entries_congr (column_mul _ _ _ _ _ _ hj) (entries_colVec h hj)

theorem column_of_mul_colVec (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] entries (matMul A (colVec V m j) b m one) b one H) :
    Γ ⊢[PRAAx] column (matMul A V b m N) b j H :=
  column_of_colVec (entries_congr (matEq_symm (column_mul _ _ _ _ _ _ hj)) h)

#print axioms entries_colVec
#print axioms column_of_colVec
#print axioms entries_mul_colVec
#print axioms column_of_mul_colVec

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength
