import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalEmbeddedDeterminantNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnEnergy

/-! # Euclidean energy under the rational-to-Gaussian embedding

A column has the same squared length before and after embedding.
If the source stores several vectors consecutively in one column,
each contiguous block inherits the bound for the entire column. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal (diagonalValue)
open LeanProofs.IPRA.Order (add_lt_add_left)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalLE transitive)
open RationalBlockMatrices (subMat subMat_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalFiniteSum (sum_ext)
open RationalGaussianEmbedding (embed embed_congr)
open RationalMatrixAlgebra (identityMat matEq_at matMul_congr_left matMul_id_right cell_congr)
open RationalMetricTraceInequalities (columnSquares columnSquares_at columnSquares_nonnegative
  column_gram)
open RationalNonnegativeFiniteSums (segment_le)
open RationalOrderLaws (rationalLE_of_rationalEq rationalLE_of_rationalEq_left)
open RationalOrthogonalBasis (colVec colVec_at)
open RationalPositiveDefiniteInverse (quadForm)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (norm_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V Y m j k a b q : PTm n}

theorem identity_column_energy (V m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (identityMat m) V m) (RationalFiniteSum.sum columnSquares m V) :=
  rationalEq_trans (matEq_at (matMul_congr_left V one m one (matMul_id_right _ one m))
    (le_refl one) (le_refl one)) (rationalEq_of_eq (column_gram V m))

/-- The Gaussian column can be part of a larger table. Only its values matter. -/
theorem embedded_entries {T : PTm n}
    (entries : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift T) (var 0) (Syn.shift j) ≐ embed (cell (Syn.shift V) (var 0) zero))) :
    Γ ⊢[PRAAx] rationalEq (quadForm (identityMat m) V m) (diagonalValue one T m zero j) := by
  refine rationalEq_trans (identity_column_energy V m) (rationalEq_of_eq ?_)
  refine Prf.eqTrans ?_ (column_eq_diagonalValue T m j)
  apply sum_ext
  ipra_enter [hi]
  have e := entries.allOpen.wk.impE hi
  exact rationalEq_of_eq (ipra_chain [columnSquares_at _ _, ← norm_embed _,
    ← qnormSq_congr e, ← entry_at _ _ _])

theorem embedded_vector (V m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (identityMat m) V m)
      (diagonalValue one (matrix V m one) m zero zero) := by
  apply embedded_entries
  ipra_enter [hi]
  exact matrix_lookup _ _ _ _ _ hi (le_refl one)

theorem embedded_column (Y m : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (quadForm (identityMat m) (colVec Y m j) m)
      (diagonalValue one (matrix Y m k) m zero j) := by
  apply embedded_entries
  ipra_enter [hi] with [hj]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embed_congr (colVec_at _ _ _ _ hi).eqSymm)

theorem embedded_vector_le (h : Γ ⊢[PRAAx] rationalLE (quadForm (identityMat m) V m) q) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue one (matrix V m one) m zero zero) q :=
  rationalLE_of_rationalEq_left (embedded_vector V m) h

theorem column_segment_le (Y j : PTm n) (inside : Γ ⊢[PRAAx] le (a+b) m) :
    Γ ⊢[PRAAx] rationalLE (quadForm (identityMat b) (subMat Y a j b one) b)
      (quadForm (identityMat m) (colVec Y m j) m) := by
  have h := segment_le columnSquares a b m (colVec Y m j) inside (columnSquares_nonnegative _ _)
  refine rationalLE_of_rationalEq (rationalEq_symm (rationalEq_trans
    (identity_column_energy _ _) (rationalEq_of_eq ?_))) (rationalEq_symm (identity_column_energy _ _)) h
  apply sum_ext
  ipra_enter [hi] with [inside]
  ipra_scope i sh Δ shifting [Y,j,m,a,b]
  have e := (subMat_at Y' a' j' b' one i zero hi (le_refl one)).eqTrans
    ((cell_congr (.eqRefl Y') (.eqRefl _) (add_zero j')).eqTrans
      (colVec_at Y' m' j' _ (lt_of_lt_of_le (add_lt_add_left a' hi) inside)).eqSymm)
  exact rationalEq_of_eq (ipra_chain [columnSquares_at _ _, multiply_congr e e,
    ← columnSquares_at _ _, ← offset_at columnSquares _ _ _])

theorem embedded_segment_le (inside : Γ ⊢[PRAAx] le (a+b) m)
    (h : Γ ⊢[PRAAx] rationalLE (quadForm (identityMat m) (colVec Y m j) m) q) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue one (matrix (subMat Y a j b one) b one) b zero zero) q :=
  embedded_vector_le (transitive (column_segment_le Y j inside) h)

#print axioms identity_column_energy
#print axioms embedded_entries
#print axioms embedded_vector
#print axioms embedded_column
#print axioms embedded_vector_le
#print axioms column_segment_le
#print axioms embedded_segment_le

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
