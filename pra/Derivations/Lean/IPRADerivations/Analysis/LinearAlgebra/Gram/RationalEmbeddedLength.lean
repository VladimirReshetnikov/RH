import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SpreadBasisShortScalar

/-! # From embedded entry bounds to squared column lengths

For a rational map F with b rows, bound the entries of F W in Gaussian
coordinates. Summing over these rows gives the bound b H² on the squared
lengths of the columns of W in the metric induced by F. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short (scalar_upper)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalGaussianEmbedding (embed embed_congr subst_embed)
open RationalIndependentColumns (columnCap gram_product)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (colVec subst_colVec metricGram_diag_eq_quadForm rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalRowSpanGaussianEmbedding (matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W A b k s j H : PTm n}

def column (A b j H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶
    bounded (embed (cell (Syn.shift A) (var 0) (Syn.shift j))) (Syn.shift H) one)

def entries (A b s H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ column (Syn.shift A) (Syn.shift b) (var 0) (Syn.shift H))

ipra_subst column [Syn.shift_subst,Syn.subst_shift,subst_bounded,subst_embed,subst_cell]
ipra_subst entries [Syn.shift_subst,Syn.subst_shift,subst_column]

theorem column_at (h : Γ ⊢[PRAAx] entries A b s H) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] column A b j H := by
  ipra_elim h at j with [hj] using [entries,subst_column]

theorem diagonal (hj : Γ ⊢[PRAAx] lt j s) (h : Γ ⊢[PRAAx] column A b j H) :
    Γ ⊢[PRAAx] rationalLE (cell (matMul (transpose A b s) A s b s) j j) (natCode (b*(H*H))) := by
  apply scalar_upper
  refine bound_congr (matMul_cell_embedding _ _ _ _ _ _ _ hj hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_bound (H*H) one [hi] with [hj] using [subst_scalarData,subst_matrix,subst_transpose]
  ipra_scope i sh Δ shifting [A,b,s,j,H]
  have a : Δ ⊢[PRAAx] bounded (embed (cell A' i j')) H' one := h.allOpen.wk.impE hi
  have et := (matrix_lookup (transpose A' b' s') s' b' j' i hj hi).eqTrans
    (embed_congr (transpose_lookup A' b' s' j' i hj hi))
  have l := bound_congr et.eqSymm (.eqRefl _) (.eqRefl _) a
  have r := bound_congr (matrix_lookup A' b' s' i j' hi hj).eqSymm (.eqRefl _) (.eqRefl _) a
  exact bound_congr (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one l r)

theorem length (hj : Γ ⊢[PRAAx] lt j s) (h : Γ ⊢[PRAAx] column (matMul F W b k s) b j H) :
    Γ ⊢[PRAAx] rationalLE (quadForm (metricGram (identityMat b) F b k) (colVec W k j) k)
      (natCode (b*(H*H))) := by
  let A := matMul F W b k s
  have id := matMul_id_right (Γ := Γ) (transpose A b s) s b
  have eq := matEq_trans (matMul_congr_left A s b s (matEq_symm id))
    (gram_product (identityMat b) F W b k s)
  exact rationalLE_of_rationalEq_left (metricGram_diag_eq_quadForm _ _ _ _ _ hj)
    (rationalLE_of_rationalEq_left (matEq_at eq hj hj) (diagonal hj h))

theorem cap (h : Γ ⊢[PRAAx] entries (matMul F W b k s) b s H) :
    Γ ⊢[PRAAx] columnCap (metricGram (identityMat b) F b k) W k s (natCode (b*(H*H))) := by
  unfold columnCap
  ipra_enter [hj] with [h] using [subst_entries,subst_matMul,subst_metricGram,subst_identityMat,
    subst_rationalLE,subst_quadForm,subst_colVec,subst_natCode]
  exact length hj (column_at h hj)

#print axioms diagonal
#print axioms length
#print axioms cap

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength
