import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDeterminantOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithSlices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # Loewner order on diagonal rational matrices

The ith summand of vᵀ D v is Dᵢᵢ vᵢ². Comparing those terms only
requires that each square is nonnegative. The two diagonal entries
may have either sign. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Order (zero_lt_one)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply)
open RationalFiniteSum (sum term subst_term sum_monotone termwiseLE)
open RationalLocalSmith (isDiagMat subst_isDiagMat)
open RationalMatrixAlgebra (matMul matMul_cell matMul_term subst_matMul)
open RationalOrderLaws (sq_nonneg)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalRowSpanGaussianEmbedding (columnBody)
open RationalSmithCut (diagonal_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D S m i : PTm n}

private theorem diagonal_term (v : PTm n) (hd : Γ ⊢[PRAAx] isDiagMat D m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] term columnBody i
      (columnData v (entry (matMul (transpose v m one) D one m m) zero) zero) ≐
        multiply (cell D i i) (multiply (cell v i zero) (cell v i zero)) := by
  have row := (diagonal_product (transpose v m one) hd zero_lt_one hi).eqTrans
    (multiply_congr (transpose_lookup v m one zero i zero_lt_one hi) (.eqRefl _))
  exact ipra_chain [
    matMul_term (matMul (transpose v m one) D one m m) v zero zero i,
    multiply_congr (row.eqTrans (multiply_commutative _ _)) (.eqRefl _),
    multiply_associative _ _ _]

theorem quadForm_le_of_diagonal (v : PTm n) (hd : Γ ⊢[PRAAx] isDiagMat D m)
    (hs : Γ ⊢[PRAAx] isDiagMat S m) (diag : Γ ⊢[PRAAx] diagLe D S m) :
    Γ ⊢[PRAAx] rationalLE (quadForm D v m) (quadForm S v m) := by
  have form (A : PTm n) : Γ ⊢[PRAAx] sum columnBody m
      (columnData v (entry (matMul (transpose v m one) A one m m) zero) zero) ≐ quadForm A v m :=
    (matMul_cell (matMul (transpose v m one) A one m m) v one m one zero zero
      zero_lt_one zero_lt_one).eqSymm
  refine rationalLE_congr (form D) (form S) (sum_monotone _ _ _ _ _ ?_)
  unfold termwiseLE
  ipra_enter [hi] with [hd,hs,diag] using [subst_isDiagMat,subst_diagLe,subst_term,
    subst_columnData,subst_entry,subst_matMul,subst_transpose,subst_rationalLE]
  ipra_scope i sh _
  exact rationalLE_congr (diagonal_term (sh v) hd hi).eqSymm (diagonal_term (sh v) hs hi).eqSymm
    (multiply_monotone_right _ _ _ (nonneg_num_of_rationalLE_zero (sq_nonneg _)) (diagLe_at diag hi))

theorem loewner_of_diagonal (hd : Γ ⊢[PRAAx] isDiagMat D m) (hs : Γ ⊢[PRAAx] isDiagMat S m)
    (diag : Γ ⊢[PRAAx] diagLe D S m) : Γ ⊢[PRAAx] loewnerLe D S m := by
  unfold loewnerLe
  ipra_enter [] with [hd,hs,diag] using [subst_isDiagMat,subst_diagLe,subst_rationalLE,subst_quadForm]
  exact quadForm_le_of_diagonal (var 0) hd hs diag

#print axioms quadForm_le_of_diagonal
#print axioms loewner_of_diagonal

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
