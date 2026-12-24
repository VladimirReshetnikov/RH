import IPRADerivations.Analysis.FiniteOperations.FiniteSums.LineRegularity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAxisEntry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitTest
import IPRADerivations.Foundations.RadixInsert

/-! # A coordinate line of digit columns

Set the free digit of the base word to zero. The column of any
aligned word then equals this fixed column plus the free digit
times the corresponding unit column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_or_iff mem_neg_iff)
open ModelCompleteness (PRAModel)
open RuntimePermutationWords (digit)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDigitColumns (cell_read)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalMatrixAlgebra (matEq matEq_of_cells)
open RationalSignedInteger (natCode_congr)
open RationalStarAlgebraTraceForm (stdCol)

def base (A d i u : PTm 1) :=
  RationalDigitColumns.column d A (RadixInsert.insert A d u i zero)

theorem digit_line {M : PRAModel} {x : M.V} {A d i u v : PTm 1}
    (ha : le one A ∈ theory M x) (hi : lt i d ∈ theory M x)
    (same : ResidueGrid.aligned M x A d i u v) :
    matEq (RationalDigitColumns.column d A v)
      (column (base A d i u) (stdCol d i) d (digit A v i)) d one ∈ theory M x := by
  apply matEq_of_cells
  intro k j hk hj
  by_cases eq : (k ≐ i) ∈ theory M x
  · ipra_derive [eq,hi,hj,ha]
    ipra_rw [eq,Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
    refine rationalEq_trans (rationalEq_of_eq (cell_read _ _ hi (le_refl one)))
      (rationalEq_symm (axis_diag _ hi ?_))
    exact (cell_read _ _ hi (le_refl one)).eqTrans
      (natCode_congr (RadixInsert.digit_insert u ha hi ha))
  · have ne := mem_neg_iff.mpr eq
    have digit_eq := same k hk (mem_or_iff.mp (ipra_fact [ne] => Order.lt_or_gt_of_ne ne))
    ipra_derive [digit_eq,ne,hi,hk,hj,ha]
    ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
    refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_symm (axis_off _ _ hi hk ne))
    exact (cell_read _ _ hk (le_refl one)).eqTrans ((natCode_congr
      (digit_eq.eqTrans (RadixInsert.digit_other u i zero ha hk ne).eqSymm)).eqTrans
        (cell_read _ _ hk (le_refl one)).eqSymm)

#print axioms digit_line

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
