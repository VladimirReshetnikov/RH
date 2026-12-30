import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelTestComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTraceColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskedColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleBlock

/-! # Comparing two families of traces by one weighted operator per family

The two actions may have different degrees. Use the same column of
coefficients on both sides, computed from their signed trace column. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 22600

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalFiberSum (columnWeight columnWeight_at)
open RationalInnerInverse (kernelTest inRows inRows_of_kernelTest_eq)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matSub subst_matSub)
open RationalProjectedEnergy (isRow)
open RationalSingleBlock (one_by_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V : PTm 2} {X Y a b u v R N d : PTm n}

theorem columnWeight_row (W N : PTm n) :
    Γ ⊢[PRAAx] isRow columnWeight (transpose W N one) N zero W := by
  unfold isRow
  ipra_enter [hj] using [subst_rationalEq,subst_inst2,subst_cell,subst_transpose]
  exact rationalEq_of_eq ((columnWeight_at _ _).eqTrans
    (transpose_lookup _ _ _ _ _ (le_refl one) hj).eqSymm)

def weightedProductTrace (U : PTm 2) (N W u a X : PTm n) :=
  matTrace (matMul (weighted columnWeight U N W u a) X a a a) a

ipra_subst weightedProductTrace [subst_matTrace,subst_matMul,subst_weighted]

def traceGap (U V : PTm 2) (N u v a b X Y : PTm n) :=
  matSub (traceColumn U N X a u) (traceColumn V N Y b v) N one

ipra_subst traceGap [subst_matSub,subst_traceColumn]

theorem traceGap_rows
    (h : let W := kernelTest R (traceGap U V N u v a b X Y) d N one
      Γ ⊢[PRAAx] rationalEq (weightedProductTrace U N W u a X) (weightedProductTrace V N W v b Y)) :
    Γ ⊢[PRAAx] inRows R (transpose (traceGap U V N u v a b X Y) N one) d N one := by
  let W := kernelTest R (traceGap U V N u v a b X Y) d N one
  have row := columnWeight_row (Γ := Γ) W N
  apply inRows_of_kernelTest_eq
  apply one_by_one
  exact rationalEq_congr (weighted_trace_column columnWeight U W u X a (le_refl one) row)
    (weighted_trace_column columnWeight V W v Y b (le_refl one) row) h

#print axioms columnWeight_row
#print axioms traceGap_rows

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
