import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOnesColumn
import IPRADerivations.Core.OffsetOrder

/-! # Sums of fixed Gaussian columns

Multiplication by the column of ones adds all the columns of a table.
Fixedness already gives canonical entries, so the sum is fixed as a
literal equality of entries, including for a table with no columns. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.Analysis.GaussianFixedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalFubini (row subst_row)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at canonical_of_same
  rightMap_canonical)
open SpreadMatrixTrace (same chain flip pre)
open SpreadNeighborKronecker (ones subst_ones ones_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 3} {P V m N x i j : PTm n}

theorem ones_product_at (hc : Γ ⊢[PRAAx] canonicalCells (table f m N x) m N)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (rightMap (table f m N x) (ones N) m N one) i j ≐ row f i N x := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  ipra_qsum_congr [hk] with [hc,hi,hj] using
    [scalarDot,row,subst_scalarData,subst_table,subst_ones,subst_canonicalCells]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _) (ones_at hk hj),
    qmul_one_right _ (canonical_at hc hi hk),table_lookup f _ _ _ _ _ hi hk]

theorem fixed_sum
    (h : Γ ⊢[PRAAx] same (rightMap P (table f m N x) m m N) (table f m N x) m N)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift V) (var 0) zero ≐ row f (var 0) (Syn.shift N) (Syn.shift x))) :
    Γ ⊢[PRAAx] same (rightMap P V m m one) V m one := by
  have hc := canonical_of_same (flip h) (rightMap_canonical _ _ _ _ _)
  have hv : Γ ⊢[PRAAx] same (rightMap (table f m N x) (ones N) m N one) V m one := by
    unfold same SpreadMatrixTrace.row
    ipra_enter [hi] with [hc] using [subst_rightMap,subst_table,subst_ones,subst_canonicalCells]
    have ev := e.allOpen.wk.impE hi
    ipra_enter [hj] with [hi,hc,ev] using [subst_cell,subst_row,subst_rightMap,subst_table,
      subst_ones,subst_canonicalCells]
    ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
    exact (ones_product_at hc hi (le_refl one)).eqTrans ev.eqSymm
  exact ipra_chain chain with flip [← pre P m hv,fixed_product (ones N) one h,hv]

#print axioms ones_product_at
#print axioms fixed_sum

end LeanProofs.IPRA.Analysis.GaussianFixedColumns
