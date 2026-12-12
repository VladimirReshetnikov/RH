import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTablesProduct

/-! Change just one of the two rectangular factors of a crossed
Gram matrix. Both changes use the original row count and need no
condition on the relative sizes of the row and column sets. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at matrixProduct product_lookup subst_matrixProduct)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode_congr)
open TerminalIndexedMatrix (sameRow subst_sameRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rect (A B r s : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift r) ⟶
  sameRow (Syn.shift A) (Syn.shift B) (Syn.shift s) (var 0))

ipra_subst rect [Syn.subst_shift,Syn.shift_subst,subst_sameRow]

theorem rect_at {A B r s i j : PTm n} (h : Γ ⊢[PRAAx] rect A B r s)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j := by
  ipra_specialize h at i as row with [hi] using [rect,subst_sameRow]
  ipra_elim row at j with [hj] using [sameRow]

private theorem dot {A B C D r s k i j : PTm n}
    (h : Γ ⊢[PRAAx] rect A B r s) (g : Γ ⊢[PRAAx] rect C D s k)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] scalarDot A C s i j ≐ scalarDot B D s i j := by
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [h,g,hi,hj] using [subst_rect]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (rect_at h hi ht) (rect_at g ht hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

private theorem identical (A r s : PTm n) : Γ ⊢[PRAAx] rect A A r s := by
  unfold rect sameRow
  ipra_enter [_hi,_hj]
  exact .eqRefl _

theorem left_factor (A B C D X Y k h : PTm n)
    (chg : Γ ⊢[PRAAx] rect (rightMap A B k k h) D k h)
    (old : Γ ⊢[PRAAx] rect X (rightMap B C k h k) k k)
    (new : Γ ⊢[PRAAx] rect Y (rightMap D C k h k) k k) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct A X k) Y k := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [chg,old,new] using [subst_rect,subst_rightMap,subst_matrixProduct]
  ipra_scope [i,j] sh Δ shifting [A,B,C,D,X,Y,k,h]
  have a := dot (identical A' k' k') old hi hj
  have b := right_map_assoc_at (Γ := Δ) A' B' C' k' k' h' k' i j hi hj
  have c := dot chg (identical C' h' k') hi hj
  apply equal_values_of_recode_equal
  apply recode_congr
  exact (product_lookup _ _ _ _ _ hi hj).eqTrans (a.eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans (b.eqSymm.eqTrans
      ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (c.eqTrans
        ((right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans (rect_at new hi hj).eqSymm))))))

theorem right_factor (A B C D X Y k h : PTm n)
    (chg : Γ ⊢[PRAAx] rect (rightMap B C h k k) D h k)
    (old : Γ ⊢[PRAAx] rect X (rightMap A B k h k) k k)
    (new : Γ ⊢[PRAAx] rect Y (rightMap A D k h k) k k) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct X C k) Y k := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [chg,old,new] using [subst_rect,subst_rightMap,subst_matrixProduct]
  ipra_scope [i,j] sh Δ shifting [A,B,C,D,X,Y,k,h]
  have a := dot old (identical C' k' k') hi hj
  have b := right_map_assoc_at (Γ := Δ) A' B' C' k' h' k' k' i j hi hj
  have c := dot (identical A' k' h') chg hi hj
  apply equal_values_of_recode_equal
  apply recode_congr
  exact (product_lookup _ _ _ _ _ hi hj).eqTrans (a.eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans (b.eqTrans
      ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (c.eqTrans
        ((right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans (rect_at new hi hj).eqSymm))))))

#print axioms left_factor
#print axioms right_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
