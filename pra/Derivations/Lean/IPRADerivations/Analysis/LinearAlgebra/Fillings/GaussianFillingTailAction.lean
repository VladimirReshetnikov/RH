import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchColumn

/-! # A branch seed with a common first row removed

When every nonempty lower column lost its top box, the selected columns
in the branching formula start at one. Reading the input one column
later therefore turns the branching action into an ordinary flag vector.
Empty minors impose no condition on the selected columns. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_after)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianFillingAction (columns subst_columns initialFilling initialFilling_at subst_initialFilling
  factor factor_at value subst_value operator subst_operator seedAt_action vector vector_at subst_vector)
open GaussianInitialSelectors (initialRows subst_initialRows initial_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantLastRowProduct (cell_congr minor_lookup)
open GaussianTranslatedNonconstant (recode_congr)
open SpreadMatrixTrace (same row)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at decoded_valid)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable subst_minorTable
  minor_at)
open TerminalFillingProductAction (height subst_height dimension subst_dimension fillingValid
  subst_fillingValid retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d k P m h H i j : PTm n}

def nextColumns (F m : PTm n) := GaussianScalarDeterminantLastRowProduct.minorTable F m zero

ipra_subst nextColumns [GaussianScalarDeterminantLastRowProduct.subst_minorTable]

theorem nextColumns_at (F : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (nextColumns F m) i j ≐ cell F i (succ j) :=
  (minor_lookup _ _ _ _ _ hi hj).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl _) (slot_after zero j (zero_le _)))

private def nextBody : PTm 2 :=
  nextColumns (entry (sndT (var 1)) (var 0)) (dimension (entry (fstT (var 1)) (var 0)))

def nextInputs (D W d : PTm n) := sequence nextBody d (pairT D W)

ipra_subst nextInputs

theorem nextInputs_at (D W : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (nextInputs D W d) k ≐ nextColumns (entry W k) (dimension (entry D k)) := by
  ipra_seq hk [nextBody,subst_nextColumns,subst_entry,subst_dimension]

def dropped (A D d : PTm n) :=
  let h := height (entry (Syn.shift A) (var 0))
  let H := height (entry (Syn.shift D) (var 0))
  Fm.all (lt (var 0) (Syn.shift d) ⟶ (lt h H ⋎ (h ≐ zero)))

ipra_subst dropped [subst_height,subst_entry]

theorem dropped_at (drop : Γ ⊢[PRAAx] dropped A D d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] lt (height (entry A k)) (height (entry D k)) ⋎ (height (entry A k) ≐ zero) := by
  ipra_elim drop at k with [hk] using [dropped,subst_height,subst_entry]

theorem tail_minor (F : PTm n) (p : Γ ⊢[PRAAx] selectionIn P h m)
    (fit : Γ ⊢[PRAAx] le H m) (drop : Γ ⊢[PRAAx] lt h H ⋎ (h ≐ zero)) :
    Γ ⊢[PRAAx] scalarDet (minorTable F P (selected h H) m h) h ≐
      scalarDet (minorTable (nextColumns F m) P (initialRows h) m h) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [p,fit,drop] using [subst_selectionIn,subst_minorTable,subst_selected,
    subst_nextColumns,subst_initialRows,subst_valueEqual,subst_cell]
  ipra_scope [i,j] sh Δ shifting [h,H]
  have more : Δ ⊢[PRAAx] lt h' H' :=
    .orE drop Prf.hyp0 (lt_zero_absurd _ (lt_congr (.eqRefl _) Prf.hyp0 hj.wk))
  have col := (entry_congr (of_lt (tailSelectors h') (initialRows h') more) (.eqRefl j)).eqTrans
    (tail_at hj)
  have a := selection_in_at p hi
  have b := lt_of_lt_of_le hj (le_trans (le_of_lt more) fit)
  apply value_equal_of_code
  refine (minor_at _ _ _ _ _ _ _ hi hj a).eqTrans (Prf.eqTrans ?_ (minor_at _ _ _ _ _ _ _ hi hj a).eqSymm)
  exact recode_congr (ipra_chain [cell_congr (.eqRefl _) (.eqRefl _) col,
    ← nextColumns_at _ a b,← cell_congr (.eqRefl _) (.eqRefl _) (initial_at _ _ hj)])

theorem tail_value (W : PTm n) (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid A P d) :
    Γ ⊢[PRAAx] value A W P (newColumns A D d) d ≐ value A (nextInputs A W d) P (initialFilling A d) d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [r,drop,hp] using [subst_room,subst_dropped,subst_diagramRowValid,
    subst_newColumns,subst_nextInputs,subst_initialFilling]
  refine ipra_chain [factor_at _ _ _ _ _,?_,← factor_at _ _ _ _ _]
  dsimp only [factor]
  ipra_rw [newColumns_at _ _ hk,nextInputs_at _ _ hk,initialFilling_at _ hk]
    using [subst_minorTable,subst_scalarDet]
  exact tail_minor _ (diagram_row_at _ _ _ _ hp hk) (room_at r hk).andE₂ (dropped_at drop hk)

theorem tail_action (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d)
    (drop : Γ ⊢[PRAAx] dropped A D d) (init : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d) :
    let R := retainedFillingCount A d
    Γ ⊢[PRAAx] same (rightMap (operator A W d) (branchSeed A D d) R R one)
      (vector A (nextInputs A W d) d) R one := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [ha,b,r,drop,init] using [subst_fillingValid,subst_branches,subst_room,
    subst_dropped,subst_columns,subst_initialFilling,subst_rightMap,subst_operator,subst_branchSeed,
    subst_vector,subst_nextInputs,subst_retainedFillingCount]
  ipra_scope [i,j] sh Δ shifting [W]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  refine ipra_chain [seedAt_action _ ha (newColumns_valid b r) hi,?_,← vector_at _ _ _ hi]
  ipra_rw [init] using [subst_value]
  exact tail_value W' r drop (decoded_valid _ _ _ ha)

#print axioms subst_nextColumns
#print axioms nextColumns_at
#print axioms subst_nextInputs
#print axioms nextInputs_at
#print axioms subst_dropped
#print axioms dropped_at
#print axioms tail_minor
#print axioms tail_value
#print axioms tail_action

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
