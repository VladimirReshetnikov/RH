import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianKroneckerDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMarkedRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianIntegerProduct

/-! # Integer entries of filling actions

An integer matrix in each column gives integral selected minors and
hence integral action entries. Both lists of fillings can be arbitrary
valid selections. In particular a seed needs no ordering assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianFillingExtension (fits)
open GaussianIntegerCell (isIntCell isIntCell_congr canonical_of_isIntCell isIntCell_qprod)
open GaussianIntegerCells (integerRow integerRect integerCells subst_integerCells integerCells_at
  integerCells_matId integerCells_congr)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadCodedKroneckerDeterminant (isIntCell_scalarDet)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid marked_rows_at)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at
  increasingFillings subst_increasingFillings)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable
  subst_minorTable minor_at)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A d P Q k h m X Y r s : PTm n}

/-- The input matrices can have different dimensions in different columns. -/
def integerInputs (D A d : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  integerCells (entry (Syn.shift A) (var 0)) (dimension (entry (Syn.shift D) (var 0))))

ipra_subst integerInputs

theorem integerInputs_at (ha : Γ ⊢[PRAAx] integerInputs D A d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] integerCells (entry A k) (dimension (entry D k)) := by
  ipra_elim ha at k with [hk] using [integerInputs,subst_integerCells,subst_dimension,subst_entry]

theorem minor_integer (ha : Γ ⊢[PRAAx] integerCells A m)
    (hp : Γ ⊢[PRAAx] selectionIn P h m) (hq : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] integerCells (minorTable A P Q m h) h := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [ha,hp,hq] using [subst_integerCells,subst_selectionIn,subst_minorTable]
  have row := selection_in_at hp hi
  have c := integerCells_at ha row (selection_in_at hq hj)
  exact isIntCell_congr ((minor_at _ _ _ _ _ _ _ hi hj row).eqTrans
    (recode_eq _ (canonical_of_isIntCell c))).eqSymm c

theorem value_integer (ha : Γ ⊢[PRAAx] integerInputs D A d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] isIntCell (value D A P Q d) := by
  refine isIntCell_qprod _ _ _ ?_
  ipra_enter [hk] with [ha,hp,hq] using [subst_integerInputs,subst_diagramRowValid]
  exact isIntCell_congr (factor_at _ _ _ _ _).eqSymm (isIntCell_scalarDet
    (minor_integer (integerInputs_at ha hk) (diagram_row_at _ _ _ _ hp hk) (diagram_row_at _ _ _ _ hq hk)))

theorem matrix_integer (ha : Γ ⊢[PRAAx] integerInputs D A d)
    (hx : Γ ⊢[PRAAx] markedRowsValid D X d r) (hy : Γ ⊢[PRAAx] markedRowsValid D Y d s) :
    Γ ⊢[PRAAx] integerRect (matrix D A d X Y r s) r s := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [ha,hx,hy] using [subst_matrix,subst_integerInputs,subst_markedRowsValid]
  exact isIntCell_congr (matrix_at _ _ _ _ _ hi hj).eqSymm
    (value_integer ha (marked_rows_at _ _ _ _ _ hx hi) (marked_rows_at _ _ _ _ _ hy hj))

theorem increasing_marked (hd : Γ ⊢[PRAAx] fillingValid D d) :
    Γ ⊢[PRAAx] markedRowsValid D (increasingFillings D d) d (retainedFillingCount D d) := by
  unfold markedRowsValid
  ipra_enter [hi] with [hd] using [subst_fillingValid,subst_increasingFillings,
    subst_retainedFillingCount,subst_diagramRowValid,subst_entry]
  exact increasing_valid _ _ hd hi

theorem operator_integer (hd : Γ ⊢[PRAAx] fillingValid D d)
    (ha : Γ ⊢[PRAAx] integerInputs D A d) :
    Γ ⊢[PRAAx] integerCells (operator D A d) (retainedFillingCount D d) :=
  matrix_integer ha (increasing_marked hd) (increasing_marked hd)

theorem identityInputs_integer (D d : PTm n) :
    Γ ⊢[PRAAx] integerInputs D (identityInputs D d) d := by
  unfold integerInputs
  ipra_enter [hk] using [subst_integerCells,subst_identityInputs,subst_dimension,subst_entry]
  exact integerCells_congr (identityInputs_at _ hk).eqSymm (.eqRefl _) (integerCells_matId _)

theorem seedAt_integer (hd : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] diagramRowValid D P d) :
    Γ ⊢[PRAAx] integerRect (seedAt D d P) (retainedFillingCount D d) one := by
  refine matrix_integer (identityInputs_integer D d) (increasing_marked hd) ?_
  unfold markedRowsValid
  ipra_enter [hj] with [hp] using [subst_sequence,subst_diagramRowValid,subst_entry]
  have read : _ ⊢[PRAAx] entry (sequence (var 1) one (Syn.shift P)) (var 0) ≐ Syn.shift P :=
    sequence_decode (var 1) hj
  ipra_rw [read] using [subst_diagramRowValid]
  exact hp

theorem seed_integer (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] integerRect (seed D d) (retainedFillingCount D d) one :=
  seedAt_integer hd (initialFilling_valid fit)

#print axioms integerInputs_at
#print axioms minor_integer
#print axioms value_integer
#print axioms matrix_integer
#print axioms increasing_marked
#print axioms operator_integer
#print axioms identityInputs_integer
#print axioms seedAt_integer
#print axioms seed_integer

end LeanProofs.IPRA.Analysis.GaussianFillingAction
