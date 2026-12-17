import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMatrix

/-! Equality of the original entries as Gaussian rational values
gives literal equality of the resulting products of minors. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalValueEquality (subst_valueEqual equal_values_of_recode_equal recode_equal_of_equal_values)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianScalarDeterminant (scalarCellsEqual subst_scalarCellsEqual scalarRowEqual scalar_cell_at
  scalarDet scalar_det_congr)
open GaussianRationalFiniteProduct (product_congr_bounded)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable subst_minorTable minor_at)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at decoded_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_equal {A B P Q m h : PTm n} (eq : Γ ⊢[PRAAx] scalarCellsEqual A B m)
    (hp : Γ ⊢[PRAAx] selectionIn P h m) (hq : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] scalarDet (minorTable A P Q m h) h ≐ scalarDet (minorTable B P Q m h) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [eq,hp,hq] using [subst_scalarCellsEqual,subst_selectionIn,
    subst_minorTable,subst_valueEqual,subst_cell]
  ipra_scope [i,j] sh Δ shifting [A,B,P,Q,m,h]
  have a := selection_in_at hp hi
  have e := scalar_cell_at _ _ _ _ _ eq a (selection_in_at hq hj)
  exact equal_values_of_recode_equal _ _ (recode_congr
    ((minor_at A' P' Q' m' h' i j hi hj a).eqTrans
      ((recode_equal_of_equal_values _ _ e).eqTrans (minor_at B' P' Q' m' h' i j hi hj a).eqSymm)))

def sameValues (D A B d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    scalarCellsEqual (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0))
      (dimension (entry (Syn.shift D) (var 0))))

ipra_subst sameValues [Syn.shift_subst,Syn.subst_shift,subst_scalarCellsEqual,subst_entry,subst_dimension]

theorem same_at {D A B d k : PTm n} (h : Γ ⊢[PRAAx] sameValues D A B d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] scalarCellsEqual (entry A k) (entry B k) (dimension (entry D k)) := by
  ipra_elim h at k with [hk] using [sameValues,subst_scalarCellsEqual,subst_entry,subst_dimension]

theorem value_equal {D A B P Q d : PTm n} (h : Γ ⊢[PRAAx] sameValues D A B d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] value D A P Q d ≐ value D B P Q d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,hp,hq] using [subst_sameValues,subst_diagramRowValid]
  have e := minor_equal (same_at h hk) (diagram_row_at _ _ _ _ hp hk) (diagram_row_at _ _ _ _ hq hk)
  exact (factor_at _ _ _ _ _).eqTrans (e.eqTrans (factor_at _ _ _ _ _).eqSymm)

theorem operator_equal {D A B d i j : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] sameValues D A B d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (operator D A d) i j ≐ cell (operator D B d) i j :=
  (operator_at D A d hi hj).eqTrans ((value_equal h (decoded_valid D d i hd) (decoded_valid D d j hd)).eqTrans
    (operator_at D B d hi hj).eqSymm)

#print axioms value_equal
#print axioms operator_equal

end LeanProofs.IPRA.Analysis.GaussianFillingAction
