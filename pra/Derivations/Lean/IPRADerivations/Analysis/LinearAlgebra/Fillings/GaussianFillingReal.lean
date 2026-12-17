import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealPivotRows
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantConjugation

/-! # Real matrices acting on fillings

Each selected minor of a matrix fixed by conjugation is fixed too.
Applying this separately at each column gives the same property for
the product, including rectangular lists of valid selections. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalConjugation (point subst_point point_canonical point_congr)
open GaussianRationalConjugationFiniteOperations (point_product point_body_at)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalFiniteProduct (product_congr_bounded product_canonical)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantConjugation (conjugateCells determinant_conjugate)
open TerminalRealPivotRows (realMatrix subst_realMatrix real_matrix_at)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selectionIn subst_selectionIn
  selection_in_at)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at)
open private realRow from IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealPivotRows
open private conjugateRow from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantConjugation

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realInputs (D A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    realMatrix (entry (Syn.shift A) (var 0)) (dimension (entry (Syn.shift D) (var 0)))
      (dimension (entry (Syn.shift D) (var 0))))

ipra_subst realInputs [Syn.shift_subst,Syn.subst_shift,subst_realMatrix,subst_entry,subst_dimension]

theorem real_input_at {D A d k : PTm n} (h : Γ ⊢[PRAAx] realInputs D A d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    let b := dimension (entry D k)
    Γ ⊢[PRAAx] realMatrix (entry A k) b b := by
  ipra_elim h at k with [hk] using [realInputs,subst_realMatrix,subst_entry,subst_dimension]

theorem minor_real (A P Q b m : PTm n) (ha : Γ ⊢[PRAAx] realMatrix A b b)
    (hp : Γ ⊢[PRAAx] selectionIn P m b) (hq : Γ ⊢[PRAAx] selectionIn Q m b) :
    let z := scalarDet (minorTable A P Q b m) m
    Γ ⊢[PRAAx] point z ≐ z := by
  refine determinant_conjugate _ _ _ ?_
  unfold conjugateCells conjugateRow
  ipra_enter [hi,hj] with [ha,hp,hq] using [subst_cell,subst_point,subst_minorTable,
    subst_realMatrix,subst_selectionIn]
  have i := selection_in_at hp hi
  have j := selection_in_at hq hj
  have fixed := real_matrix_at _ _ _ _ _ ha i j
  have e := (minor_at _ _ _ _ _ _ _ hi hj i).eqTrans
    (recode_eq _ (canonical_congr fixed.eqSymm (point_canonical _)))
  exact e.eqTrans (fixed.eqSymm.eqTrans (point_congr e).eqSymm)

theorem factor_real (D A P Q d : PTm n) {k : PTm n} (ha : Γ ⊢[PRAAx] realInputs D A d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] point (factor D A P Q k) ≐ factor D A P Q k :=
  minor_real _ _ _ _ _ (real_input_at ha hk)
    (diagram_row_at _ _ _ _ hp hk) (diagram_row_at _ _ _ _ hq hk)

theorem value_real (D A P Q d : PTm n) (ha : Γ ⊢[PRAAx] realInputs D A d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] point (value D A P Q d) ≐ value D A P Q d := by
  refine (point_product _ _ _).eqTrans (product_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hk] with [ha,hp,hq] using [subst_realInputs,subst_diagramRowValid,subst_pairT]
  rw [point_body_at]
  exact (point_congr (factor_at _ _ _ _ _)).eqTrans ((factor_real _ _ _ _ _ ha hp hq hk).eqTrans
    (factor_at _ _ _ _ _).eqSymm)

theorem value_canonical (D A P Q d : PTm n) : Γ ⊢[PRAAx] canonical (value D A P Q d) :=
  product_canonical _ _ _

theorem matrix_cell_real (D A d X Y : PTm n) {r s i j : PTm n} (ha : Γ ⊢[PRAAx] realInputs D A d)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hp : Γ ⊢[PRAAx] diagramRowValid D (entry X i) d)
    (hq : Γ ⊢[PRAAx] diagramRowValid D (entry Y j) d) :
    let z := cell (matrix D A d X Y r s) i j
    Γ ⊢[PRAAx] point z ≐ z :=
  let e := matrix_at D A d X Y hi hj
  (point_congr e).eqTrans ((value_real _ _ _ _ _ ha hp hq).eqTrans e.eqSymm)

theorem operator_cell_canonical (D A d : PTm n) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] canonical (cell (operator D A d) i j) :=
  canonical_congr (operator_at D A d hi hj) (value_canonical _ _ _ _ _)

theorem operator_cell_real (D A d : PTm n) {i j : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (ha : Γ ⊢[PRAAx] realInputs D A d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    let z := cell (operator D A d) i j
    Γ ⊢[PRAAx] point z ≐ z :=
  matrix_cell_real D A d _ _ ha hi hj (increasing_valid _ _ hd hi) (increasing_valid _ _ hd hj)

theorem operator_real (D A d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (ha : Γ ⊢[PRAAx] realInputs D A d) :
    Γ ⊢[PRAAx] realMatrix (operator D A d) (retainedFillingCount D d) (retainedFillingCount D d) := by
  unfold realMatrix realRow
  ipra_enter [hi,hj] with [hd,ha] using [subst_cell,subst_point,subst_realInputs,subst_operator,
    subst_fillingValid,subst_retainedFillingCount]
  exact operator_cell_real _ _ _ hd ha hi hj

#print axioms value_real
#print axioms operator_cell_canonical
#print axioms operator_real

end LeanProofs.IPRA.Analysis.GaussianFillingAction
