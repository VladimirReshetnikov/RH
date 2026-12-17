import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCongruence
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose

/-! # Transposition on a table of filling minors

Transposing a matrix exchanges the two selections of each minor.
Multiplying the minor identities gives transposition on the whole
filling table. The input tables may use different codes for equal values. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual subst_scalarCellsEqual scalarRowEqual
  scalarDet scalar_det_congr)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianTranslatedNonconstant (recode_congr)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable subst_minorTable minor_at)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at decoded_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A B P Q d k m h i j : PTm n}

theorem minor_transpose (eq : Γ ⊢[PRAAx] scalarCellsEqual B (transpose A m m) m)
    (hp : Γ ⊢[PRAAx] selectionIn P h m) (hq : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] scalarDet (minorTable B P Q m h) h ≐ scalarDet (minorTable A Q P m h) h := by
  refine (minor_equal eq hp hq).eqTrans (Prf.eqTrans ?_ (scalar_det_transpose _ _))
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [hp,hq] using [subst_selectionIn,subst_minorTable,subst_transpose,
    subst_valueEqual,subst_cell]
  have r := selection_in_at hp hi
  have c := selection_in_at hq hj
  exact value_equal_of_code ((minor_at _ _ _ _ _ _ _ hi hj r).eqTrans
    ((recode_congr (transpose_lookup _ _ _ _ _ r c)).eqTrans
      ((minor_at _ _ _ _ _ _ _ hj hi c).eqSymm.eqTrans (transpose_lookup _ _ _ _ _ hi hj).eqSymm)))

def transposedInputs (D A B d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    let b := dimension (entry (Syn.shift D) (var 0))
    scalarCellsEqual (entry (Syn.shift B) (var 0)) (transpose (entry (Syn.shift A) (var 0)) b b) b)

ipra_subst transposedInputs [Syn.shift_subst,Syn.subst_shift,subst_scalarCellsEqual,
  subst_transpose,subst_entry,subst_dimension]

theorem transposed_at (h : Γ ⊢[PRAAx] transposedInputs D A B d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    let b := dimension (entry D k)
    Γ ⊢[PRAAx] scalarCellsEqual (entry B k) (transpose (entry A k) b b) b := by
  ipra_elim h at k with [hk] using [transposedInputs,subst_scalarCellsEqual,
    subst_transpose,subst_entry,subst_dimension]

theorem value_transpose (h : Γ ⊢[PRAAx] transposedInputs D A B d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] value D B P Q d ≐ value D A Q P d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,hp,hq] using [subst_transposedInputs,subst_diagramRowValid]
  have e := minor_transpose (transposed_at h hk)
    (diagram_row_at _ _ _ _ hp hk) (diagram_row_at _ _ _ _ hq hk)
  exact (factor_at _ _ _ _ _).eqTrans (e.eqTrans (factor_at _ _ _ _ _).eqSymm)

theorem operator_transpose (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] transposedInputs D A B d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (operator D B d) i j ≐ cell (operator D A d) j i :=
  (operator_at D B d hi hj).eqTrans ((value_transpose h (decoded_valid D d i hd)
    (decoded_valid D d j hd)).eqTrans (operator_at D A d hj hi).eqSymm)

#print axioms minor_transpose
#print axioms operator_transpose

end LeanProofs.IPRA.Analysis.GaussianFillingAction
