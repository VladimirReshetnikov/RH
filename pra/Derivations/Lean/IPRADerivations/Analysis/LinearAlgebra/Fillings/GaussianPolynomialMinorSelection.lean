import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMinorAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPolynomialMatrixColumn
import IPRADerivations.Analysis.Polynomials.Determinants.Coefficients.GaussianIntegralDeterminant

/-! # Selected minors of polynomial matrices

Select the polynomial buffers themselves before computing the determinant.
Only after evaluation do the scalar minor's recoded entries appear. The
row and column selectors need only lie in range. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialFilling

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminant (determinant subst_determinant determinant_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell tableShape rowCells)
open GaussianPolynomialMatrixColumn (integralTable subst_integralTable integralTable_at)
open GaussianRationalFiberVandermonde (table subst_table table_length table_row_length)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianScalarDeterminant (determinant_evaluation_specialization scalarDet scalar_det_congr
  scalarCellsEqual scalarRowEqual evaluated_lookup subst_evaluatedTable)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable
  subst_minorTable minor_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y A P Q m h L z i j : PTm n}

def sampleRow (Y A m z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    evaluate (cell (Syn.shift Y) (Syn.shift i) (var 0)) (Syn.shift z) ≐
      cell (Syn.shift A) (Syn.shift i) (var 0))

def samples (Y A m z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    sampleRow (Syn.shift Y) (Syn.shift A) (Syn.shift m) (Syn.shift z) (var 0))

ipra_subst sampleRow [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_evaluate]
ipra_subst samples [Syn.subst_shift,Syn.shift_subst,subst_sampleRow]

theorem samples_at (values : Γ ⊢[PRAAx] samples Y A m z)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] evaluate (cell Y i j) z ≐ cell A i j := by
  ipra_elim values at i with [hi] using [samples,subst_sampleRow]
    at j with [hj] using [sampleRow,subst_cell,subst_evaluate]

private def selectedBody : PTm 3 :=
  cell (fstT (var 2)) (entry (fstT (sndT (var 2))) (var 0)) (entry (sndT (sndT (var 2))) (var 1))

def selectedTable (Y P Q h : PTm n) := table selectedBody h h (pairT Y (pairT P Q))

def minor (Y P Q h L : PTm n) := determinant (selectedTable Y P Q h) h L

ipra_subst selectedTable [subst_table]
ipra_subst minor [subst_determinant,subst_selectedTable]

theorem selected_at (Y P Q : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (selectedTable Y P Q h) i j ≐ cell Y (entry P i) (entry Q j) := by
  ipra_table hi hj [selectedBody,subst_cell,subst_entry]

theorem selected_data (data : Γ ⊢[PRAAx] integralTable Y m m L)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] (length (cell (selectedTable Y P Q h) i j) ≐ succ L) ⋏
      prefixIntegral (cell (selectedTable Y P Q h) i j) L := by
  ipra_rw [selected_at Y P Q hi hj] using [subst_length,subst_prefixIntegral]
  exact integralTable_at data (selection_in_at p hi) (selection_in_at q hj)

theorem selected_shape (data : Γ ⊢[PRAAx] integralTable Y m m L)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] tableShape (selectedTable Y P Q h) h L := by
  unfold tableShape rowCells
  refine .andI (table_length _ _ _ _) (.andI ?_ ?_)
  · ipra_enter [hi] using [subst_selectedTable,subst_entry,subst_length]
    exact table_row_length _ _ _ _ _ hi
  · ipra_enter [hi,hj] with [data,p,q] using [subst_integralTable,subst_selectionIn,
      subst_length,subst_selectedTable,subst_cell]
    exact (selected_data data p q hi hj).andE₁

theorem minor_length (Y P Q h L : PTm n) :
    Γ ⊢[PRAAx] length (minor Y P Q h L) ≐ succ (h*L) :=
  determinant_length _ _ _

theorem minor_integral (data : Γ ⊢[PRAAx] integralTable Y m m L)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] prefixIntegral (minor Y P Q h L) (h*L) := by
  apply GaussianIntegralDeterminant.determinant_prefix_integral
  unfold GaussianIntegralDeterminant.integralTable GaussianIntegralDeterminant.integralRow
  ipra_enter [hi,hj] with [data,p,q] using [subst_integralTable,subst_selectionIn,
    subst_selectedTable,subst_prefixIntegral,subst_cell]
  exact (selected_data data p q hi hj).andE₂

theorem minor_value (data : Γ ⊢[PRAAx] integralTable Y m m L)
    (values : Γ ⊢[PRAAx] samples Y A m z)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] evaluate (minor Y P Q h L) z ≐ scalarDet (minorTable A P Q m h) h := by
  refine (determinant_evaluation_specialization _ _ _ _ (selected_shape data p q)).eqTrans
    (scalar_det_congr _ _ _ ?_)
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [values,p,q] using [subst_samples,subst_selectionIn,subst_valueEqual,
    subst_cell,subst_evaluatedTable,subst_selectedTable,subst_minorTable]
  have a := selection_in_at p hi
  have e := samples_at values a (selection_in_at q hj)
  refine equal_values_of_recode_equal _ _ ?_
  exact ipra_chain [recode_congr (ipra_chain [evaluated_lookup _ _ _ _ _ hi hj,
    evaluate_congr (selected_at _ _ _ hi hj) (.eqRefl _),e]),
    ← recode_eq _ (recode_canonical _),← recode_congr (minor_at _ _ _ _ _ _ _ hi hj a)]

#print axioms subst_sampleRow
#print axioms subst_samples
#print axioms samples_at
#print axioms subst_selectedTable
#print axioms subst_minor
#print axioms selected_at
#print axioms selected_data
#print axioms selected_shape
#print axioms minor_length
#print axioms minor_integral
#print axioms minor_value

end LeanProofs.IPRA.Analysis.GaussianPolynomialFilling
