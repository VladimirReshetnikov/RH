import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantExpansion
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnSelection

/-!
# Ordered choices in the determinant of a rectangular product

The inner width `b` of the product is independent of the square output
size `m`. An ordered choice is a length-`m` base-`b` word. The determinant
is the sum over all such words of the determinant of the selected left
columns times the corresponding right column factors.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant

open_ipra
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianPolynomialDeterminantTerms (cell signPoint subst_signPoint)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums
  (productBody productData product_body_at scalarData scalarFields scalar_fields_at subst_scalarData subst_scalarFields scalarDot)
open GaussianScalarDeterminant
  (scalarDet subst_scalarDet rawProduct subst_rawProduct factorBody factorData subst_factorData factor_body_at
    signedBody signedTerm signed_body_at scalar_leibniz)
open GaussianScalarDeterminantExpansion
  (leftEntry rightEntry dotEntry left_entry_at right_entry_at dot_entry_at choice_product_split)
open GaussianRationalTupleExpansion
  (tupleBody tupleData subst_tupleData tupleSum choiceBody choiceData subst_choiceData
    choiceProduct subst_choiceProduct choice_body_at tuple_body_at)
open GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (row rowFirst rowBody rowSumBody row_entry row_sum_at columnFirst column columnBody column_entry columnSumBody column_sum_at)
local notation "wordDigit" => Foundations.RuntimePermutationWords.digit
local notation "retainedCount" => Foundations.RuntimePermutationWords.count

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiply an `m × b` table by a `b × m` table using the actual dot sums. -/
def rectangularProduct (A B b m : PTm n) : PTm n := table productBody m m (productData A B b)
ipra_subst rectangularProduct

theorem rectangular_product_lookup (A B b m r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (rectangularProduct A B b m) r j ≐ scalarDot A B b r j :=
  (table_lookup productBody m m (productData A B b) r j hr hj).eqTrans (product_body_at _ _ _ _ _)

/-- At column `j`, retain column `digit b u j` of the left table. -/
def selectedColumns (A b m u : PTm n) : PTm n :=
  table GaussianScalarColumnSelection.columnBody m m (GaussianScalarColumnSelection.data A b u)
ipra_subst selectedColumns

theorem selected_columns_lookup (A b m u r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (selectedColumns A b m u) r j ≐ cell A r (wordDigit b u j) := by
  let x := GaussianScalarColumnSelection.data A b u
  exact (show Γ ⊢[PRAAx] cell (selectedColumns A b m u) r j ≐
      cell (fstT x) r (wordDigit (fstT (sndT x)) (sndT (sndT x)) j) by
    simpa [x,selectedColumns,GaussianScalarColumnSelection.columnBody] using
      table_lookup GaussianScalarColumnSelection.columnBody m m x r j hr hj).eqTrans
    (GaussianScalarColumnSelection.cell_congr (fst_pair _ _) (.eqRefl _)
      (Foundations.RuntimeAdjacentPermutationSwap.digit_congr (snd_pair _ _).fstE
        (snd_pair _ _).sndE (.eqRefl _)))

/-- Product of the right entries at rows chosen independently for each column. -/
def rightProduct (B b m u : PTm n) : PTm n :=
  choiceProduct rightEntry b m u (scalarData zero B zero zero)
ipra_subst rightProduct

theorem right_product_factor_at (B b u j : PTm n) : Γ ⊢[PRAAx]
    inst2 (choiceBody rightEntry) j (choiceData b u (scalarData zero B zero zero)) ≐
      cell B (wordDigit b u j) j :=
  (choice_body_at _ _ _ _ _).eqTrans (right_entry_at _ _ _ _ _ _)

private theorem row_at (A B b m w j : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalFubini.row dotEntry j b (GaussianRationalMatrixFiniteSums.scalarData A B m w) ≐ GaussianRationalMatrixFiniteSums.scalarDot A B b (wordDigit m w j) j := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  simpa only [Syn.shift,GaussianRationalFubini.row,GaussianRationalMatrixFiniteSums.subst_scalarData,Foundations.RuntimePermutationWords.subst_digit,subst_pairT] using
    (GaussianRationalFubini.row_entry dotEntry (Syn.shift j) (var 0)
      (GaussianRationalMatrixFiniteSums.scalarData (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift w))).eqTrans
      ((dot_entry_at (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift w) (Syn.shift j) (var 0)).eqTrans
        (GaussianRationalMatrixFiniteSums.scalar_body_at (Syn.shift A) (Syn.shift B) (wordDigit (Syn.shift m) (Syn.shift w) (Syn.shift j))
          (Syn.shift j) (var 0)).eqSymm)

private theorem product_word_expansion (A B b m w : PTm n) : Γ ⊢[PRAAx]
    GaussianScalarDeterminant.rawProduct (rectangularProduct A B b m) m w ≐ GaussianRationalTupleExpansion.tupleSum dotEntry b m (GaussianRationalMatrixFiniteSums.scalarData A B m w) := by
  refine (GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ ?_).eqTrans
    (GaussianRationalTupleExpansion.expansion_total dotEntry b m _)
  ipra_enter [hj]
  let s : PTm n → PTm (n + 1) := Syn.shift
  simpa [s,Syn.shift,GaussianScalarDeterminant.subst_factorData,subst_rectangularProduct,GaussianRationalMatrixFiniteSums.subst_scalarData,subst_pairT] using
    (GaussianScalarDeterminant.factor_body_at (rectangularProduct (s A) (s B) (s b) (s m)) (s m) (s w) (var 0)).eqTrans
      ((rectangular_product_lookup (s A) (s B) (s b) (s m) (wordDigit (s m) (s w) (var 0)) (var 0)
        (Foundations.RuntimePermutationWords.digit_bound (s m) (s w) (var 0) hj) hj).eqTrans
        ((row_at (s A) (s B) (s b) (s m) (s w) (var 0)).eqSymm.eqTrans
          (GaussianRationalFubini.row_sum_at dotEntry (var 0) (s b) (GaussianRationalMatrixFiniteSums.scalarData (s A) (s B) (s m) (s w))).eqSymm))

/-- The retained-rank sign times the contribution of one arbitrary choice word. -/
private def signedChoiceEntry : PTm 3 :=
  let x := var 2
  let m := scalarFields x 2
  let b := scalarFields x 3
  let w := wordCode m (var 0)
  qmul (signPoint m w)
    (choiceProduct dotEntry b m (var 1)
      (scalarData (scalarFields x 0) (scalarFields x 1) m w))

private theorem signed_choice_at (A B b m t u : PTm n) : Γ ⊢[PRAAx]
    inst3 signedChoiceEntry t u (scalarData A B m b) ≐
      qmul (signPoint m (wordCode m t))
        (choiceProduct dotEntry b m u (scalarData A B m (wordCode m t))) := by
  let x := scalarData A B m b
  have hm : Γ ⊢[PRAAx] scalarFields x 2 ≐ m := scalar_fields_at A B m b 2
  have hb : Γ ⊢[PRAAx] scalarFields x 3 ≐ b := scalar_fields_at A B m b 3
  have hw : Γ ⊢[PRAAx] wordCode (scalarFields x 2) t ≐ wordCode m t := by
    simpa only [inst2,subst_wordCode,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (congrInst2 (wordCode (var 0) (var 1)) hm (Prf.eqRefl (Γ := Γ) t))
  simp only [signedChoiceEntry,inst3,GaussianRationalHorner.subst_qmul,subst_signPoint,
    subst_choiceProduct,subst_scalarData,subst_wordCode,subst_scalarFields,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  refine qmul_congr ?_ (GaussianRationalTupleExpansion.choice_product_congr _ hb hm (.eqRefl _) ?_)
  · simpa only [x,inst2,subst_signPoint,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (congrInst2 (signPoint (var 0) (var 1)) hm hw)
  · exact congrPairT (scalar_fields_at _ _ _ _ 0)
      (congrPairT (scalar_fields_at _ _ _ _ 1) (congrPairT hm hw))

private theorem signed_choice_row (A B b m t : PTm n) : Γ ⊢[PRAAx]
    row signedChoiceEntry t (pw b m) (scalarData A B m b) ≐ signedTerm (rectangularProduct A B b m) m t := by
  let w := wordCode m t
  let sign := signPoint m w
  let x := scalarData A B m w
  have h : Γ ⊢[PRAAx] termsEqual (rowBody signedChoiceEntry) (multiplyBody (tupleBody dotEntry))
      (pw b m) (pairT t (scalarData A B m b)) (pairT sign (tupleData b m x)) := by
    refine .allI (.impI ?_)
    let s : PTm n → PTm (n + 1) := Syn.shift
    let w' := wordCode (s m) (s t)
    let x' := scalarData (s A) (s B) (s m) w'
    let Δ := lt (var 0) (pw (s b) (s m)) :: Γ.map Fm.shift
    simpa only [Δ,s,w',x',w,sign,x,Syn.shift,subst_pairT,subst_scalarData,
      GaussianRationalTupleExpansion.subst_tupleData,subst_wordCode,subst_signPoint,subst_ap2] using
      (row_entry (Γ := Δ) signedChoiceEntry (s t) (var 0) (scalarData (s A) (s B) (s m) (s b))).eqTrans
        ((signed_choice_at (s A) (s B) (s b) (s m) (s t) (var 0)).eqTrans
          ((multiply_body_at (tupleBody dotEntry) (signPoint (s m) w') (var 0) (tupleData (s b) (s m) x')).eqTrans
            (qmul_congr (.eqRefl _) (tuple_body_at dotEntry (s b) (s m) x' (var 0)))).eqSymm)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ h).eqTrans
    ((sum_multiply (tupleBody dotEntry) sign (pw b m) (tupleData b m x)).eqTrans
      (qmul_congr (.eqRefl sign) (product_word_expansion A B b m w).eqSymm))

/-- Move the arbitrary-choice sum outside the original retained-rank sum. -/
private theorem determinant_choice_sum (A B b m : PTm n) : Γ ⊢[PRAAx]
    scalarDet (rectangularProduct A B b m) m ≐ columnFirst signedChoiceEntry (retainedCount m) (pw b m) (scalarData A B m b) := by
  have h : Γ ⊢[PRAAx] termsEqual signedBody (rowSumBody signedChoiceEntry)
      (retainedCount m) (pairT (rectangularProduct A B b m) m) (pairT (pw b m) (scalarData A B m b)) := by
    refine .allI (.impI ?_)
    let s : PTm n → PTm (n + 1) := Syn.shift
    let Δ := lt (var 0) (retainedCount (s m)) :: Γ.map Fm.shift
    simpa only [Δ,s,Syn.shift,subst_pairT,subst_rectangularProduct,subst_ap2,subst_scalarData,
      Foundations.RuntimePermutationWords.subst_count] using
      ((row_sum_at (Γ := Δ) signedChoiceEntry (var 0) (pw (s b) (s m)) (scalarData (s A) (s B) (s m) (s b))).eqTrans
        ((signed_choice_row (s A) (s B) (s b) (s m) (var 0)).eqTrans (signed_body_at _ _ _).eqSymm)).eqSymm
  exact (scalar_leibniz (rectangularProduct A B b m) m).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ h).eqTrans
      (GaussianRationalFubini.fubini signedChoiceEntry (retainedCount m) (pw b m) (scalarData A B m b)))

/-- The left factors read the selected columns of the original left matrix. -/
private theorem left_choice (A B b m w u : PTm n) : Γ ⊢[PRAAx]
    choiceProduct leftEntry b m u (scalarData A B m w) ≐ rawProduct (selectedColumns A b m u) m w := by
  apply GaussianRationalFiniteProduct.product_congr_bounded
  ipra_enter [hj]
  let s : PTm n → PTm (n + 1) := Syn.shift
  let j : PTm (n + 1) := var 0
  let Δ := lt j (s m) :: Γ.map Fm.shift
  simpa [Δ,j,s,Syn.shift,subst_choiceData,subst_scalarData,subst_factorData,subst_selectedColumns] using
    (choice_body_at (Γ := Δ) leftEntry (s b) (s u) (scalarData (s A) (s B) (s m) (s w)) j).eqTrans
      ((left_entry_at (Γ := Δ) (s A) (s B) (s m) (s w) j (wordDigit (s b) (s u) j)).eqTrans
        (((factor_body_at (Γ := Δ) (selectedColumns (s A) (s b) (s m) (s u)) (s m) (s w) j).eqTrans
          (selected_columns_lookup (Γ := Δ) (s A) (s b) (s m) (s u) (wordDigit (s m) (s w) j) j
            (Foundations.RuntimePermutationWords.digit_bound (s m) (s w) j hj) hj)).eqSymm))

private theorem right_choice (A B b m w u : PTm n) : Γ ⊢[PRAAx]
    choiceProduct rightEntry b m u (scalarData A B m w) ≐ rightProduct B b m u := by
  apply GaussianRationalFiniteProduct.product_congr_bounded
  refine .allI (.impI ?_)
  let s : PTm n → PTm (n + 1) := Syn.shift
  let j : PTm (n + 1) := var 0
  let Δ := lt j (s m) :: Γ.map Fm.shift
  simpa only [rightProduct,Δ,j,s,Syn.shift,subst_choiceData,subst_scalarData,
    ConciseIPRA.PTm.subst_zero] using
    (choice_body_at (Γ := Δ) rightEntry (s b) (s u) (scalarData (s A) (s B) (s m) (s w)) j).eqTrans
      ((right_entry_at (Γ := Δ) (s A) (s B) (s m) (s w) j (wordDigit (s b) (s u) j)).eqTrans
        (right_product_factor_at (Γ := Δ) (s B) (s b) (s u) j).eqSymm)

private theorem signed_choice_factor (A B b m t u : PTm n) : Γ ⊢[PRAAx]
    inst3 signedChoiceEntry t u (scalarData A B m b) ≐
      qmul (rightProduct B b m u) (signedTerm (selectedColumns A b m u) m t) := by
  let w := wordCode m t
  exact ((signed_choice_at A B b m t u).eqTrans
    (qmul_congr (.eqRefl (signPoint m w))
      ((choice_product_split b m u (scalarData A B m w)).eqTrans
        (qmul_congr (left_choice A B b m w u) (right_choice A B b m w u))))).eqTrans
    ((qmul_associative (signPoint m w) (rawProduct (selectedColumns A b m u) m w)
      (rightProduct B b m u)).eqSymm.eqTrans (qmul_commutative _ _))

private theorem choice_column (A B b m u : PTm n) : Γ ⊢[PRAAx]
    column signedChoiceEntry u (retainedCount m) (scalarData A B m b) ≐
      qmul (rightProduct B b m u) (scalarDet (selectedColumns A b m u) m) := by
  let N := retainedCount m
  let p := pairT (selectedColumns A b m u) m
  have terms : Γ ⊢[PRAAx] termsEqual (columnBody signedChoiceEntry) (multiplyBody signedBody)
      N (pairT u (scalarData A B m b)) (pairT (rightProduct B b m u) p) := by
    refine .allI (.impI ?_)
    let s : PTm n → PTm (n + 1) := Syn.shift
    let t : PTm (n + 1) := var 0
    let p' := pairT (selectedColumns (s A) (s b) (s m) (s u)) (s m)
    let Δ := lt t (retainedCount (s m)) :: Γ.map Fm.shift
    simpa only [Δ,p',t,s,N,p,Syn.shift,subst_pairT,subst_selectedColumns,subst_rightProduct,
      subst_scalarData,Foundations.RuntimePermutationWords.subst_count] using
      (column_entry (Γ := Δ) signedChoiceEntry t (s u) (scalarData (s A) (s B) (s m) (s b))).eqTrans
        ((signed_choice_factor (Γ := Δ) (s A) (s B) (s b) (s m) t (s u)).eqTrans
          ((multiply_body_at (Γ := Δ) signedBody (rightProduct (s B) (s b) (s m) (s u)) t p').eqTrans
            (qmul_congr (.eqRefl _) (signed_body_at (selectedColumns (s A) (s b) (s m) (s u)) (s m) t))).eqSymm)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
    ((sum_multiply signedBody (rightProduct B b m u) N p).eqTrans
      (qmul_congr (.eqRefl (rightProduct B b m u)) (scalar_leibniz (selectedColumns A b m u) m).eqSymm))

/-- Pack the common tables, square output size, and inner width. -/
def orderedData (A B b m : PTm n) : PTm n := scalarData A B m b
ipra_subst orderedData

/-- Contribution of a single ordered choice word before sorting. -/
def orderedBody : PTm 2 :=
  let x := var 1
  let m := scalarFields x 2
  let b := scalarFields x 3
  let u := var 0
  qmul (scalarDet (selectedColumns (scalarFields x 0) b m u) m)
    (rightProduct (scalarFields x 1) b m u)

def orderedSum (A B b m : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum orderedBody (pw b m) (orderedData A B b m)
ipra_subst orderedSum

theorem ordered_body_at (A B b m u : PTm n) : Γ ⊢[PRAAx]
    inst2 orderedBody u (orderedData A B b m) ≐
      qmul (scalarDet (selectedColumns A b m u) m) (rightProduct B b m u) := by
  let body : PTm 5 := qmul (scalarDet (selectedColumns (var 0) (var 3) (var 2) (var 4)) (var 2))
    (rightProduct (var 1) (var 3) (var 2) (var 4))
  ipra_congr body with [scalar_fields_at (Γ := Γ) A B m b 0, scalar_fields_at A B m b 1,
    scalar_fields_at A B m b 2, scalar_fields_at A B m b 3, Prf.eqRefl u]
    using [orderedBody,orderedData,body,inst2]

/-- The actual determinant of the product equals the sum over all ordered choices. -/
theorem determinant_ordered_sum (A B b m : PTm n) : Γ ⊢[PRAAx]
    scalarDet (rectangularProduct A B b m) m ≐ orderedSum A B b m := by
  refine (determinant_choice_sum A B b m).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  refine .allI (.impI ?_)
  let s : PTm n → PTm (n + 1) := Syn.shift
  let Δ := lt (var 0) (pw (s b) (s m)) :: Γ.map Fm.shift
  simpa only [Δ,s,Syn.shift,subst_pairT,subst_ap2,Foundations.RuntimePermutationWords.subst_count,subst_scalarData,subst_orderedData] using
    (column_sum_at (Γ := Δ) signedChoiceEntry (var 0) (retainedCount (s m)) (scalarData (s A) (s B) (s m) (s b))).eqTrans
      ((choice_column (s A) (s B) (s b) (s m) (var 0)).eqTrans
        ((qmul_commutative _ _).eqTrans (ordered_body_at (s A) (s B) (s b) (s m) (var 0)).eqSymm))

/-- The generic numerical producer for the full ordered sum. -/
def orderedSumF : PR 4 := PTm.toPR (orderedSum (var 0) (var 1) (var 2) (var 3))
def run (A B b m : PTm n) : PTm n := app orderedSumF ![A,B,b,m]
ipra_subst run

theorem program_at (A B b m : PTm n) : Γ ⊢[PRAAx] run A B b m ≐ orderedSum A B b m := by
  simpa [run,orderedSumF] using toPR_eq (Γ := Γ) (orderedSum (var 0) (var 1) (var 2) (var 3)) ![A,B,b,m]

theorem determinant_ordered_sum_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (scalarDet (rectangularProduct (var 0) (var 1) (var 2) (var 3)) (var 3) ≐
      run (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 ((determinant_ordered_sum _ _ _ _).eqTrans (program_at _ _ _ _).eqSymm)

end LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
