import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelRange

/-! # Evaluating all retained fillings at a family of matrices

The same list of coordinate values evaluates every polynomial row.
The resulting column is the vector of minors on the original diagram,
with each input matrix repeated on its assigned columns. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode_congr)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row)
open TerminalFillingDiagramRows (decoded_valid same_shape_at increasingFillings diagramPolynomials)
open TerminalFillingProductAction (dimension subst_dimension fillingValid sameColumnShape
  subst_sameColumnShape retainedFillingCount subst_retainedFillingCount subst_fillingValid retained_count_of_shape)
open TerminalNullFrame.MinorSubst (fillingValue minor_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M y i j : PTm n} {g : PTm 2}

theorem value_of_shape (A P Q : PTm n) (h : Γ ⊢[PRAAx] sameColumnShape D E d) :
    Γ ⊢[PRAAx] value D A P Q d ≐ value E A P Q d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h] using [subst_sameColumnShape]
  have s := same_shape_at _ _ _ _ h hk
  refine (factor_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (factor_at _ _ _ _ _).eqSymm)
  exact minor_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) s.andE₁ s.andE₂

theorem labelled_operator (g : PTm 2) (E M y A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (operator (labelled g D E d M y) A d) i j ≐ cell (operator D A d) i j := by
  have len := (labelled_count (Γ := Γ) g D E d M y).eqSymm
  have ki := lt_congr (.eqRefl _) len hi
  have kj := lt_congr (.eqRefl _) len hj
  refine (operator_at (labelled g D E d M y) A d ki kj).eqTrans (Prf.eqTrans ?_ (operator_at D A d hi hj).eqSymm)
  ipra_rw [labelled_decoded ki,labelled_decoded kj] using [subst_value]
  exact value_of_shape _ _ _ (labelled_shape g D E d M y)

theorem shape_vector_at (A : PTm n) (hs : Γ ⊢[PRAAx] sameColumnShape D E d)
    (hc : Γ ⊢[PRAAx] columns D d ≐ columns E d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (vector D A d) i zero ≐ cell (vector E A d) i zero := by
  have kept := lt_congr (.eqRefl _) (retained_count_of_shape D E d hs) hi
  refine ipra_chain [vector_at D A d hi,?_,← vector_at E A d kept]
  ipra_rw [shape_decoded hs hi,hc] using [subst_value]
  exact value_of_shape _ _ _ hs

theorem shape_vector {A B : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hs : Γ ⊢[PRAAx] sameColumnShape D E d) (hc : Γ ⊢[PRAAx] columns D d ≐ columns E d)
    (h : Γ ⊢[PRAAx] sameValues D A B d) :
    Γ ⊢[PRAAx] same (vector D A d) (vector E B d) (retainedFillingCount D d) one := by
  unfold same row
  ipra_enter [hi,hj] with [hd,hs,hc,h] using [subst_fillingValid,subst_sameColumnShape,
    subst_columns,subst_sameValues,subst_vector,subst_retainedFillingCount,subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact ipra_chain [vector_at _ _ _ hi,value_equal h (decoded_valid _ _ _ hd) (columns_valid _ _ hd),
    ← vector_at _ _ _ hi,shape_vector_at _ hs hc hi]

theorem labelled_vector (g : PTm 2) (E M y A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (vector (labelled g D E d M y) A d) i zero ≐ cell (vector D A d) i zero :=
  shape_vector_at A (labelled_shape g D E d M y) (labelled_columns g D E d M y)
    (lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm hi)

private theorem matched (W : PTm n) {k : PTm n}
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] cell (entry (matrices (labelled g D E d M y) (labelValues E W M) d) k) i j ≐
      cell (entry (byGroup g W d y) k) i j :=
  (labelled_evaluation_at W c h hk hi hj).eqTrans
    (entry_congr (entry_congr (byGroup_at g W y hk).eqSymm (.eqRefl i)) (.eqRefl j))

theorem labelled_same (W : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] sameValues D (matrices (labelled g D E d M y) (labelValues E W M) d)
      (byGroup g W d y) d := by
  unfold sameValues scalarCellsEqual scalarRowEqual
  ipra_enter [hk,hi,hj] with [c,h] using [subst_covers,subst_assignedDimensions,subst_labelled,
    subst_labelValues,subst_byGroup,subst_matrices,subst_entry,subst_dimension,subst_valueEqual,subst_cell]
  exact equal_values_of_recode_equal _ _ (recode_congr (matched _ c h hk hi hj))

theorem labelled_samples (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (samples (labelled g D E d M y) (labelValues E W M) d) i zero ≐
      cell (vector D (byGroup g W d y) d) i zero := by
  let B := matrices (labelled g D E d M y) (labelValues E W M) d
  refine (labelled_vector g E M y B hi).eqTrans ?_
  exact (vector_at D B d hi).eqTrans ((value_equal (labelled_same W c h)
    (decoded_valid D d i hd) (columns_valid D d hd)).eqTrans (vector_at D (byGroup g W d y) d hi).eqSymm)

theorem labelled_value (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let L := labelled g D E d M y
    let F := diagramPolynomials L (increasingFillings L d) d (retainedFillingCount L d)
    Γ ⊢[PRAAx] fillingValue (labelValues E W M) (entry F i) d ≐ cell (vector D (byGroup g W d y) d) i zero := by
  intro L F
  have kept := lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm hi
  exact (samples_at L (labelValues E W M) d (labelled_valid g E M y hd) kept).eqSymm.eqTrans (labelled_samples W hd c h hi)

#print axioms value_of_shape
#print axioms labelled_operator
#print axioms shape_vector_at
#print axioms shape_vector
#print axioms labelled_vector
#print axioms labelled_same
#print axioms labelled_samples
#print axioms labelled_value

end LeanProofs.IPRA.Analysis.GaussianFillingAction
