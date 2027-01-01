import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadial
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingUpdate
import IPRADerivations.Foundations.SequenceEntries

/-! # Independent variables for a family of square matrices

Each group owns a separate block of variables in column-major order.
All diagram columns assigned to that group share its matrix. Replacing
the variables preserves the original shape and column selections. A
single assignment can recover any family of Gaussian rational matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingDiagramFactors (decoded_column_of_shape)
open TerminalFillingDiagramRows (decodedFilling decoded_filling_at subst_decodedFilling same_shape_at)
open TerminalFillingProductAction (dimension subst_dimension sameColumnShape subst_sameColumnShape fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M y k i j p : PTm n} {g : PTm 2}

def coordinateLabels (g : PTm 2) (E d M y : PTm n) :=
  byGroup g (coordinateMatrices (var 0) E M zero) d y

def labelled (g : PTm 2) (D E d M y : PTm n) :=
  records D (coordinateLabels g E d M y) zero (columns D d) (columns D d) d

def labelValues (E W M : PTm n) :=
  sequence coordinates (coordinateCount E M) (coordinateData E W M)

ipra_subst [coordinateLabels,labelled,labelValues]

theorem labelled_shape (g : PTm 2) (D E d M y : PTm n) :
    Γ ⊢[PRAAx] sameColumnShape (labelled g D E d M y) D d :=
  shape _ _ _ _ _ _

theorem labelled_valid (g : PTm 2) (E M y : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    Γ ⊢[PRAAx] fillingValid (labelled g D E d M y) d :=
  valid _ _ _ _ _ (columns_valid D d hd) (columns_valid D d hd)

theorem labelled_count (g : PTm 2) (D E d M y : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount (labelled g D E d M y) d ≐ retainedFillingCount D d :=
  count _ _ _ _ _ _

theorem labelled_columns (g : PTm 2) (D E d M y : PTm n) :
    Γ ⊢[PRAAx] columns (labelled g D E d M y) d ≐ columns D d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] using [subst_columns,subst_labelled,subst_entry]
  ipra_scope k sh Δ shifting [D,E,d,M,y]
  exact (columns_at _ _ _ hk).eqTrans (field_at D' (coordinateLabels g E' d' M' y')
    zero (columns D' d') (columns D' d') 3 hk)

theorem shape_decoded (hs : Γ ⊢[PRAAx] sameColumnShape D E d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] decodedFilling D d i ≐ decodedFilling E d i := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [hs,hi] using [subst_sameColumnShape,subst_decodedFilling,
    subst_entry,subst_retainedFillingCount]
  exact (decoded_filling_at _ _ _ _ hk).eqTrans (decoded_column_of_shape _ _ _ _ _ hs hi hk)

theorem labelled_decoded (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount (labelled g D E d M y) d)) :
    Γ ⊢[PRAAx] decodedFilling (labelled g D E d M y) d i ≐ decodedFilling D d i :=
  shape_decoded (labelled_shape g _ _ _ _ _) hi

theorem coordinateLabels_at (E : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i (dimension (entry E (inst2 g k y))))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry E (inst2 g k y)))) :
    Γ ⊢[PRAAx] cell (entry (coordinateLabels g E d M y) k) i j ≐ coordinateIndex E (inst2 g k y) i j := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  unfold coordinateLabels
  ipra_rw [byGroup_at _ _ _ hk] using [subst_cell]
  simpa only [inst2,Syn.subst_var,Matrix.cons_val_zero] using
    read_coordinate (matrices_read (var 0) E M zero) hp hi hj

theorem labelled_at (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] cell (scalarFields (fstT (entry (labelled g D E d M y) k)) 0) i j ≐
      coordinateIndex E (inst2 g k y) i j := by
  have m := assigned_dimension_at h hk
  have a : Γ ⊢[PRAAx] scalarFields (fstT (entry (labelled g D E d M y) k)) 0 ≐
      entry (coordinateLabels g E d M y) k :=
    field_at D (coordinateLabels g E d M y) zero (columns D d) (columns D d) 0 hk
  ipra_rw [a] using [subst_cell]
  exact coordinateLabels_at E c hk (lt_congr (.eqRefl _) m hi) (lt_congr (.eqRefl _) m hj)

theorem labelValues_at (W : PTm n) (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry E p))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry E p))) :
    Γ ⊢[PRAAx] entry (labelValues E W M) (coordinateIndex E p i j) ≐ cell (entry W p) i j :=
  (sequence_decode coordinates (coordinateIndex_lt hp hi hj)).eqTrans
    ((coordinates_at E W M _).eqTrans (coordinate_at W hp hi hj))

theorem labelled_evaluation_at (W : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] cell (entry (matrices (labelled g D E d M y) (labelValues E W M) d) k) i j ≐
      cell (entry W (inst2 g k y)) i j := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have m := assigned_dimension_at h hk
  have a := (same_shape_at _ _ _ _ (labelled_shape g D E d M y) hk).andE₁
  refine (label_at _ _ _ _ _ _ hk (lt_congr (.eqRefl _) a.eqSymm hi)
    (lt_congr (.eqRefl _) a.eqSymm hj)).eqTrans ?_
  exact (entry_congr (.eqRefl _) (labelled_at c h hk hi hj)).eqTrans
    (labelValues_at W hp (lt_congr (.eqRefl _) m hi) (lt_congr (.eqRefl _) m hj))

#print axioms subst_coordinateLabels
#print axioms subst_labelled
#print axioms subst_labelValues
#print axioms labelled_shape
#print axioms labelled_valid
#print axioms labelled_count
#print axioms labelled_columns
#print axioms shape_decoded
#print axioms labelled_decoded
#print axioms coordinateLabels_at
#print axioms labelled_at
#print axioms labelValues_at
#print axioms labelled_evaluation_at

end LeanProofs.IPRA.Analysis.GaussianFillingAction
