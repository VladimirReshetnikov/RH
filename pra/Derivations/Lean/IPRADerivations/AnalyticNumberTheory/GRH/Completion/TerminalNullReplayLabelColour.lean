import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelFull

/-! With a single colour, each column of the computed cell uses the entire row word
and the canonical pairing of the input index with the direction index. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open SourceCoefficientReductionCellDiagram (prefixWord subst_prefixWord prefix_word_at labelMatrix
  subst_labelMatrix label_matrix_at)
open SourceCoefficientReductionFibre (fibreRows subst_fibreRows fibreSize subst_fibreSize
  fibre_size_succ_of_colour fibre_size_zero)
open TerminalSourceFamilyTable (rowColours subst_rowColours columnColours subst_columnColours)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameColour (S m j : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  entry (rowColours (Syn.shift S)) (var 0) ≐ entry (columnColours (Syn.shift S)) (Syn.shift j))
ipra_subst sameColour [Syn.subst_shift,Syn.shift_subst]

theorem full_size (S m j : PTm n) (h : Γ ⊢[PRAAx] sameColour S m j) :
    Γ ⊢[PRAAx] fibreSize S m j ≐ m := by
  ipra_induct_upto m using [subst_fibreSize]
  · exact fibre_size_zero _ _
  · ipra_step [ih,hr] with [h] using [subst_fibreSize,subst_sameColour]
    refine (fibre_size_succ_of_colour _ _ _ ?_).eqTrans (congrSucc ih)
    ipra_elim h at (var 0) with [hr] using [sameColour,subst_entry]

theorem full_word (S m j : PTm n) (h : Γ ⊢[PRAAx] sameColour S m j) :
    Γ ⊢[PRAAx] fibreRows S m j ≐ prefixWord m := by
  have full := full_size S m j h
  have e : Γ ⊢[PRAAx] prefixWord (fibreSize S m j) ≐ prefixWord m := by
    ipra_congr (prefixWord (var 0) : PTm 1) with [full] using [subst_prefixWord]
  refine Prf.eqTrans ?_ e
  refine packed_vectors_eq_of_entries (fibreSize S m j) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hr] with [full] using [subst_fibreRows,subst_prefixWord,subst_fibreSize]
  exact (full_row _ _ _ _ (le_congr (.eqRefl _) full.eqSymm (le_refl _)) hr).eqTrans
    (prefix_word_at _ _ hr).eqSymm

def labels (m : PTm n) := labelMatrix (prefixWord m) m
ipra_subst labels

theorem labels_at (m r k : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (labels m) r k ≐ pairT r k :=
  (label_matrix_at _ _ _ _ hr hk).eqTrans (congrPairT (prefix_word_at _ r hr) (.eqRefl _))

theorem column_labels (S m j : PTm n) (h : Γ ⊢[PRAAx] sameColour S m j) :
    Γ ⊢[PRAAx] labelMatrix (fibreRows S m j) (fibreSize S m j) ≐ labels m := by
  unfold labels
  ipra_congr (labelMatrix (var 0) (var 1) : PTm 2) with [full_word S m j h,full_size S m j h]
    using [subst_labelMatrix]

#print axioms full_size
#print axioms full_word
#print axioms labels_at
#print axioms column_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
