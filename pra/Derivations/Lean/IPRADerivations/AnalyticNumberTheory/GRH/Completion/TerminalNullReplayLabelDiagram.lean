import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelColour

/-! A single label matrix and the target heights realize the packed prefix diagram
of the canonical single-colour source table. -/

set_option autoImplicit false
set_option maxHeartbeats 555000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open TerminalFillingProductAction (columnData subst_columnData)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram cell_diagram_at
  cellColumn prefixWord subst_prefixWord)
open TerminalSourceFamilyTable (columns subst_columns)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight)
open MinorSite (prefixDiagram subst_prefixDiagram prefixColumn prefix_at)
open MinorSource (repeatSite subst_repeatSite repeat_belongs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def singleColour (S m c V : PTm n) := Fm.all (lt (var 0) (columns (Syn.shift S)) ⟶
  sameColour (Syn.shift S) (Syn.shift m) (var 0) ⋏
    tableRowHeight (Syn.shift S) (Syn.shift c) (var 0) ≐ sndT (entry (Syn.shift V) (var 0)))
ipra_subst singleColour [Syn.subst_shift,Syn.shift_subst]

theorem prefix_column (S m c V E s j : PTm n)
    (colour : Γ ⊢[PRAAx] sameColour S m j)
    (h : Γ ⊢[PRAAx] tableRowHeight S c j ≐ sndT (entry V j))
    (e : Γ ⊢[PRAAx] entry E s ≐ labels m) :
    Γ ⊢[PRAAx] cellColumn S m c j ≐ prefixColumn E m s (entry V j) := by
  unfold cellColumn prefixColumn
  change Γ ⊢[PRAAx] _ ≐ TerminalFillingProductAction.columnData (entry E s) zero (prefixWord (sndT (entry V j)))
    (prefixWord (sndT (entry V j))) m (sndT (entry V j))
  ipra_congr (TerminalFillingProductAction.columnData (var 0) zero (prefixWord (var 1)) (prefixWord (var 1)) (var 2)
    (var 1) : PTm 3) with [(column_labels S m j colour).eqTrans e.eqSymm,h,full_size S m j colour]
    using [TerminalFillingProductAction.subst_columnData,subst_prefixWord]

private theorem single_at (S m c V j : PTm n) (ok : Γ ⊢[PRAAx] singleColour S m c V)
    (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] sameColour S m j ⋏ tableRowHeight S c j ≐ sndT (entry V j) := by
  ipra_elim ok at j with [hj] using [singleColour,subst_sameColour,subst_tableRowHeight]

private theorem repeated_at (s m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (repeatSite s m) j ≐ s := by
  ipra_elim (repeat_belongs s m) at j with [hj] using [MinorSource.belongs,subst_entry]

theorem cell_prefix (S m c V E s : PTm n)
    (ok : Γ ⊢[PRAAx] singleColour S m c V) (e : Γ ⊢[PRAAx] entry E s ≐ labels m) :
    Γ ⊢[PRAAx] cellDiagram S m c ≐ prefixDiagram E m (repeatSite s (columns S)) V (columns S) := by
  refine packed_vectors_eq_of_entries (columns S) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [ok,e] using [subst_cellDiagram,subst_prefixDiagram,subst_repeatSite,
    subst_columns,subst_labels,subst_singleColour]
  ipra_scope j sh Δ shifting [S,m,c,V,E,s]
  have p := single_at _ _ _ _ _ ok hj
  have site := repeated_at s' _ _ hj
  refine (cell_diagram_at S' m' c' j hj).eqTrans ?_
  refine Prf.eqTrans ?_ (prefix_at E' m' (repeatSite s' (columns S')) V' (columns S') j hj).eqSymm
  exact prefix_column S' m' c' V' E' _ j p.andE₁ p.andE₂ ((entry_congr (.eqRefl _) site).eqTrans e)

#print axioms prefix_column
#print axioms cell_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
