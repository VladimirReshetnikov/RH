import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelMap
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramGrid
import IPRADerivations.Analysis.Polynomials.Determinants.ColumnLabelBounds

/-! Bounds on diagram labels descend to selected minors and retained fillings. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields)
open SourceCoefficientReductionPivotLayout (columnsLabelRange columnLabelRange columnLabelRangeAt
  subst_columnsLabelRange)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid rowLabels subst_rowLabels
  row_labels_valid label_dimension_at label_matrix_at decodedFilling decoded_valid increasingFillings
  increasing_filling_at diagramPolynomials diagram_polynomial_at)
open TerminalFillingMinorAction (selection_in_at)
open TerminalFillingProductAction (dimension subst_dimension height fillingValid subst_fillingValid valid_at
  retainedFillingCount selectedLabelColumns subst_selectedLabelColumns selected_label_column_at)
open TerminalFillingSelectedSpecialization (selectLabels selected_label_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L D P d k i j N : PTm n}

def labelBoundsAt (D k N : PTm n) :=
  let m := dimension (entry D k)
  let s := fun (x : PTm n) => Syn.shift (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ Fm.all (lt (var 0) (s m) ⟶
    lt (slotLabel (s D) (s k) (var 1) (var 0)) (s N)))

/-- All entries of each ambient label matrix are below N, before selecting minors. -/
def labelBounds (D d N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ labelBoundsAt (Syn.shift D) (var 0) (Syn.shift N))

ipra_subst labelBoundsAt [subst_slotLabel,subst_dimension,subst_entry]
ipra_subst labelBounds [subst_labelBoundsAt]

theorem labelBounds_at (h : Γ ⊢[PRAAx] labelBounds D d N) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] lt (slotLabel D k i j) N := by
  have a : Γ ⊢[PRAAx] labelBoundsAt D k N := by
    ipra_elim h at k with [hk] using [labelBounds,subst_labelBoundsAt]
  ipra_elim a at i with [hi] using [labelBoundsAt,Syn.subst_up_shift,subst_dimension,subst_entry,subst_slotLabel]
    at j with [hj] using [subst_slotLabel]

/-- A bound on the ambient label matrix survives selection of any valid minor. -/
theorem selected_label_lt {m : PTm n} (hl : Γ ⊢[PRAAx] fillingValid L d)
    (hp : Γ ⊢[PRAAx] diagramRowValid L P d) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (sndT (entry (selectedLabelColumns (rowLabels L P d) d) k)))
    (hj : Γ ⊢[PRAAx] lt j (sndT (entry (selectedLabelColumns (rowLabels L P d) d) k)))
    (size : Γ ⊢[PRAAx] dimension (entry L k) ≐ m)
    (bound : ∀ {r s : PTm n}, (Γ ⊢[PRAAx] lt r m) → (Γ ⊢[PRAAx] lt s m) →
      (Γ ⊢[PRAAx] lt (cell (scalarFields (fstT (entry L k)) 0) r s) N)) :
    Γ ⊢[PRAAx] lt (cell (fstT (entry (selectedLabelColumns (rowLabels L P d) d) k)) i j) N := by
  let F := rowLabels L P d
  let a := entry F k
  let A := scalarFields (fstT a) 0
  let R := scalarFields (fstT a) 2
  let C := scalarFields (fstT a) 3
  have ok := valid_at _ _ _ (row_labels_valid L P d hl hp) hk
  have dim := (label_dimension_at L P d k hk).eqTrans size
  have read := selected_label_column_at F d k hk
  have top := (congrSnd read).eqTrans (snd_pair (selectLabels A R C (height a)) (height a))
  have left := lt_congr (.eqRefl i) top hi
  have right := lt_congr (.eqRefl j) top hj
  have head := (congrFst read).eqTrans (fst_pair (selectLabels A R C (height a)) (height a))
  ipra_rw [head,selected_label_at A R C _ _ _ left right,label_matrix_at L P d k hk] using [subst_cell]
  exact bound (lt_congr (.eqRefl _) dim (selection_in_at ok.andE₁ left))
    (lt_congr (.eqRefl _) dim (selection_in_at ok.andE₂ right))

theorem retained_label_range (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount L d))
    (h : Γ ⊢[PRAAx] columnsLabelRange
      (selectedLabelColumns (rowLabels L (decodedFilling L d i) d) d) d N) :
    Γ ⊢[PRAAx] columnsLabelRange
      (entry (diagramPolynomials L (increasingFillings L d) d (retainedFillingCount L d)) i) d N := by
  ipra_rw [diagram_polynomial_at L (increasingFillings L d) d _ i hi,
    increasing_filling_at L d i hi] using [subst_columnsLabelRange,subst_selectedLabelColumns,subst_rowLabels]
  exact h

theorem selected_range (hd : Γ ⊢[PRAAx] fillingValid D d) (h : Γ ⊢[PRAAx] labelBounds D d N)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) :
    Γ ⊢[PRAAx] columnsLabelRange (selectedLabelColumns (rowLabels D P d) d) d N := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hk,hi,hj] with [hd,h,hp] using [subst_fillingValid,subst_labelBounds,
    subst_diagramRowValid,subst_rowLabels,subst_selectedLabelColumns]
  refine selected_label_lt hd hp hk hi hj (.eqRefl _) ?_
  exact fun hr hs => labelBounds_at h hk hr hs

theorem retained_range (hd : Γ ⊢[PRAAx] fillingValid D d) (h : Γ ⊢[PRAAx] labelBounds D d N)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N :=
  retained_label_range hi (selected_range hd h (decoded_valid D d i hd))

#print axioms subst_labelBoundsAt
#print axioms subst_labelBounds
#print axioms labelBounds_at
#print axioms selected_range
#print axioms retained_range
#print axioms selected_label_lt
#print axioms retained_label_range

end LeanProofs.IPRA.Analysis.GaussianFillingAction
