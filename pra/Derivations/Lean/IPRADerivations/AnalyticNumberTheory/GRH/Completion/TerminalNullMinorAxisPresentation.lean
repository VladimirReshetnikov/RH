import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisPrefix

/-! Present any uniform-width source diagram without separately supplied site labels. Each column gets its own site, its label matrix and its original left rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open TerminalFillingProductAction (dimension height subst_dimension subst_height fillingValid
  subst_fillingValid valid_at selection_transport sameColumnShape subst_sameColumnShape)
open TerminalFillingMinorAction (selectionIn selection_in_at)
open TerminalFillingMarkedPairedRows (initialColumns subst_initialColumns)
open TerminalFillingDiagramRows (same_shape_at)
open MinorSubst (fitsSource subst_fitsSource shape_at subst_shape)
open TerminalSourceRawBranchLayout (tableDiagramShape subst_tableDiagramShape table_diagram_shape_at)
open TerminalSourceFamilyTable (profile subst_profile)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalFillingMarkedPairedRows (originalSourcePairs)
open MinorSubst (initialRows subst_initialRows)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def uniform (D m r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ dimension (entry (Syn.shift D) (var 0)) ≐ Syn.shift m)
ipra_subst uniform [Syn.subst_shift,Syn.shift_subst]

theorem uniform_at (D m r j : PTm n) (h : Γ ⊢[PRAAx] uniform D m r)
    (hj : Γ ⊢[PRAAx] lt j r) : Γ ⊢[PRAAx] dimension (entry D j) ≐ m := by
  ipra_elim h at j with [hj] using [uniform,subst_dimension,subst_entry]

def labelBody : PTm 2 := scalarFields (fstT (entry (var 1) (var 0))) 0

def labels (D r : PTm n) := sequence labelBody r D
ipra_subst labels

def targetBody : PTm 2 :=
  let c := entry (var 1) (var 0)
  pairT (scalarFields (fstT c) 2) (height c)

def targets (D r : PTm n) := sequence targetBody r D
ipra_subst targets

theorem labels_at (D r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (labels D r) j ≐ scalarFields (fstT (entry D j)) 0 := by
  refine (sequence_decode labelBody hj).eqTrans ?_
  ipra_eval [labelBody,subst_scalarFields,subst_entry]

theorem targets_at (D r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    let c := entry D j
    Γ ⊢[PRAAx] entry (targets D r) j ≐ pairT (scalarFields (fstT c) 2) (height c) := by
  refine (sequence_decode targetBody hj).eqTrans ?_
  ipra_eval [targetBody,subst_scalarFields,subst_height,subst_entry]

theorem uniform_alignment (D m r : PTm n) (h : Γ ⊢[PRAAx] uniform D m r) :
    Γ ⊢[PRAAx] aligned D (labels D r) m (initialRows r) (targets D r) r := by
  unfold aligned
  ipra_enter [hj] with [h] using [subst_uniform,subst_initialRows,subst_labels,subst_targets]
  ipra_scope j sh Δ shifting [D,r]
  have z := (labels_at D' r' j hj).eqSymm.eqTrans
    (entry_congr (.eqRefl _) (MinorSubst.initial_at _ _ hj).eqSymm)
  exact .andI (uniform_at _ _ _ _ h hj) (.andI (targets_at _ _ _ hj).sndE.eqSymm z)

#print axioms uniform_at
#print axioms labels_at
#print axioms targets_at
#print axioms uniform_alignment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
