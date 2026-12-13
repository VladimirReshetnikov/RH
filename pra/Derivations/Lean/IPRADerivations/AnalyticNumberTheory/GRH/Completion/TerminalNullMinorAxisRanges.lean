import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisPresentation

/-! The actual left selectors of a valid uniform family determine admissible
slots. One extra label suffices to include the full-height case. -/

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

theorem widen (P h m : PTm n) (hp : Γ ⊢[PRAAx] selectionIn P h m) :
    Γ ⊢[PRAAx] selectionIn P h (succ m) := by
  unfold selectionIn
  ipra_enter [hi] with [hp] using [TerminalFillingMinorAction.subst_selectionIn]
  exact Order.lt_succ_of_le (le_of_lt (selection_in_at hp hi))

theorem uniform_layout (D m r : PTm n) (h : Γ ⊢[PRAAx] uniform D m r)
    (hd : Γ ⊢[PRAAx] fillingValid D r) (fit : Γ ⊢[PRAAx] fitsSource m (targets D r) r) :
    Γ ⊢[PRAAx] slotLayout r (succ m) (initialRows r) (targets D r) r := by
  unfold slotLayout
  ipra_enter [hj] with [h,hd,fit] using
    [subst_uniform,subst_fillingValid,subst_fitsSource,subst_targets,subst_initialRows]
  ipra_scope j sh Δ shifting [D,r]
  have v := targets_at D' r' j hj
  have e := uniform_at _ _ _ _ h hj
  have ok := (TerminalFillingProductAction.valid_at _ _ _ hd hj).andE₁
  exact .andI (lt_congr (MinorSubst.initial_at _ _ hj).eqSymm (.eqRefl _) hj)
    (.andI (Order.lt_succ_of_le (MinorSubst.fits_at _ _ _ _ fit hj))
      (widen _ _ _ (selection_transport v.fstE v.sndE e.eqSymm ok)))

#print axioms widen
#print axioms uniform_layout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
