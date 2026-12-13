import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisLayout

/-! Right selectors may be arbitrary codes for the same initial positions. -/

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
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at subst_selectionIn)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianTranslatedNonconstant (recode_congr)
open MinorSubst (initialRows subst_initialRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selector_det (A I P m h : PTm n) (hi : Γ ⊢[PRAAx] selectionIn I h m)
    (hp : Γ ⊢[PRAAx] initialColumns P h) :
    Γ ⊢[PRAAx] scalarDet (minorTable A I P m h) h ≐
      scalarDet (minorTable A I (initialRows h) m h) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [ha,hk] with [hi,hp] using [subst_selectionIn,subst_initialColumns,subst_minorTable,
    subst_initialRows]
  have row := selection_in_at hi ha
  have col := (initial_at _ _ _ hp hk).eqTrans (MinorSubst.initial_at _ _ hk).eqSymm
  exact value_equal_of_code ((minor_at _ _ _ _ _ _ _ ha hk row).eqTrans
    ((recode_congr (entry_congr (.eqRefl _) col)).eqTrans (minor_at _ _ _ _ _ _ _ ha hk row).eqSymm))

theorem prefix_columns (h : PTm n) :
    Γ ⊢[PRAAx] initialColumns (initialRows h) h := by
  unfold initialColumns
  ipra_enter [hk] using [subst_initialRows]
  exact MinorSubst.initial_at _ _ hk

#print axioms selector_det
#print axioms prefix_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
