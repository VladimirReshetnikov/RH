import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceRecords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiDiagram

/-! Read the paired labels of every column from the original diagram validity and the
packed site layout. All columns at one site use the same table of labels. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalFillingProductAction (dimension)
open TerminalSourceRawBranchLayout (table_diagram_shape_at)
open MinorSite (diagram prefixDiagram subst_prefixDiagram count prefix_shape_at prefix_selection)
open MinorSource (records record_at repeatSite repeat_belongs)
open MinorAxis (setup subst_eField subst_sField subst_mField subst_vField)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem record_prefix (D E V G C m Q b s : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] diagram D s ≐
      prefixDiagram (entry E s) m (repeatSite s (count D s)) (entry V s) (count D s) := by
  have h := (MinorAxis.setup_at _ _ _ _ shape hs).andE₂
  ipra_rw [record_at D E V G C m Q b s hs] at h using
    [subst_prefixDiagram,subst_eField,subst_mField,subst_sField,subst_vField]
  have f := (MinorAxis.fields_at (Γ := Γ) zero (entry E s) G C m Q b (repeatSite s (count D s))
    (entry V s)).andE₂
  have g := f.andE₂.andE₂.andE₂
  have u := g.andE₂.andE₂.andE₂
  unfold MinorSource.record at h
  ipra_rw [f.andE₁,g.andE₁,u.andE₁,u.andE₂] at h using [subst_prefixDiagram]
  exact h

theorem prefix_fields (D E V G C m Q b s j : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j (count D s)) :
    Γ ⊢[PRAAx] dimension (entry (diagram D s) j) ≐ m ⋏
      scalarFields (fstT (entry (diagram D s) j)) 0 ≐ entry (entry E s) s := by
  have e := entry_congr (record_prefix _ _ _ _ _ _ _ _ _ shape hs) (.eqRefl j)
  have site : Γ ⊢[PRAAx] entry (repeatSite s (count D s)) j ≐ s := by
    ipra_elim (repeat_belongs s (count D s)) at j with [hj] using [MinorSource.belongs,subst_entry]
  refine .andI (((congrSnd e).eqTrans (prefix_shape_at _ _ _ _ _ _ hj)).fstE) ?_
  refine Prf.eqTrans ?_ ((prefix_selection (entry E s) m (repeatSite s (count D s)) (entry V s)
    (count D s) j 0 hj).eqTrans (entry_congr (.eqRefl _) site))
  ipra_congr (scalarFields (var 0) 0 : PTm 1) with [congrFst e] using [subst_scalarFields]

theorem prefix_pairs (D E V G C m Q b s j : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j (count D s))
    (ok : Γ ⊢[PRAAx] (tupleFamily D s).valid) :
    Γ ⊢[PRAAx] pairedPrefix (entry (entry E s) s) (entry (tupleFamily D s).fibres j) m := by
  have f := prefix_fields _ _ _ _ _ _ _ _ _ _ shape hs hj
  have pairs : Γ ⊢[PRAAx] pairedPrefix (scalarFields (fstT (entry (diagram D s) j)) 0)
      (entry (tupleFamily D s).fibres j) (dimension (entry (diagram D s) j)) :=
    (table_diagram_shape_at _ _ _ _ ok.andE₂.andE₂.andE₁ hj).andE₁.andE₁
  ipra_eqSubsts (pairedPrefix (var 0) (var 1) (var 2) : Fm PTm 3)
    with [f.andE₂, .eqRefl (entry (tupleFamily D s).fibres j), f.andE₁] from pairs
    using [subst_pairedPrefix]

#print axioms record_prefix
#print axioms prefix_fields
#print axioms prefix_pairs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
