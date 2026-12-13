import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteAction

/-! Compile the original rectangular substitution into a diagram with prefix column selections. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (initialRows subst_initialRows gathered subst_gathered record subst_record
  records subst_records record_at fitsSource subst_fitsSource compiled_product minorProd)
open TerminalFillingProductAction (dimension height subst_dimension subst_height)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarFields scalar_fields_at)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixColumn (E m s v : PTm n) :=
  let h := sndT v
  let I := initialRows h
  TerminalFillingProductAction.columnData (entry E s) zero I I m h
ipra_subst prefixColumn [TerminalFillingProductAction.subst_columnData]

def prefixData (A m S V : PTm n) := pairT (pairT A m) (pairT S V)
ipra_subst prefixData

def prefixBody : PTm 2 :=
  let a := fstT (var 1)
  let p := sndT (var 1)
  prefixColumn (fstT a) (sndT a) (entry (fstT p) (var 0)) (entry (sndT p) (var 0))

def prefixDiagram (E m S V r : PTm n) := sequence prefixBody r (prefixData E m S V)
ipra_subst prefixDiagram

def gatherBody : PTm 2 :=
  let a := fstT (var 1)
  let p := sndT (var 1)
  gathered (fstT a) (sndT a) (entry (fstT p) (var 0)) (entry (sndT p) (var 0))

def prefixActions (X m S V r : PTm n) := sequence gatherBody r (prefixData X m S V)
ipra_subst prefixActions

theorem prefix_at (E m S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (prefixDiagram E m S V r) j ≐ prefixColumn E m (entry S j) (entry V j) := by
  refine (sequence_decode prefixBody hj).eqTrans ?_
  ipra_eval [prefixBody,prefixData,subst_prefixColumn,subst_entry]

theorem prefix_actions_at (X m S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (prefixActions X m S V r) j ≐ gathered X m (entry S j) (entry V j) := by
  refine (sequence_decode gatherBody hj).eqTrans ?_
  ipra_eval [gatherBody,prefixData,subst_gathered,subst_entry]

def siteBody : PTm 2 :=
  let a := fstT (var 1)
  let p := sndT (var 1)
  scalarTable (entry (fstT a) (var 0)) (sndT a) (fstT p) (sndT p)

def siteValues (E b m Q z : PTm n) := sequence siteBody Q (prefixData E b m z)
ipra_subst siteValues

theorem site_values_at (E b m Q z s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (siteValues E b m Q z) s ≐ scalarTable (entry E s) b m z := by
  refine (sequence_decode siteBody hs).eqTrans ?_
  ipra_eval [siteBody,prefixData,subst_scalarTable,subst_entry]

#print axioms prefix_at
#print axioms prefix_actions_at
#print axioms site_values_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
