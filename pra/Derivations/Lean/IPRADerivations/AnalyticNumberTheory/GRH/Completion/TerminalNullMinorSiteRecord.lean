import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePrefix

/-! Each compiled prefix action is precisely the rectangular substitution record, at the supplied site. -/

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

theorem prefix_field (E m s v : PTm n) (k : Fin 4) :
    let I := initialRows (sndT v)
    Γ ⊢[PRAAx] scalarFields (fstT (prefixColumn E m s v)) k ≐ ![entry E s,zero,I,I] k := by
  intro I
  have p := fst_pair (Γ := Γ) (scalarData (entry E s) zero I I) (pairT m (sndT v))
  refine Prf.eqTrans ?_ (scalar_fields_at (entry E s) zero I I k)
  unfold prefixColumn TerminalFillingProductAction.columnData
  ipra_congr (scalarFields (var 0) k : PTm 1) with [p] using [subst_scalarFields]

theorem prefix_record (X E b m Q z s v : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] actionRecord (gathered X m s v) (prefixColumn E m s v) b z ≐
      record X (siteValues E b m Q z) m s v := by
  let c := prefixColumn E m s v
  have h : Γ ⊢[PRAAx] sndT c ≐ pairT m (sndT v) := snd_pair _ _
  have e : Γ ⊢[PRAAx] rightMatrix c b z ≐ entry (siteValues E b m Q z) s := by
    refine Prf.eqTrans ?_ (site_values_at E b m Q z s hs).eqSymm
    unfold rightMatrix dimension
    ipra_congr (scalarTable (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [prefix_field E m s v 0,.eqRefl b,h.fstE,.eqRefl z] using [subst_scalarTable]
  unfold actionRecord record dimension height
  ipra_congr (TerminalFillingProductAction.columnData (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) : PTm 6)
    with [.eqRefl (gathered X m s v),e,prefix_field E m s v 2,prefix_field E m s v 3,h.fstE,h.sndE]
    using [TerminalFillingProductAction.subst_columnData]

theorem prefix_record_at (X E b m Q z S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r)
    (hs : Γ ⊢[PRAAx] lt (entry S j) Q) :
    Γ ⊢[PRAAx] entry (action (prefixActions X m S V r) (prefixDiagram E m S V r) b r z) j ≐
      entry (records X (siteValues E b m Q z) m S V r) j := by
  refine (action_at _ _ _ _ _ _ hj).eqTrans ?_
  refine Prf.eqTrans ?_ ((prefix_record X E b m Q z _ (entry V j) hs).eqTrans
    (record_at _ _ _ _ _ _ _ hj).eqSymm)
  ipra_congr (actionRecord (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [prefix_actions_at X m S V r j hj,prefix_at E m S V r j hj,.eqRefl b,.eqRefl z]
    using [subst_actionRecord]

#print axioms prefix_field
#print axioms prefix_record
#print axioms prefix_record_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
