import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryActiveProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalClassResponses

/-! # Detecting a class from a selected observation

On a fixed lift class, each translated address is constant. Sampling
the address and summing against the same support therefore preserves
this equality, independently of the mesh and the polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 86000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode)
open PrincipalSlots (liftBody unitRow groupSize markedParameter markedWeight)
open TerminalCoefficientColumn (translate_sum selected_packet)
open TerminalGeneratorCoordinate (subst_projected term_at)
open TerminalLatticeSample (responseTable responseTable_selected subst_matrix)

variable {M : PRAModel} {z : M.V} {b h j k r m i c : PTm 1}

theorem active_of_packet (R S l X : PTm 1) (gen : Generated M z)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (hh : lt h (rowCount b (var 0)) ∈ theory M z) (hi : lt i m ∈ theory M z)
    (agree : let F := liftBody b (var 0) h b (unitRow (var 0))
             ∀ t u, lt t (groupSize (var 0)) ∈ theory M z → lt u (groupSize (var 0)) ∈ theory M z →
               (inst2 F t (var 0) ≐ inst2 F u (var 0)) ∈ theory M z →
               (entry R t ≐ entry R u) ∈ theory M z)
    (nz : neg (TerminalGeneratorCoordinate.projected (markedPacket (var 0) R S m) m i l (groupSize (var 0)) X ≐ qzero)
      ∈ theory M z) :
    ∃ a, lt a (liftCount b (var 0)) ∈ theory M z ∧
      neg (recode (projectionEntry b h a) ≐ qzero) ∈ theory M z := by
  let U := markedPacket (var 0) R S m
  refine active_projection gen hx cover hh (fun t => TerminalGeneratorTranslate.sum U m i t l X) ?_ ?_ nz
  · intro t ht
    ipra_derive [e := marked_packet_at R S ht hi]
    exact (term_at U m i l X t).eqTrans (qmul_congr (.eqRefl _) e)
  · intro F t u ht hu e
    ipra_derive [same := agree t u ht hu e]
    exact (translate_sum (U := U) (t := t) m i l X
      ((entry_congr (fst_pair _ _) (.eqRefl t)).eqTrans same) (.eqRefl _)).eqTrans
      (translate_sum (U := U) (t := u) m i l X (entry_congr (fst_pair _ _) (.eqRefl u)) (.eqRefl _)).eqSymm

theorem active_of_response (L V S W N X l : PTm 1) (gen : Generated M z)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (classes : c = rowCount b (var 0)) (hi : lt i m ∈ theory M z)
    (hh : lt h c ∈ theory M z) (hr : le r k ∈ theory M z) (sel : lt j r ∈ theory M z)
    (hs : lt (entry L j) (groupSize (var 0)) ∈ theory M z) :
    let G := groupSize (var 0)
    let P := responseAddresses b (var 0) b L V k
    let R := responseTable W P c N k G X r
    let T := sharedPackets (var 0) R S m c k r
    neg (TerminalGeneratorCoordinate.projected (cell T h j) m i l G X ≐ qzero) ∈ theory M z →
    ∃ a, lt a (liftCount b (var 0)) ∈ theory M z ∧
      neg (recode (projectionEntry b h a) ≐ qzero) ∈ theory M z := by
  intro G P R T nz
  have hc := hh
  rw [classes] at hc
  refine active_of_packet (cell R h j) (cell (table (var 2) c k S) h j) l X gen hx cover hc hi ?_ ?_
  · intro F t u ht hu eq
    have hj := ipra_fact [sel,hr] => le_trans sel hr
    ipra_derive [hh,hj,sel,ht,hu,et := hx.response_product b L V hc hj hs ht,
      eu := hx.response_product b L V hc hj hs hu,same := hx.response_class_agree cover hc hs ht hu eq]
    have addr := (et.eqTrans (entry_congr (.eqRefl _) same)).eqTrans eu.eqSymm
    refine (responseTable_selected W P N X hh hj sel ht).eqTrans
      (Prf.eqTrans ?_ (responseTable_selected W P N X hh hj sel hu).eqSymm)
    ipra_rw [addr] using [subst_matrix]
  · ipra_derive [hh,hr,sel,nz]
    have read := selected_packet markedWeight R (table (var 2) c k S) m G (inst1 markedParameter (var 0))
      hh hr sel
    unfold T sharedPackets markedPackets at nz
    ipra_rw [read] at nz using [neg,subst_projected]
    exact nz

#print axioms active_of_packet
#print axioms active_of_response

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
