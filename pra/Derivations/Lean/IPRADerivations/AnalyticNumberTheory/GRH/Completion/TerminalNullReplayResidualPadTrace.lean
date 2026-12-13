import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayResidualPadWord

/-! A supported determinant coefficient pays the same total before and after padding unused slots. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSubst (slotHeight slotOrdinal subst_slotHeight subst_slotOrdinal slot_indices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalFillingTraceLabelCounts (degreeCounts traceHeightSum traceLabelWeightSum
  weighted_degree_of_supported_filling trace_label_weight_sum_congr subst_weightData)
open private weight_body_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open TerminalFillingSupportTrace (coefficientSupported)
open SourceCoefficientReductionPivotDigits (trace_labels_bound_of_columns)
open TerminalJetChain (labelWeight charge_weights)

theorem padded_trace (Q b L C S V r B e : PTm n) (layout : Γ ⊢[PRAAx] slotLayout Q b S V r) :
    Γ ⊢[PRAAx] traceLabelWeightSum labelWeight (slotFilling b S V r) B r e (padded Q b L C) r ≐
      traceLabelWeightSum labelWeight (slotFilling b S V r) B r e C r := by
  refine trace_label_weight_sum_congr _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [layout] using [subst_slotLayout,subst_slotFilling,subst_padded,subst_weightData]
  ipra_scope i sh Δ shifting [b,S,V,r,B,e,C]
  refine Prf.eqTrans ?_ (weight_body_at labelWeight (slotFilling b' S' V' r') B' r' e' C' i).eqSymm
  exact padded_column _ _ _ _ _ _ _ _ _ layout (Common.monus_succ_lt _ _ hi)

theorem padded_amount (Q b L C S V r e : PTm n) (layout : Γ ⊢[PRAAx] slotLayout Q b S V r)
    (live : Γ ⊢[PRAAx] coefficientSupported (slotFilling b S V r) (succ (traceHeightSum V r r)) r e) :
    let N := slotCount Q b
    let A := degreeCounts (succ (traceHeightSum V r r)) e N
    Γ ⊢[PRAAx] TerminalJetChain.charge (padded Q b L C) A N ≐ TerminalJetChain.charge C A N := by
  intro N A
  have labels := trace_labels_bound_of_columns _ (succ (traceHeightSum V r r)) _ e _ (slot_labels _ _ _ _ _ layout)
  have radix := le_congr (.eqRefl _) (slot_boxes (Γ := Γ) b S V r) (le_refl _)
  have h := fun X : PTm n => (charge_weights X A N).eqTrans
    (weighted_degree_of_supported_filling labelWeight _ _ _ _ _ X live labels radix)
  exact (h _).eqTrans ((padded_trace _ _ _ _ _ _ _ _ _ layout).eqTrans (h C).eqSymm)

#print axioms padded_trace
#print axioms padded_amount

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
