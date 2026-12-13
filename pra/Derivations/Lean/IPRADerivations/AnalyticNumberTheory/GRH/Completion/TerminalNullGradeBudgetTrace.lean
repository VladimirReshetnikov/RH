import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetColumns

/-! Trace a nonzero coefficient back to retained column words.
Every such exponent vector pays exactly the same total grade. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts traceHeightSum traceLabelWeightSum
  weighted_degree_of_supported_filling trace_label_weight_sum_congr)
open TerminalFillingSupportTrace (coefficientSupported subst_coefficientSupported trace_word_retained)
open SourceCoefficientReductionPivotDigits (trace_labels_bound_of_columns)
open TerminalJetChain (labelWeight charge_weights)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_at (R W I L S V r k : PTm n) :
    Γ ⊢[PRAAx] inst2 (rflBody columnBody) k (pairT r (columnData R W I L S V)) ≐
      inst2 columnBody (monus r (succ k)) (columnData R W I L S V) := by
  rw [inst2_rflBody]
  exact congrInst2 columnBody (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

theorem trace_price (Q N R W I L S V r b e : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (live : Γ ⊢[PRAAx] coefficientSupported (slotFilling N S V r) b r e) :
    Γ ⊢[PRAAx] traceLabelWeightSum labelWeight (slotFilling N S V r) b r e (grades Q N R W I L) r ≐
      total R W I L S V r := by
  refine Prf.eqTrans ?_ (sum_reflect columnBody r (columnData R W I L S V)).eqSymm
  refine trace_label_weight_sum_congr _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [layout,live] using [subst_slotLayout,subst_coefficientSupported,subst_slotFilling,
    subst_grades,subst_columnData]
  have ht := trace_word_retained _ _ _ _ _ live hi
  exact (actual_column _ _ _ _ _ _ _ _ _ _ _ layout (Common.monus_succ_lt _ _ hi) ht).eqTrans
    (reverse_at _ _ _ _ _ _ _ _).eqSymm

def chargeAt (Q N R W I L d e : PTm n) :=
  TerminalJetChain.charge (grades Q N R W I L) (degreeCounts (succ d) e (slotCount Q N)) (slotCount Q N)
ipra_subst chargeAt [TerminalJetChain.subst_charge,TerminalFillingTraceLabelCounts.subst_degreeCounts]

theorem supported (Q N R W I L S V r e : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (live : Γ ⊢[PRAAx] coefficientSupported (slotFilling N S V r) (succ (traceHeightSum V r r)) r e) :
    Γ ⊢[PRAAx] chargeAt Q N R W I L (traceHeightSum V r r) e ≐ total R W I L S V r := by
  have labels := slot_labels _ _ _ _ _ layout
  have radix := le_congr (.eqRefl _) (slot_boxes (Γ := Γ) N S V r) (le_refl _)
  exact (charge_weights _ _ _).eqTrans
    ((weighted_degree_of_supported_filling _ _ _ _ _ _ _ live
      (trace_labels_bound_of_columns _ _ _ _ _ labels) radix).eqTrans
        (trace_price _ _ _ _ _ _ _ _ _ _ _ layout live))

#print axioms reverse_at
#print axioms trace_price
#print axioms supported

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
