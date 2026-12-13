import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgeMatrix

/-! Read the columns of the cost matrix as the directional source and
partner totals. In particular the choice on a partner column is made
with the opposite diagram in the first argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open TerminalNullChoice (oneAtSource lowAtSource sourceTotal partnerTotal source_total_at partner_total_at
  subst_oneAtSource subst_lowAtSource subst_sourceTotal subst_partnerTotal)
open TerminalNullChoice (data subst_data edge_total deduction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceBill (p J e M M' K K' N : PTm n) :=
  let q := pw p e
  sourceTotal (pw p (monus J e)) (oneAtSource q M M' K K' N) (lowAtSource q K K' N) M K N

def partnerBill (p J e M M' K K' N : PTm n) :=
  let q := pw p e
  partnerTotal (pw p J) (oneAtSource q M M' K K' N) (lowAtSource q K K' N) M' K' N

def selectedBill (p J M K M' K' t e N : PTm n) :=
  sel (eqb t zero) (sourceBill p J e M M' K K' N) (partnerBill p J e M' M K' K N)

ipra_subst sourceBill [subst_sourceTotal,subst_oneAtSource,subst_lowAtSource]
ipra_subst partnerBill [subst_partnerTotal,subst_oneAtSource,subst_lowAtSource]
ipra_subst selectedBill [sel,subst_sourceBill,subst_partnerBill]

theorem incident_bill_at (p J M K Ms Ks T E N u : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB feeMatrix) u (pairT N (edgeData p J M K Ms Ks T E N)) ≐
      selectedBill p J M K (entry Ms u) (entry Ks u) (entry T u) (entry E u) N := by
  refine (pB_at feeMatrix u N _).eqTrans ?_
  ipra_cases (eq_or_ne (entry T u) zero) as [src,dst]
  · refine .eqTrans ?_ (sel_one (eqb_of_eq src)).eqSymm
    apply sum_congr_bounded
    ipra_enter [_hi] with [src] using [subst_edgeData,subst_data,subst_oneAtSource,subst_lowAtSource]
    ipra_rw [fee_col_at,← edge_fee,source_total_at]
    unfold edgeBlock
    ipra_rw [sel_one (eqb_of_eq src)] using [subst_weight]
  refine .eqTrans ?_ (sel_zero (eqb_of_ne dst)).eqSymm
  apply sum_congr_bounded
  ipra_enter [_hi] with [dst] using [subst_edgeData,subst_data,subst_oneAtSource,subst_lowAtSource]
  ipra_rw [fee_col_at,← edge_fee,partner_total_at]
  unfold edgeBlock
  ipra_rw [sel_zero (eqb_of_ne dst)] using [subst_weight]

theorem bill_pair (p J e M M' K K' N : PTm n) (he : Γ ⊢[PRAAx] le e J) :
    Γ ⊢[PRAAx] sourceBill p J e M M' K K' N + partnerBill p J e M M' K K' N ≐
      pw p (monus J e)*deduction (pw p e) M M' K K' N :=
  edge_total p J e M M' K K' N he

#print axioms incident_bill_at
#print axioms bill_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
