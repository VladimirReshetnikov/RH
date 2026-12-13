import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgeWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceTotal
import IPRADerivations.Core.Fubini

/-! A height by edge matrix of prices. Its rows count the cost of a common
frame once for each column of the specified height. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open TerminalNullChoice (oneAtSource lowAtSource sourceTotal partnerTotal source_total_at partner_total_at
  subst_oneAtSource subst_lowAtSource subst_sourceTotal subst_partnerTotal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def feeMatrix : PTm 3 :=
  let h := var 0
  let u := var 1
  let z := var 2
  inst2 feeBody u (pairT h z)*entry (sndT (sndT (fstT z))) h

theorem fee_row_at (p J M K Ms Ks T E h N u : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB feeMatrix) u (pairT h (edgeData p J M K Ms Ks T E N)) ≐
      edgeFee p J M K (entry Ms u) (entry Ks u) (entry T u) (entry E u) h N * entry K h := by
  rw [inst2_rowB]
  ipra_eval [feeMatrix,edgeData,subst_inst2]

theorem fee_col_at (p J M K Ms Ks T E h N u : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB feeMatrix) h (pairT u (edgeData p J M K Ms Ks T E N)) ≐
      edgeFee p J M K (entry Ms u) (entry Ks u) (entry T u) (entry E u) h N * entry K h := by
  rw [inst2_colB]
  ipra_eval [feeMatrix,edgeData,subst_inst2]

theorem height_bill_at (p J M K Ms Ks T E h N L : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB feeMatrix) h (pairT L (edgeData p J M K Ms Ks T E N)) ≐
      blockWeight h (edgePrices p J M K Ms Ks T E h N L) L * entry K h := by
  refine (oB_at feeMatrix h L _).eqTrans ?_
  ipra_rw [block_weight_fees]
  unfold feeSum
  ipra_sum_lin on L [_hu] using [subst_edgeData]
  ipra_rw [fee_row_at,fee_at]

def heightBill (p J M K Ms Ks T E N L : PTm n) :=
  ap2 (sumF (oB feeMatrix)) N (pairT L (edgeData p J M K Ms Ks T E N))

def incidentBill (p J M K Ms Ks T E N L : PTm n) :=
  ap2 (sumF (pB feeMatrix)) L (pairT N (edgeData p J M K Ms Ks T E N))

ipra_subst heightBill [subst_edgeData]
ipra_subst incidentBill [subst_edgeData]

theorem edge_exchange (p J M K Ms Ks T E N L : PTm n) :
    Γ ⊢[PRAAx] heightBill p J M K Ms Ks T E N L ≐ incidentBill p J M K Ms Ks T E N L :=
  fubini feeMatrix N L _

#print axioms fee_row_at
#print axioms fee_col_at
#print axioms height_bill_at
#print axioms edge_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
