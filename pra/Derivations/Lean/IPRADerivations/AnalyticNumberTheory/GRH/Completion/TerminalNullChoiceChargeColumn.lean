import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceNetTotal

/-! Sum the conjugate cancellation over all boxes of one column. A repeated
index in J marks a box only once. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullFrame (weightBody)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)
open LeanProofs.IPRA.Pigeonhole (cnt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def markedRowsBody : PTm 2 := marked hitsBody

def markedRows (F J r h : PTm n) :=
  ap2 (sumF markedRowsBody) h (pairT r (pairT J F))

def chargeColumnBody : PTm 2 :=
  let z := var 1
  let r := fstT (sndT (sndT z))
  let J := fstT (sndT (sndT (sndT z)))
  let F := sndT (sndT (sndT (sndT z)))
  neighborCharge (fstT (fstT z)) (sndT (fstT z))
    (cnt weightBody r (entry F (var 0)) J) (fstT (sndT z))

def chargeColumn (M M' F J r h : PTm n) :=
  ap2 (sumF chargeColumnBody) h (pairT (pairT M M') (pairT h (pairT r (pairT J F))))

ipra_subst markedRows
ipra_subst chargeColumn

theorem marked_rows_at (F J r i : PTm n) :
    Γ ⊢[PRAAx] inst2 markedRowsBody i (pairT r (pairT J F)) ≐
      marked (cnt weightBody r (entry F i) J) := by
  ipra_eval [markedRowsBody,hitsBody,cnt]

theorem charge_column_at (M M' F J r h i : PTm n) :
    Γ ⊢[PRAAx] inst2 chargeColumnBody i (pairT (pairT M M') (pairT h (pairT r (pairT J F)))) ≐
      neighborCharge M M' (cnt weightBody r (entry F i) J) h := by
  ipra_eval [chargeColumnBody,cnt]

private theorem charge_prefix (M M' F J r h m : PTm n) :
    Γ ⊢[PRAAx] marked M*markedRows F J r m +
      ap2 (sumF chargeColumnBody) m (pairT (pairT M M') (pairT h (pairT r (pairT J F)))) ≐
      marked M'*markedRows F J r m + ap2 (sumF netBody) m (pairT M (pairT h (pairT r (pairT J F)))) := by
  unfold markedRows
  ipra_sum_lin on m [_hi] using [subst_marked]
  ipra_rw [marked_rows_at,charge_column_at,net_at]
  exact neighbor_net _ _ _ _

theorem charge_column (M M' F J r h : PTm n) :
    Γ ⊢[PRAAx] marked M*markedRows F J r h + chargeColumn M M' F J r h ≐
      marked M'*markedRows F J r h + netColumn M F J r h :=
  charge_prefix M M' F J r h h

#print axioms marked_rows_at
#print axioms charge_column_at
#print axioms charge_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
