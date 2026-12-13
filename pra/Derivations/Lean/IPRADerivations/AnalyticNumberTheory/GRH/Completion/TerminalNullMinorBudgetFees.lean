import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetSplit

/-! Read each determinant price by the height of its column, and
each box price by its selected row at that height. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSite (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxCharge (W v : PTm n) := ap2 (sumF MinorSubst.weightBody) (sndT v) (pairT W v)
ipra_subst boxCharge

def detBody : PTm 2 := entry (fstT (var 1)) (sndT (entry (sndT (var 1)) (var 0)))
def chargeBody : PTm 2 := boxCharge (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def localSum (f : PTm 2) (X V r : PTm n) := ap2 (sumF f) r (pairT X V)
ipra_subst localSum

def siteBody (f : PTm 2) : PTm 2 :=
  let s := var 0
  let v := sndT (var 1)
  localSum f (entry (fstT v) s) (entry (sndT v) s) (count (fstT (var 1)) s)

def total (f : PTm 2) (D X V Q : PTm n) := ap2 (sumF (siteBody f)) Q (pairT D (pairT X V))
ipra_subst total

theorem determinant_at (t V j : PTm n) :
    Γ ⊢[PRAAx] inst2 detBody j (pairT t V) ≐ entry t (sndT (entry V j)) := by
  ipra_eval [detBody,subst_entry]

theorem charge_at (W V j : PTm n) :
    Γ ⊢[PRAAx] inst2 chargeBody j (pairT W V) ≐ boxCharge W (entry V j) := by
  ipra_eval [chargeBody,subst_boxCharge,subst_entry]

theorem site_at (f : PTm 2) (D X V s : PTm n) :
    Γ ⊢[PRAAx] inst2 (siteBody f) s (pairT D (pairT X V)) ≐
      localSum f (entry X s) (entry V s) (count D s) := by
  ipra_eval [siteBody,subst_localSum,subst_count,subst_entry]

#print axioms determinant_at
#print axioms charge_at
#print axioms site_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
