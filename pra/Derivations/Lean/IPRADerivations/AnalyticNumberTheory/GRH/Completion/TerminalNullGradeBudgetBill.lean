import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetStack

/-! Separate the two unrounded sums over the first k actual sites.
One more site costs exactly the price of its selector list. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSource (records subst_records record_at repeatSite sites subst_sites sites_succ
  targets subst_targets targets_succ width subst_width width_succ width_zero)
open MinorSite (count subst_count)
open MinorAxis (vField sField subst_vField subst_sField)
open MinorBudget (detBody chargeBody localSum siteBody site_at bounded_layout records_layout)
open MinorAxis (setup subst_setup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bill (R W I L D V Q N k : PTm n) :=
  I * MinorBudget.total detBody D (sums R Q N) V k +
  L * MinorBudget.total chargeBody D W V k
ipra_subst bill [MinorBudget.subst_total]

theorem subtotal_next (f : PTm 2) (D X V s : PTm n) :
    Γ ⊢[PRAAx] MinorBudget.total f D X V (succ s) ≐ MinorBudget.total f D X V s +
      localSum f (entry X s) (entry V s) (count D s) :=
  (sum_succ' (siteBody f) s _).eqTrans (congrAdd (.eqRefl _) (site_at _ _ _ _ _))

theorem bill_zero (R W I L D V Q N : PTm n) :
    Γ ⊢[PRAAx] bill R W I L D V Q N zero ≐ zero := by
  unfold bill MinorBudget.total
  ipra_rw [sum_zero,sum_zero,mul_zero,mul_zero,zero_add]

theorem bill_succ (R W I L D V Q N s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (size : Γ ⊢[PRAAx] MinorBudget.bounded (entry V s) (count D s) N) :
    Γ ⊢[PRAAx] bill R W I L D V Q N (succ s) ≐ bill R W I L D V Q N s +
      total R W I L (repeatSite s (count D s)) (entry V s) (count D s) := by
  refine Prf.eqTrans ?_ (congrAdd (.eqRefl _) (site_price _ _ _ _ _ _ _ _ _ hs size).eqSymm)
  unfold bill
  ipra_rw [subtotal_next detBody D (sums R Q N) V s,subtotal_next chargeBody D W V s]
  ipra_ring

#print axioms subtotal_next
#print axioms bill_zero
#print axioms bill_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
