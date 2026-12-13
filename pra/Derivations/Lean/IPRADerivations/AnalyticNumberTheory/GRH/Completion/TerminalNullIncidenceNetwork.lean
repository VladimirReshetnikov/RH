import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidenceFrames

/-! The matrices from the actual paired directions determine the frame at
each site and height. Multiplying its total row price by the number of
columns and summing over all sites costs at most the directed deductions. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open TerminalNullChoice (deduction)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def networkFrame (p D S m J U M K A B E N r s h : PTm n) :=
  let v := siteAt U M K A B E r s
  framePrice p D S (v.tests p D S m h) h (r+r) (v.fees p J N h)

ipra_subst networkFrame [siteAt,Site.tests,Site.columns,Site.fees,subst_framePrice,subst_matrix,
  subst_rightFactor,subst_edgePrices,subst_oppositeList,subst_incidentFlags,subst_incidentExponents]

def networkData (p D S m J U M K A B E N r : PTm n) :=
  pairT (siteData p J M K A B E N r) (pairT (pairT D S) (pairT m U))

ipra_subst networkData [subst_siteData]

def networkMatrix : PTm 3 :=
  let z := fstT (var 2)
  let w := sndT (var 2)
  let p := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  let s := var 0
  let h := var 1
  networkFrame (fstT p) (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT p) (sndT (sndT w))
    (fstT b) (sndT b) (fstT c) (sndT c) (fstT e) (sndT e) (sndT (sndT (sndT z))) s h *
    entry (entry (sndT b) s) h

def networkCosts (p D S m J U M K A B E N r Q : PTm n) :=
  ap2 (sumF (oB networkMatrix)) Q (pairT N (networkData p D S m J U M K A B E N r))

ipra_subst networkCosts [subst_networkData]

theorem network_at (p D S m J U M K A B E N r s h : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB networkMatrix) h (pairT s (networkData p D S m J U M K A B E N r)) ≐
      networkFrame p D S m J U M K A B E N r s h * entry (entry K s) h := by
  rw [inst2_rowB]
  ipra_eval [networkMatrix,networkData,siteData,subst_networkFrame]

private theorem price_bound (p D S Y h L B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (framePrice p D S Y h L B) (blockWeight h B L) := by
  ipra_cases (zero_or_succ h) as [empty,full] with [hp,hd]
  · ipra_rw [empty] using [subst_framePrice,subst_blockWeight]
    exact le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)
  exact le_congr (frame_price _ _ _ _ _ _ _ hp hd (Order.zero_lt_of_eq_succ full)).eqSymm
    (.eqRefl _) (le_refl _)

theorem network_height (p D S m J U M K A B E N r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (inst2 (oB networkMatrix) s (pairT N (networkData p D S m J U M K A B E N r)))
      (inst2 (oB siteMatrix) s (pairT (r+r) (siteData p J M K A B E N r))) := by
  refine le_congr (oB_at networkMatrix s N _).eqSymm
    ((edge_exchange p J (entry M s) (entry K s) (oppositeList M A B s r) (oppositeList K A B s r)
      (incidentFlags r) (incidentExponents E r) N (r+r)).eqTrans (site_fees_at _ _ _ _ _ _ _ _ _ _).eqSymm) ?_
  apply sum_le_params
  ipra_enter [_hi] with [hp,hd] using [Fermat.subst_prime,subst_networkData,subst_edgeData,
    subst_oppositeList,subst_incidentFlags,subst_incidentExponents]
  ipra_rw [network_at,height_bill_at]
  unfold networkFrame
  exact mul_le_mul_right _ (price_bound _ _ _ _ _ _ _ hp hd)

theorem network_bound (p D S m J U M K A B E N r Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r) :
    Γ ⊢[PRAAx] le (networkCosts p D S m J U M K A B E N r Q) (directedFees p J M K A B E N r Q) := by
  refine le_congr (.eqRefl _) (incidence_sum p J M K A B E N r Q perm limited) ?_
  apply sum_le_params
  ipra_enter [_hs] with [hp,hd] using [Fermat.subst_prime,subst_networkData,subst_siteData]
  exact network_height _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd

#print axioms network_at
#print axioms network_height
#print axioms network_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
