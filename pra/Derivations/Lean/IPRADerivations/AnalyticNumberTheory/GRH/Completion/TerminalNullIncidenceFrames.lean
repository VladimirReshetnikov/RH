import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidenceSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgeDiagram

/-! All frame prices on all sites are paid by one deduction per directed
edge. F stores the pairing matrices by site, then by height and by
column. These matrices can vary independently. -/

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

def siteFrameCost (p D S F J M K A B E N r s : PTm n) :=
  frameTotal p D S (entry F s) J (entry M s) (entry K s)
    (oppositeList M A B s r) (oppositeList K A B s r)
    (incidentFlags r) (incidentExponents E r) N (r+r)

ipra_subst siteFrameCost [subst_frameTotal,subst_oppositeList,subst_incidentFlags,subst_incidentExponents]

def siteFrameData (p D S F J M K A B E N r : PTm n) :=
  pairT (siteData p J M K A B E N r) (pairT D (pairT S F))

ipra_subst siteFrameData [subst_siteData]

def siteFrameBody : PTm 2 :=
  let z := fstT (var 1)
  let w := sndT (var 1)
  let p := fstT (fstT z)
  let m := sndT (fstT z)
  let b := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  siteFrameCost (fstT p) (fstT w) (fstT (sndT w)) (sndT (sndT w)) (sndT p)
    (fstT m) (sndT m) (fstT b) (sndT b) (fstT e) (sndT e) (sndT (sndT (sndT z))) (var 0)

def allFrameCosts (p D S F J M K A B E N r Q : PTm n) :=
  ap2 (sumF siteFrameBody) Q (siteFrameData p D S F J M K A B E N r)

ipra_subst allFrameCosts [subst_siteFrameData]

theorem site_frame_at (p D S F J M K A B E N r s : PTm n) :
    Γ ⊢[PRAAx] inst2 siteFrameBody s (siteFrameData p D S F J M K A B E N r) ≐
      siteFrameCost p D S F J M K A B E N r s := by
  ipra_eval [siteFrameBody,siteFrameData,siteData,subst_siteFrameCost]

variable (p D S F J M K A B E N r Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)

include hp hd perm limited

theorem all_frames_le :
    Γ ⊢[PRAAx] le (allFrameCosts p D S F J M K A B E N r Q) (directedFees p J M K A B E N r Q) := by
  refine le_congr (.eqRefl _) (incidence_sum p J M K A B E N r Q perm limited) ?_
  apply sum_le_params
  ipra_enter [_hs] with [hp,hd] using [Fermat.subst_prime,subst_siteFrameData,subst_siteData]
  ipra_rw [site_frame_at,site_fees_at]
  unfold siteFrameCost
  exact frame_total_le _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd

theorem all_frames_eq
    (live : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      entry (entry (Syn.shift K) (var 0)) zero ≐ zero)) :
    Γ ⊢[PRAAx] allFrameCosts p D S F J M K A B E N r Q ≐ directedFees p J M K A B E N r Q := by
  refine .eqTrans ?_ (incidence_sum p J M K A B E N r Q perm limited)
  apply sum_congr_bounded
  ipra_enter [hs] with [hp,hd] using [Fermat.subst_prime,subst_siteFrameData,subst_siteData]
  ipra_rw [site_frame_at,site_fees_at]
  unfold siteFrameCost
  exact frame_total_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd (live.allOpen.wk.impE hs)

#print axioms site_frame_at
#print axioms all_frames_le
#print axioms all_frames_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
