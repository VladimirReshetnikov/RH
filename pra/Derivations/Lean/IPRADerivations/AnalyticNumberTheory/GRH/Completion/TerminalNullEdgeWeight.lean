import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgePrices

/-! For a fixed height, count the selected forms in each price block and
sum their weights over the actual incident edges. Both endpoints use
the source orientation when evaluating the two choices. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open TerminalNullChoice (oneAtSource lowAtSource sourceCount partnerCount source_weight partner_weight
  subst_oneAtSource subst_lowAtSource subst_sourceCount subst_partnerCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceFee (p J e M M' K K' N h : PTm n) :=
  let q := pw p e
  pw p (monus J e)*sourceCount (oneAtSource q M M' K K' N) (lowAtSource q K K' N) M h

def partnerFee (p J e M M' K K' N h : PTm n) :=
  let q := pw p e
  pw p J*partnerCount (oneAtSource q M M' K K' N) (lowAtSource q K K' N) M' h

def edgeFee (p J M K M' K' t e h N : PTm n) :=
  sel (eqb t zero) (sourceFee p J e M M' K K' N h) (partnerFee p J e M' M K' K N h)

ipra_subst sourceFee [subst_oneAtSource,subst_lowAtSource,subst_sourceCount]
ipra_subst partnerFee [subst_oneAtSource,subst_lowAtSource,subst_partnerCount]
ipra_subst edgeFee [sel,subst_sourceFee,subst_partnerFee]

theorem edge_fee (p J M K M' K' t e h N : PTm n) :
    Γ ⊢[PRAAx] weight (edgeBlock p J M K M' K' t e h N) (succ h) ≐
      edgeFee p J M K M' K' t e h N := by
  unfold edgeBlock edgeFee
  ipra_cases (eq_or_ne t zero) as [s,b]
  · ipra_rw [sel_one (eqb_of_eq s),sel_one (eqb_of_eq s)] using [subst_weight]
    exact source_weight _ _ _ _ _
  ipra_rw [sel_zero (eqb_of_ne b),sel_zero (eqb_of_ne b)] using [subst_weight]
  exact partner_weight _ _ _ _ _

def feeBody : PTm 2 :=
  let h := fstT (var 1)
  let u := var 0
  let z := sndT (var 1)
  let a := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let t := fstT (sndT (sndT z))
  let N := sndT (sndT (sndT z))
  edgeFee (fstT a) (sndT a) (fstT b) (sndT b) (entry (fstT c) u) (entry (sndT c) u)
    (entry (fstT t) u) (entry (sndT t) u) h N

def feeSum (p J M K Ms Ks T E h N L : PTm n) :=
  ap2 (sumF feeBody) L (pairT h (edgeData p J M K Ms Ks T E N))

ipra_subst feeSum [subst_edgeData]

theorem fee_at (p J M K Ms Ks T E h N u : PTm n) :
    Γ ⊢[PRAAx] inst2 feeBody u (pairT h (edgeData p J M K Ms Ks T E N)) ≐
      edgeFee p J M K (entry Ms u) (entry Ks u) (entry T u) (entry E u) h N := by
  ipra_eval [feeBody,edgeData,subst_edgeFee]

theorem block_at (h B u : PTm n) :
    Γ ⊢[PRAAx] inst2 blockBody u (pairT h B) ≐ weight (entry B u) (succ h) := by
  ipra_eval [blockBody,subst_weight]

theorem block_weight_fees (p J M K Ms Ks T E h N L : PTm n) :
    Γ ⊢[PRAAx] blockWeight h (edgePrices p J M K Ms Ks T E h N L) L ≐
      feeSum p J M K Ms Ks T E h N L := by
  apply sum_congr_bounded
  ipra_enter [hu] using [subst_edgeData,subst_edgePrices]
  ipra_scope u sh Δ shifting [p,J,M,K,Ms,Ks,T,E,h,N,L]
  ipra_rw [block_at,edge_prices_at p' J' M' K' Ms' Ks' T' E' h' N' L' u hu,fee_at]
    using [subst_weight]
  exact edge_fee _ _ _ _ _ _ _ _ _ _

#print axioms edge_fee
#print axioms fee_at
#print axioms block_at
#print axioms block_weight_fees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
