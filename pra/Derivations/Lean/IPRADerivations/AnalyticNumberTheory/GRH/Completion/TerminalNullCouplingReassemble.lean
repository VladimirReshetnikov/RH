import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingEvaluation

/-! Reassemble all output labels before evaluating the row at its shared source coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paired_reassemble (p F S H M d N Q b m s t r k z l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (hs : Γ ⊢[PRAAx] lt s Q) (ht : Γ ⊢[PRAAx] lt t Q)
    (hr : Γ ⊢[PRAAx] lt r b) (hk : Γ ⊢[PRAAx] lt k d) :
    let q := pw p (succ H)
    let X := assignment q F M d N z (volume Q b m)
    Γ ⊢[PRAAx] rem (ap2 (sumF (oB labelGrid)) (pw (succ d) N)
      (pairT m (productData p F S H M d N b m s t r k z l))) q ≐ rem (sourceRow p F S H X b m s t r k l) q := by
  intro q X
  have hq := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  refine (congrAp2 remF (fubini labelGrid (pw (succ d) N) m _) (.eqRefl q)).eqTrans ?_
  unfold sourceRow X q
  refine rem_sum_congr _ _ _ _ _ hq ?_
  ipra_enter [ha] with [hp,hl,hs,ht,hr,hk,hq] using
    [subst_prime,subst_productData,subst_sourcePairData,subst_assignment,subst_volume,pw]
  ipra_scope a sh Δ shifting [p,F,S,H,M,d,N,Q,b,m,s,t,r,k,z,l]
  refine (congrAp2 remF (label_by_source p' F' S' H' M' d' N' b' m' s' t' r' k' z' l' a _)
    (.eqRefl _)).eqTrans ?_
  have val := paired_at_source p' F' S' H' M' d' N' Q' b' m' s' t' r' k' z' l' a hp hl hs ht hr ha hk
  exact (rem_eq_of_eq_rem hq val.eqSymm).eqSymm.eqTrans
    (congrAp2 remF (source_pair_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms paired_reassemble

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
