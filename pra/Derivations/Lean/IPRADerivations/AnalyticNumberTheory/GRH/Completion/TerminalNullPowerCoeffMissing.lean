import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerProductColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAbsent

/-! A missing partner digit gives zero in the integer sum, even before reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open MinorSubst (address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem missing_partner (p F S H M d N b m s t r k j l v : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (hv : Γ ⊢[PRAAx] lt v N)
    (z : Γ ⊢[PRAAx] entry (degreeCounts (succ d) j N) v ≐ zero) :
    Γ ⊢[PRAAx] columnBlock p F S H M d N b m s t r k j l v ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_ha] with [hk,hv,z] using [subst_columnData,subst_entry,subst_degreeCounts]
  ipra_scope a sh Δ shifting [p,F,S,H,M,d,N,b,m,s,t,r,k,v,j,l]
  refine (column_body_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact partner_absent p' F' S' H' M' d' N' (address b' m' s' r' a)
    (address b' m' t' r' a) k' v' j' l' hk hv z

#print axioms missing_partner

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
