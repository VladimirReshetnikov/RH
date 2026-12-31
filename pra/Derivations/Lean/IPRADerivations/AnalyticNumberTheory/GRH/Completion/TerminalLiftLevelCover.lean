import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLevelCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMaximalCover

/-! # Principal class representatives at the certified three-prime level

D bounds the support of the local descriptions. The level modulus
is computed independently from the certificate with parameters w,J. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open OrdinaryMovingTrace (principalCover principal_cover)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNullChoice.Stage (liftRank)
open TerminalRateSelected (certified)

theorem principal_classes {Γ : List (Fm PTm 1)} (s : Inputs) (X t : PTm 1)
    (Y L mask : PTm 2) (w J N U D x i : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (cert : Γ ⊢[PRAAx] certified s X t w J)
    (rank : Γ ⊢[PRAAx] le U (two*liftRank X (nearRank X))) :
    Γ ⊢[PRAAx] principalCover Y L mask N s.twist X U D (modulus s X t J) x i := by
  ipra_rcases ordinary_bounds s X t U orig srcF srcG large rank as ⟨hx,hd,hp,hf,hu⟩
  exact principal_cover Y L mask N s.twist X U D (modulus s X t J) x i res hx hd hp hf hu
    (modulus_bits s X t w J srcF srcG large cert)

theorem principal_classes_closed (s : Inputs) (X t : PTm 1)
    (Y L mask : PTm 2) (w J N U D x i : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ certified s X t w J ⟶
        le U (two*liftRank X (nearRank X)) ⟶
        principalCover Y L mask N s.twist X U D (modulus s X t J) x i) := by
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,srcG,large,cert,rank]
  exact principal_classes s X t Y L mask w J N U D x i orig res srcF srcG large cert rank

#print axioms principal_classes
#print axioms principal_classes_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
