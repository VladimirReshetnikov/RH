import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelBits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRankBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTraceClasses

/-! # Class estimates at a certified ordinary level

The cofinal cutoff supplies the conductor and twist bounds. The
three level primes and the largest frame rank determine the rest
of the bit budget. The table may still have repeated labels. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.QBody (unitDual)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLiftKernel.Program (traceClasses trace_classes)
open TerminalNullChoice.Stage (liftRank lift_rank_bound)
open TerminalRateSelected (certified)
open Totient (phi)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (X t : PTm 1)

def levelClasses (G R A B : QBody) (F mask : PTm 2) (D N H U x i r : PTm 1) :=
  traceClasses G R A B F mask N H s.twist (conductor s.leftModulus X) U
    (modulus s X t D) x X i r

theorem certified_classes (G R A B : QBody) (F mask : PTm 2) (w D N H U x i r : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (cert : Γ ⊢[PRAAx] certified s X t w D)
    (rank : Γ ⊢[PRAAx] le U (two*liftRank X (nearRank X)))
    (metric : Γ ⊢[PRAAx] unitDual H (two*phi (conductor s.leftModulus X))) :
    Γ ⊢[PRAAx] levelClasses s X t G R A B F mask D N H U x i r := by
  ipra_rcases scale_bounds s X t srcF large as ⟨hx,hd,hf⟩
  have hp := (cofinal_cutoff_bounds s X t srcF srcG (le_trans (le_add_right _ _) large)).andE₂.andE₁
  have hu := le_trans rank (lift_rank_bound X (le_trans (by ipra_le!) hx))
  have hk := modulus_bits s X t w D srcF srcG large cert
  exact trace_classes G R A B F mask N H s.twist _ U _ x X i r hx hd hp hf hu hk metric

#print axioms certified_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
