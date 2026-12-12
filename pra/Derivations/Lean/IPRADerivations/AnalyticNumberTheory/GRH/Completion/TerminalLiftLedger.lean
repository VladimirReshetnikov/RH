import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSettled
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProjectedColumn

/-! Isolate the payments still needed for the long volume, index,
width and multiplier once the lift programs use the selected price. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLedger

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (loss)
open TerminalLiftSettled (actual)
open TerminalLocalHeight (Budget)
open TerminalOrbitComparison (Columns)
open TerminalRateDirection (amount)
open TerminalRateVolumeBalance (index)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (t B D M L : PTm 1) (a : Columns) (b : Budget) (A : PTm 1)

def remaining :=
  let x := cutoffCoordinate
  let p := actual s x t B D M L
  let z := data s x t B (level s x t D)
  let ℓ := TerminalAmountReserve.level s x t B
  let Δ := amount s x t B D M L
  let W := fact z.far*p.E*p.F
  zle (ZT.ofNat W*b.volume+ZT.ofNat (p.H*a.target*p.k*z.rank*Δ))
    (ZT.ofNat (W*a.target*(ℓ+loss s x t B))) ⋏
  zle b.index (ZT.ofNat (index s t B a)) ⋏ le A a.target ⋏
  zle b.gamma (ZT.ofNat ℓ)

theorem projected (u : PTm 1)
    (h : Γ ⊢[PRAAx] (actual s cutoffCoordinate t B D M L).paid u)
    (h' : Γ ⊢[PRAAx] remaining s t B D M L a b A) :
    Γ ⊢[PRAAx] TerminalRateProjectedColumn.tests s t B D M L a b A
      (actual s cutoffCoordinate t B D M L).rate :=
  .andI h.andE₁ h'

#print axioms projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLedger
