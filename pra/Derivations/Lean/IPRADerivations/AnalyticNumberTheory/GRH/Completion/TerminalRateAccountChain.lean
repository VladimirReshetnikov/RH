import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateChainBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountTests

/-! Use the discriminant for the sample's harmonic schedule and take the full computed margin. The three credit reductions preserve the sample's own rank, bill and allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalRateChainBalance (margin)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B D r v τ d : PTm 1) (z : Chart) (a : Arch)

def countedChainBalance :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let cost := (bill z o a (denominator s x t B) c).total z.auxiliary
  let target := TerminalRateResidual.allowance s x t B r v τ d
  TerminalRateChainBalance.test s t B D c.mesh c.horizon r cost target
    (margin s x t B D c.mesh c.horizon)

theorem of_counted_chain
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (pay : Γ ⊢[PRAAx] countedChainBalance s t B D r v τ d z a) :
    let x := cutoffCoordinate
    Γ ⊢[PRAAx] countedBalance s x t B (level s x t D) D r v τ d z a := by
  intro x
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let e := demand z o r (denominator s x t B)
  let N := z.extent o
  let cost := (bill z o a (denominator s x t B) c).total z.auxiliary
  let target := TerminalRateResidual.allowance s x t B r v τ d
  have dir := TerminalRateChainBalance.reduce s t B D e N r cost target
    (margin s x t B D c.mesh c.horizon) left sources large div hB bounds (le_refl _) pay
  have arch := TerminalRateDirectionBalance.reduce s t B D e N r cost target
    left sources large div hB bounds dir
  exact TerminalRateArchSchedule.reduce s t B D e N r cost target left sources large div hB bounds arch

def chainBalance := countedChainBalance s t B D r v (SpreadGreedyScalar.translates s cutoffCoordinate t B v d) d z a

theorem of_chain
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (pay : Γ ⊢[PRAAx] chainBalance s t B D r v d z a) :
    let x := cutoffCoordinate
    Γ ⊢[PRAAx] balance s x t B (level s x t D) D r v d z a :=
  of_counted_chain s t B D r v (SpreadGreedyScalar.translates s cutoffCoordinate t B v d) d z a
    left sources large div hB bounds pay

#print axioms of_counted_chain
#print axioms of_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
