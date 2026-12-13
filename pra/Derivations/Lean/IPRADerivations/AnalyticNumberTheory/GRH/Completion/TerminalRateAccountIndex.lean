import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountIndexRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCofinal

/-! The available translates pay for the actual sample index at its own discriminant and mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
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
open TerminalTraceGram (Data)
open TerminalIndexCofinal (copiesAt)
open TerminalRateVolumeBalance (indexAt)
open TerminalRateExactFees (fee)

variable {Γ : List (Fm PTm 1)}

theorem index_paid (s : Inputs) (t B D r v d : PTm 1) (a : Data 1)
    (L P τ h k : PTm 1) (g w : PTm 2)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] le one P)
    (fit : Γ ⊢[PRAAx] le (τ*k) (copiesAt s t B v d)) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let z := chart a L r o P τ h k g w
    let c := schedule s x t B p D r z
    Γ ⊢[PRAAx] zle (fee z o (denominator s x t B) c.mesh c.horizon z.index)
      (ZT.ofNat (indexAt s t B v d)) := by
  intro x p o z c
  exact TerminalIndexCofinal.paid_at s t B D (demand z o r (denominator s x t B))
    (z.extent o) v d z left right sources large div hB (Common.one_le_mul _ _ hm hp) bounds
    (chart_caps a L r o P τ h k _ g w (scale_positive s x t B p) fit)

#print axioms index_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
