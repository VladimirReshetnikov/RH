import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountAuxiliary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountGram

/-! Use the cofinal fee estimate on the two scalar rows. One copy is available for gamma and one per column for the volume. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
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
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open TerminalJoinNearBound (loss)
open TerminalLongFormBudget (completionCost)
open TerminalRateDiagramLower (main)
open TerminalRateDirection (amount)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalLongFormBudget (rankFactor)
open TerminalIndexLossFee (caps)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)}

def corrections (z : Chart) (o : SourceData) (v : PTm 1) :=
  caps {z with index := z.gamma} o one ⋏ caps {z with index := z.volume} o v

def row (o : SourceData) (P T : PTm 1) : PTm 2 :=
  TerminalIndexTable.flat o P T (var 1)

theorem assigned_rows (z : Chart) (o : SourceData) (v : PTm 1)
    (hs : Γ ⊢[PRAAx] le one (TerminalSourceGain.scale o))
    (hg : z.gamma = TerminalIndexTable.table o z.power one)
    (hv : z.volume = TerminalIndexTable.table o z.power v) :
    Γ ⊢[PRAAx] corrections z o v := by
  unfold corrections
  rw [hg,hv]
  exact .andI (TerminalIndexTable.assigned o z.power one z.degree (z.extent o) hs)
    (TerminalIndexTable.assigned o z.power v z.degree (z.extent o) hs)

theorem corrections_paid (s : Inputs) (t B D r v : PTm 1) (z : Chart)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hz : Γ ⊢[PRAAx] le one z.clearing) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    (Γ ⊢[PRAAx] corrections z o v) →
    (Γ ⊢[PRAAx] zle (fee z o K c.mesh c.horizon z.gamma) (ZT.ofNat ℓ) ⋏
      zle (fee z o K c.mesh c.horizon z.volume) (ZT.ofNat (v*ℓ))) := by
  intro x p o c K ℓ h
  have paid (R : ZB) (T : PTm 1) :=
    TerminalIndexCofinal.paid_copies (Γ := Γ) s t B D (demand z o r K) (z.extent o)
      T {z with index := R} left right sources large div hB hz bounds
  refine .andI ?_ (paid z.volume v h.andE₂)
  have g : Γ ⊢[PRAAx] zle (fee z o K c.mesh c.horizon z.gamma) (ZT.ofNat (one*ℓ)) :=
    paid z.gamma one h.andE₁
  ipra_zle zsl g with -natEq (one_mul (Γ := Γ) ℓ)

theorem long_of_decay (S E F K v m k Δ ℓ W : PTm 1) (e : Exponents) (finite : ZT 1)
    (credit : Γ ⊢[PRAAx] le (S*E*F*(K*e.growth)+K*v*m*k*Δ) (S*E*F*(K*e.decay+v*W)))
    (price : Γ ⊢[PRAAx] zle finite (ZT.ofNat (v*ℓ))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S*E*F)*(e.price K+finite)+ZT.ofNat (K*v*m*k*Δ))
      (ZT.ofNat (S*E*F*v*(ℓ+W))) := by
  unfold Exponents.price
  ipra_zle sl credit + 𝔞 (S*E*F)*zsl price

#print axioms assigned_rows
#print axioms corrections_paid
#print axioms long_of_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
