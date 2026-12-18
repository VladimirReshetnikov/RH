import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateExactFees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDirection

/-! # The signed height at the actual volume scale

The power and degree used to clear the embedding sum are arbitrary
positive numbers. Apply the signed ceiling only after all lifts have
been charged. Its unit error is already included in the level budget. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedPrimeHeight (Scale bound rounded)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalEmbeddingSource (fees)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open TerminalRateExactFees (Arch)

variable {Γ : List (Fm PTm 1)}

def scale (o : SourceData) (z : Chart) (K E M L : PTm 1) : Scale :=
  ⟨K, fact o.far*E, fact L, z.clearing, z.extent o, column M L⟩

def volumeRow (z : Chart) := fees z.volume one z.degree

theorem chain (o : SourceData) (z : Chart) (a : Arch) (K E M L v : PTm 1) (h : ZT 1)
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power) :
    let T := fact o.far*E*fact L
    let b := TerminalRateExactFees.budget a z o K M L
    (Γ ⊢[PRAAx] bound (scale o z K E M L) a.volume (volumeRow z)
      (ZT.ofNat v*(ZT.ofNat (T*o.base)+ZT.ofNat o.lifts*h))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*(b.volume-ZT.ofNat one))
      (ZT.ofNat (K*v)*(ZT.ofNat (T*o.base)+ZT.ofNat o.lifts*h))) := by
  intro T b price
  have hc : Γ ⊢[PRAAx] le one z.clearing := Common.one_le_mul _ _ degree power
  have payment := rounded (s := scale o z K E M L) hc (factorial_positive L) price
  change Γ ⊢[PRAAx] zle (ZT.ofNat T*(b.volume-ZT.ofNat one))
    (ZT.ofNat K*(ZT.ofNat v*(ZT.ofNat (T*o.base)+ZT.ofNat o.lifts*h))) at payment
  ipra_zle zsl payment

theorem volume_of_height (s : Inputs) (x t B D M L v : PTm 1) (z : Chart) (a : Arch)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hv : Γ ⊢[PRAAx] le one v)
    (degree : Γ ⊢[PRAAx] le one z.degree) (power : Γ ⊢[PRAAx] le one z.power) :
    let o := data s x t B (level s x t D)
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact L
    let ℓ := TerminalAmountReserve.level s x t B
    let Δ := amount s x t B D M L
    let β := budget K T o.lifts o.rank ℓ
    let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) o.rank β Δ
    let b := TerminalRateExactFees.budget a z o K M L
    (Γ ⊢[PRAAx] bound (scale o z K E M L) a.volume (volumeRow z)
      (ZT.ofNat v*(ZT.ofNat (T*o.base)+ZT.ofNat o.lifts*h))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*o.rank*Δ))
      (ZT.ofNat (T*v*(ℓ+loss s x t B)))) := by
  intro o K E T ℓ Δ β h b price
  exact volume s x t B (level s x t D) T v Δ b.volume right srcF srcG large hB hv
    (chain o z a K E M L v h degree power price)

#print axioms chain
#print axioms volume_of_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
