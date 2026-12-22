import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNorm

/-! One nonzero rational, a local valuation inequality below a finite bound and an upper bound on the same powered rational suffice for the scalar estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalCorrectedPrice (capsAt cost demandAt at_extended)
open TerminalGainCofinalSource (data)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalJoinNearBound (rankFraction translateCount)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateExactFees (ceil bounds)
open TerminalRateSchedule (price scheduled window)
open TerminalSourceCredit (count)
open TerminalSourceMeshPrice (check)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)
open TerminalSignedHeight (support)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B I r v τ : PTm 1) (R : ZB) (q S : PTm 1)

def normTest :=
  let x := cutoffCoordinate
  let z := data s x t B (TerminalGainArchCofinal.level s x t I)
  let N := count z+succ (denominatorOf q)
  let u := correctedVolume s t B I r v τ R (succ (denominatorOf q))
  nonzero q ⋏ localBounds (copiesAt z r) R q S N (var 0) ⋏
    powerBound q S (denominator s x t B) u

theorem scalar_of_norm_ten
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ one v)
    (witness : Γ ⊢[PRAAx] normTest s t B I r v τ R q S) :
    Γ ⊢[PRAAx] scalarAtCutoff s t B := by
  let x := cutoffCoordinate
  let z := data s x t B (TerminalGainArchCofinal.level s x t I)
  let extra := succ (denominatorOf q)
  let N := count z+extra
  dsimp only [normTest] at witness
  ipra_rcases witness as ⟨nz,finite,arch⟩
  have prod := of_norm z R r q S N (denominator s x t B) (correctedVolume s t B I r v τ R extra)
    (le_add_left _ _) nz finite arch
  exact of_corrections_ten s t B I r v τ R extra (support q S N) left right sources large div hB
    bounds win hr fit rank steps (le_add_left _ _) prod

theorem scalar_of_norm
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ one v)
    (witness : Γ ⊢[PRAAx] normTest s t B I r v τ R q S) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t B := by
  exact ScalarElevenCofinal.scalar11_of_scalar s t B
    (scalar_of_norm_ten s t B I r v τ R q S left right sources
      large div hB bounds win hr fit rank steps witness)

#print axioms scalar_of_norm_ten
#print axioms scalar_of_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
