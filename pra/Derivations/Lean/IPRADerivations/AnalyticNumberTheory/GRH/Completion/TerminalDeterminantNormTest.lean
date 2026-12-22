import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNorm

/-! One nonzero rational, a local valuation inequality below a finite bound and an upper bound on the same powered rational suffice for the scalar estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction translateCount)
open TerminalRateClearing (denominator)
open TerminalRateSchedule (window)
open TerminalSourceCredit (count)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)
open TerminalSignedHeight (support)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B I r v τ : PTm 1) (R : ZB) (q S : PTm 1)

def normAt (observed : ZT 1) :=
  let x := cutoffCoordinate
  let z := data s x t B (TerminalGainArchCofinal.level s x t I)
  let N := count z+succ (denominatorOf q)
  nonzero q ⋏ localBounds (copiesAt z r) R q S N (var 0) ⋏
    powerBound q S (denominator s x t B) observed

def normTest :=
  normAt s t B I r R q S (correctedVolume s t B I r v τ R (succ (denominatorOf q)))

theorem scalar_of_norm_price (observed : ZT 1) (k : ℕ)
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
    (witness : Γ ⊢[PRAAx] normAt s t B I r R q S observed)
    (allow : Γ ⊢[PRAAx] zle observed (increased s t B r
      (correctedVolume s t B I r v τ R (succ (denominatorOf q))) k)) :
    Γ ⊢[PRAAx] scalarPrice s t B k := by
  let x := cutoffCoordinate
  let z := data s x t B (TerminalGainArchCofinal.level s x t I)
  let extra := succ (denominatorOf q)
  let N := count z+extra
  dsimp only [normAt] at witness
  ipra_rcases witness as ⟨nz,finite,arch⟩
  have prod := of_norm z R r q S N (denominator s x t B) observed
    (le_add_left _ _) nz finite arch
  exact of_corrections_price s t B I r v τ R extra (support q S N) observed k
    left right sources large div hB bounds win hr fit rank steps (le_add_left _ _) prod allow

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
    Γ ⊢[PRAAx] scalarAtCutoff s t B :=
  scalar_of_norm_price s t B I r v τ R q S _ 1 left right sources large div hB bounds win hr fit
    rank steps witness (le_increased _ _ _ _ _ _)

#print axioms scalar_of_norm_price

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
