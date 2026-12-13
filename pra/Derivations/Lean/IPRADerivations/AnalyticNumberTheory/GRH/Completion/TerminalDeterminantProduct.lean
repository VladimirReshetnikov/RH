import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSignedProducer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceCeiling

/-! A single cleared determinant inequality suffices at the computed volume halves. The only information used about the orbit is its rank fraction and translate count. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalAmountReserve (allowances error level)
open TerminalJoinNearBound (rankFraction translateCount shortPosHalf shortNegHalf
  near_scalar_at_short_halves)
open TerminalSignedProducer (difference)
open TerminalPlaceCeiling (top bottom)
open TerminalCompletionNormHeight (normHeightNumerator normHeightDenominator)

variable {Γ : List (Fm PTm 1)}

def product (T C D : PTm 1) (a : ZT 1) :=
  le (normHeightDenominator T C one one (bottom D one a))
    (normHeightNumerator T C one one (top D one a))

variable (s : Inputs) (t B r v τ d : PTm 1)

def target :=
  let n := cutoffCoordinate
  let vp := shortPosHalf s n t B r zero zero (error s n t B r)
  let vm := shortNegHalf s n t B r zero
  difference s n t B r v zero vp vm zero zero τ d

theorem scalar (T C D : PTm 1) (a : ZT 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (count : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ d v)
    (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] product T C D a) :
    let R := TerminalPlacePrice.mesh T C one D
    (Γ ⊢[PRAAx] TerminalPlaceSchedule.balance T C one D R (R*C) a (target s t B r v τ d)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t B) := by
  intro R pay
  let n := cutoffCoordinate
  let vp := shortPosHalf s n t B r zero zero (error s n t B r)
  let vm := shortNegHalf s n t B r zero
  have read := TerminalPlaceCeiling.fixed T C one one D a _ hd pay
  ipra_rcases allowances s n t B r sources.andE₁ sources.andE₂ large hB hr as ⟨he,reserve,lev⟩
  exact near_scalar_at_short_halves s n t B r v zero zero zero _ _ _ τ d
    sources.andE₁ sources.andE₂ large hB hr fit rank count reserve lev
    (TerminalSignedHeight.of_product T C one one _ _ D _ _ _ (level s n t B)
      r v zero _ vp vm zero zero _ _ (le_refl _) (le_refl _) read.andE₁ hd he bound read.andE₂)

#print axioms scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
