import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantProduct

/-! Saturate both numerical orbit constraints. A common multiplier leaves room for taking powers of the same determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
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
open GammaEulerMesh (factorial_positive)
open TerminalJoinNearBound (baseLogDen baseLogNum base farCutoff far_cutoff_and_base)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B k : PTm 1)

def factor := rankFactor (farCutoff s cutoffCoordinate t) (base s cutoffCoordinate t)
def rank := factor s t*(baseLogDen s cutoffCoordinate t B*k)
def width := (factor s t+one)*(baseLogDen s cutoffCoordinate t B*k)
def steps := num 3*(factor s t+one)*(baseLogNum s cutoffCoordinate t B*k)

theorem dimensions
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (hk : Γ ⊢[PRAAx] le one k) :
    let n := cutoffCoordinate
    let r := rank s t B k
    let v := width s t B k
    Γ ⊢[PRAAx] le one r ⋏ le r v ⋏ rankFraction s n t r v ⋏
      translateCount s n t B (steps s t B k) one v := by
  intro n r v
  have guards := far_cutoff_and_base s n t B sources.andE₁ sources.andE₂ large hB
  have pos := SpreadSelectionFamily.one_le_rank_factor _ _
    guards.andE₁ (le_trans (Common.one_le_succ (num 4)) guards.andE₂)
  have den : Γ ⊢[PRAAx] le one (baseLogDen s n t B) := factorial_positive _
  refine .andI (Common.one_le_mul _ _ pos (Common.one_le_mul _ _ den hk))
    (.andI (mul_le_mul_right _ (le_add_right _ _)) (.andI ?_ ?_))
  · unfold rankFraction
    ipra_le! using [r,v,rank,width,factor]
  · unfold translateCount
    ipra_le! using [v,width,steps]

#print axioms dimensions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
