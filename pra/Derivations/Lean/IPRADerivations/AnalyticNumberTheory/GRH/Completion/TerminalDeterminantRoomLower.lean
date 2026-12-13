import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomCubic

/-! Pay the short auxiliary terms and still allow half a level unit
per original column. At the prescribed coefficient scale this covers
500000 copies of the place count times the largest weight per column,
uniformly in the difference between width and rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalAmountReserve (level)
open TerminalRateAccount (units)
open TerminalLongFormBudget (rankFactor)
open TerminalJoinNearBound (rankFraction)

variable {Γ : List (Fm PTm 1)}

theorem half_level (K r v ℓ w e : PTm 1)
    (rv : Γ ⊢[PRAAx] le r v) (fit : Γ ⊢[PRAAx] le (K*v) ((K+one)*r))
    (hk : Γ ⊢[PRAAx] le two K) (small : Γ ⊢[PRAAx] le (num 4*w) ℓ)
    (half : Γ ⊢[PRAAx] le (two*e) ℓ) :
    Γ ⊢[PRAAx] le (monus v r*(K*w+ℓ)+v*e) (v*ℓ) := by
  have split := eq_add_of_le rv
  have gap : Γ ⊢[PRAAx] le (K*monus v r) r := by
    ipra_le sl fit with 𝔞 K*natEq split
  have pair := le_trans (mul_le_mul_right (monus v r) hk) gap
  apply Common.mul_cancel_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two)
  ipra_le 𝔞 (two*v)*sl half + 𝔞 r*sl small + 𝔞 (num 4*w)*sl gap + 𝔞 ℓ*sl pair
    with 𝔞 (two*ℓ)*natEq split

theorem lower_terms (s : Inputs) (x t B p r v : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (rv : Γ ⊢[PRAAx] le r v) (fit : Γ ⊢[PRAAx] rankFraction s x t r v) :
    let z := data s x t B p
    let K := rankFactor z.far z.base
    let D := denominator s x t B
    let w := D*units z
    let ℓ := level s x t B
    Γ ⊢[PRAAx] le (monus v r*(K*w+ℓ)+v*(num 500000*w)) (v*ℓ) := by
  intro z K D w ℓ
  have big : Γ ⊢[PRAAx] le (num 1000000*w) ℓ := cubic_room s x t B p right srcF srcG large hB
  have small := le_trans (mul_le_mul_right w
    (show Γ ⊢[PRAAx] le (num 4) (num 1000000) by ipra_le!)) big
  exact half_level K r v ℓ w _ rv fit (two_le_factor s x t B p srcF srcG large hB) small
    (le_congr (by ipra_ring) (.eqRefl _) big)

#print axioms half_level
#print axioms lower_terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
