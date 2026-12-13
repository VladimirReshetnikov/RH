import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountAuxiliary

/-! Retain all three factors of 100 in the arithmetic logarithm bound.
One level unit pays a million copies of the place count times the
largest weight, at the exact common clearing denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1130000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalAmountReserve (level)
open TerminalRateAccount (units)
open TerminalLongFormBudget (rankFactor)
open TerminalJoinNearBound (far_cutoff_and_base)

variable {Γ : List (Fm PTm 1)}

theorem cubic_room (s : Inputs) (x t B p : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    let D := denominator s x t B
    Γ ⊢[PRAAx] le (num 1000000*(D*units z)) (level s x t B) := by
  intro z D
  let L := z.baseLogNum
  let Z := z.baseLogDen
  ipra_rcases far_cutoff_guards s x t srcF srcG large as ⟨hN,hq,supported⟩
  have logs := TerminalLogReserve.log_reserve B z.conductor z.far hB hq hN supported
  have hz : Γ ⊢[PRAAx] le one Z := logs.andE₁
  have many : Γ ⊢[PRAAx] le (num 100*Z) L := logs.andE₂
  have h : Γ ⊢[PRAAx] le Z L := le_trans (by ipra_le!) many
  have scale := TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hB (le_trans hz h)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hz hz) hz)
  change Γ ⊢[PRAAx] le (Z*Z*Z*(num 1000000*(D*(z.placeCount*(x*z.base))))) _
  exact le_congr (by ipra_ring) (scale.eqTrans (mul_comm _ _))
    (mul_le_mul_left (D*z.placeCount*(x*z.base)) (Common.mul_le_mul (Common.mul_le_mul many many) many))

theorem two_le_factor (s : Inputs) (x t B p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    Γ ⊢[PRAAx] le two (rankFactor z.far z.base) := by
  intro z
  have guards := far_cutoff_and_base s x t B srcF srcG large hB
  have hf : Γ ⊢[PRAAx] le one z.far := guards.andE₁
  have hb : Γ ⊢[PRAAx] le one z.base := le_trans (by ipra_pos) guards.andE₂
  have h := Common.one_le_mul _ _ (Common.one_le_mul _ _ hf hf) hb
  unfold rankFactor
  ipra_le 𝔞 two*sl h

#print axioms cubic_room
#print axioms two_le_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
