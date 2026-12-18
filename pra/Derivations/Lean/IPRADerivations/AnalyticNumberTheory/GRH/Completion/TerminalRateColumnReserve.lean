import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeReserve

/-! Convert the cubic allowance to an integer price per input column.
The estimate uses just one of the three logarithm factors. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateColumnReserve

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalAmountReserve (level)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

private theorem reserve (K ℓ f a L Z : PTm 1)
    (hz : Γ ⊢[PRAAx] le one Z) (h : Γ ⊢[PRAAx] le (num 100*Z) L)
    (eq : Γ ⊢[PRAAx] K*f*a*(L*L*L) ≐ ℓ*(Z*Z*Z)) :
    Γ ⊢[PRAAx] le (K*(num 100*f*a)) ℓ := by
  have low := le_trans (show Γ ⊢[PRAAx] le Z (num 100*Z) by ipra_le!) h
  have cube := le_mul_mono (le_mul_mono h low) low
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hz hz) hz)
  exact le_congr (by ipra_ring) (eq.eqTrans (mul_comm _ _)) (mul_le_mul_left (K*f*a) cube)

theorem cofinal (s : Inputs) (x t B p : PTm 1) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    let o := data s x t B p
    let K := denominator s x t B
    Γ ⊢[PRAAx] le (K*(num 100*o.placeCount*(x*o.base))) (level s x t B) := by
  intro o K
  have far := far_cutoff_guards s x t srcF srcG large
  have logs := TerminalLogReserve.log_reserve B o.conductor o.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have hL : Γ ⊢[PRAAx] le one o.baseLogNum :=
    le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 99)) logs.andE₁) logs.andE₂
  exact reserve K (level s x t B) o.placeCount (x*o.base) o.baseLogNum o.baseLogDen
    logs.andE₁ logs.andE₂ (TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hB hL)

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateColumnReserve
