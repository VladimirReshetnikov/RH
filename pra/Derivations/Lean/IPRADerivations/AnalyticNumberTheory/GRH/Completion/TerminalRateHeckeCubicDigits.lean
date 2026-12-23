import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCofinalMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadic
import IPRADerivations.Foundations.CubicQuotientLower

/-! # The upper cubic allowance pays the original binary estimate

The lower estimate uses only the original harmonic sum. Thus the
same digit count can be used at any positive mesh, without a new
projection estimate for the endpoint term. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Foundations.CubicQuotient (upper le_upper)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator exact_scale)

variable {Γ : List (Fm PTm 1)}

private theorem upper_of_scale (D T f m x b k L Z B ℓ : PTm 1)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le one k) (hz : Γ ⊢[PRAAx] le one Z)
    (hb : Γ ⊢[PRAAx] le one B)
    (scale : Γ ⊢[PRAAx] D*f*(x*b)*(L*L*L) ≐ ℓ*(Z*Z*Z)) :
    Γ ⊢[PRAAx] le (T*budget D one m k ℓ) (upper (T*f*x*b) L Z B m k) := by
  have low := budget_le D one m k ℓ (Common.one_le_mul _ _ (Common.one_le_mul _ _ hD hm) hk)
  refine le_upper _ _ _ _ _ _ _ hz hb hm hk ?_
  apply Common.mul_cancel_le hD
  ipra_le 𝔞 (T*Z*Z*Z)*sl low with 𝔞 T*natEq scale

theorem digits_le_upper (s : Inputs) (x t B p T : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    Γ ⊢[PRAAx] le (T*digits s x t B p)
      (upper (T*z.placeCount*x*z.base) z.baseLogNum z.baseLogDen B z.lifts z.rank) := by
  intro z
  have hD := (exact_scale s x t B srcF srcG large hB).andE₁
  have hk := (cofinal_rank_bounds s x t B p srcF srcG large hB).andE₁
  have far := far_cutoff_guards s x t srcF srcG large
  have logs := TerminalLogReserve.log_reserve B z.conductor z.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have hL := le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 99)) logs.andE₁) logs.andE₂
  exact upper_of_scale (denominator s x t B) T z.placeCount z.lifts x z.base z.rank z.baseLogNum z.baseLogDen
    B (TerminalAmountReserve.level s x t B) hD (pw_one_le Common.one_le_two _) hk logs.andE₁ hB
    (TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hB hL)

#print axioms digits_le_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
