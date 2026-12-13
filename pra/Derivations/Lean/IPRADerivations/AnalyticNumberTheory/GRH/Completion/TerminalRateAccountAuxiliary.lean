import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountFillingBits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeLog
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountLibrary

/-! The cubic level allowance covers the place count times the largest weight. Use this to pay the auxiliary columns independently of the selected rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainCofinalSource (data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator)
open TerminalLongFormBudget (rankFactor completionCost)
open TerminalAmountReserve (level)

variable {Γ : List (Fm PTm 1)}

def units (o : SourceData) := o.placeCount*(o.near*o.base)

theorem level_room (s : Inputs) (x t B p : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (denominator s x t B*units (data s x t B p)) (level s x t B) := by
  let z := data s x t B p
  let D := denominator s x t B
  let L := z.baseLogNum
  let U := z.baseLogDen
  ipra_rcases far_cutoff_guards s x t srcF srcG large as ⟨hN,hq,supported⟩
  have logs := TerminalLogReserve.log_reserve B z.conductor z.far hB hq hN supported
  have hu : Γ ⊢[PRAAx] le one U := logs.andE₁
  have many : Γ ⊢[PRAAx] le (num 100*U) L := logs.andE₂
  have h : Γ ⊢[PRAAx] le U L := le_trans (by ipra_le!) many
  have scale := TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hB (le_trans hu h)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hu hu) hu)
  change Γ ⊢[PRAAx] le (U*U*U*(D*(z.placeCount*(x*z.base)))) _
  exact le_congr (by ipra_ring)
    (scale.eqTrans (mul_comm _ _))
    (mul_le_mul_left (D*z.placeCount*(x*z.base)) (Common.mul_le_mul (Common.mul_le_mul h h) h))

theorem completion (o : SourceData) (S q l r v D ℓ : PTm 1) (g : Exponents) (finite : ZT 1)
    (room : Γ ⊢[PRAAx] le (D*units o) ℓ)
    (width : Γ ⊢[PRAAx] le (bits S q l+g.growth) (rankFactor o.far o.base*units o+g.decay))
    (height : Γ ⊢[PRAAx] zle finite (ZT.ofNat ℓ)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus v r)*(short D S q l+(g.price D+finite)))
      (ZT.ofNat (completionCost o.far o.base ℓ r v)) := by
  have norm := mul_le_mul_left D (le_trans (add_le_add_right _ (bits_bound S q l)) width)
  unfold short Exponents.price completionCost
  ipra_zle 𝔞 (monus v r)*sl norm + 𝔞 (monus v r)*zsl height +
    𝔞 (rankFactor o.far o.base*monus v r)*sl room

#print axioms level_room
#print axioms completion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
