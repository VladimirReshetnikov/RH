import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCenteredPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateLevelPayment

/-! # Retain 1999/2000 of the loss for the signed prime estimate

The remaining fraction covers the full level slack. The resulting
sufficient estimate has no discriminant or level terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainScalarObservations (gainAmount)
open TerminalJoinNearBound (loss)
open TerminalRateClassChange (meanError levelSlack)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

theorem reserve_level (K S E F m a w q Z f base G d R gp gn ℓ : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q)
    (slack : Γ ⊢[PRAAx] le (num 20*(K*R)) (E*F*ℓ))
    (reserve : Γ ⊢[PRAAx] le (num 100*ℓ) w)
    (price : Γ ⊢[PRAAx] le (K*num 2000*m*base*gp)
      (K*num 2000*m*base*gn+q*Z*S*F*(num 1999*w))) :
    Γ ⊢[PRAAx] remainderBalance K S E F m a w q Z f base G d R gp gn := by
  unfold remainderBalance
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 1999))
  have extra := zero_le (Γ := Γ) (K*(E*S*a*Z*(m*d+num 32*f*G)))
  ipra_le 𝔞 E*sl price + 100*𝔞 (S*Z)*sl slack + 𝔞 (S*Z*E*F)*sl reserve +
    𝔞 (Z*S*E*F*w)*sl hq + 2000*sl extra

def primeOnly (s : Inputs) (t B M L : PTm 1) :=
  TerminalRateClassTransfer.test s cutoffCoordinate t B M L (num 2000)
    (num 1999*loss s cutoffCoordinate t B)

theorem remainder_of_prime (s : Inputs) (t B D M L : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s cutoffCoordinate t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s cutoffCoordinate t D) L)
    (price : Γ ⊢[PRAAx] primeOnly s t B M L) :
    Γ ⊢[PRAAx] remainderAt s t B D M L := by
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let f := fullCount s.leftModulus x
  let F := fact L
  let g (i : Bool) := gainAmount i (atNear s x t) (length o.places) (totalPlaceCount x) x M L
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have slack := TerminalRateLevelPayment.cofinal s x t B D M L left right sources large div hB bounds mesh horizon
  have reserve := TerminalAmountReserve.funded s x t B sources.andE₁ sources.andE₂ places hB
  exact reserve_level (denominator s x t B) (fact o.far) (levelPower f) F o.lifts (x*o.base)
    (loss s x t B) (phi s.leftModulus) (o.far*fact x) f o.base (logNum M F o.base)
    (meanError s x t B D M L) (levelSlack s x t B D M L) (g true) (g false)
    (TerminalAmountReserve.level s x t B) (totient_positive _ sources.andE₁.andE₁)
    slack reserve.andE₂ price

#print axioms reserve_level
#print axioms remainder_of_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
