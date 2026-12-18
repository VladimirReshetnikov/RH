import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateColumnPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateGapPayment

/-! The selected rank cancels out of a sufficient prime estimate.
The chart still determines the mesh and horizon on which it is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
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
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainScalarObservations (gainAmount)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (completionCost)
open TerminalRateClassChange (meanError levelSlack)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)

variable {Γ : List (Fm PTm 1)}

def remainderBalance (K S E F m a w q Z f base G d R gp gn : PTm 1) :=
  le (K*(S*Z*R+E*m*base*gp))
    (q*Z*S*E*F*w + K*(E*m*base*gn+E*S*a*Z*(m*d+num 32*f*G)))

theorem centered_of_remainder (K S E F r v m k a Δ ℓ w A u q Z f base G d R gp gn : PTm 1)
    (b : ZT 1) (hr : Γ ⊢[PRAAx] le r v)
    (charges : Γ ⊢[PRAAx] zle
      (ZT.ofNat (K*r)*(ZT.ofNat (S*F)*b + ZT.ofNat F) +
        ZT.ofNat (S*F*succ (succ (two+two+u*(two+two)))))
      (ZT.ofNat (S*F*(two*(r*ℓ) + v*ℓ))))
    (gap : Γ ⊢[PRAAx] le (K*monus v r*m*k*Δ) (S*E*F*A))
    (prime : Γ ⊢[PRAAx] remainderBalance K S E F m a w q Z f base G d R gp gn) :
    Γ ⊢[PRAAx] centeredBalance K S E F r v m k a Δ ℓ w A u q Z f base G d R gp gn b := by
  dsimp only [centeredBalance,remainderBalance] at prime ⊢
  ipra_zle 𝔞 (q*Z*E)*zsl charges + 𝔞 (q*Z)*sl gap + 𝔞 r*sl prime + 𝔞 (q*Z*S*E*F*w)*sl hr

variable (s : Inputs) (t B D : PTm 1)

/-- Only the prescribed source and the two observation parameters enter here. -/
def remainderAt (M L : PTm 1) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let F := fact L
  let f := fullCount s.leftModulus x
  let g (i : Bool) := gainAmount i (atNear s x t) (length o.places) (totalPlaceCount x) x M L
  remainderBalance (denominator s x t B) (fact o.far) (levelPower f) F o.lifts (x*o.base)
    (loss s x t B) (phi s.leftModulus) (o.far*fact x) f o.base (logNum M F o.base)
    (meanError s x t B D M L) (levelSlack s x t B D M L) (g true) (g false)

theorem class_of_remainder (r v : PTm 1) (z : Chart) (b : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hr : Γ ⊢[PRAAx] le one r ⋏ le r v) (hu : Γ ⊢[PRAAx] le z.auxiliary v) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let a := schedule s x t B p D r z
    (Γ ⊢[PRAAx] zle b (ZT.ofNat (num 100*o.placeCount*(x*o.base)))) →
    (Γ ⊢[PRAAx] remainderAt s t B D a.mesh a.horizon) →
    (Γ ⊢[PRAAx] classTest s t B D r v z b) := by
  intro x p o a cap prime
  let M := a.mesh
  let L := a.horizon
  let F := fact L
  let f := fullCount s.leftModulus x
  let ℓ := TerminalAmountReserve.level s x t B
  let g (i : Bool) := gainAmount i (atNear s x t) (length o.places) (totalPlaceCount x) x M L
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have charges := TerminalRateColumnReserve.paid s x t B p F r v z.auxiliary b right
    sources.andE₁ sources.andE₂ places hB (le_trans hr.andE₁ hr.andE₂) hu cap
  have gap := TerminalRateGapPayment.scheduled s t B D r v z left right sources large div hB bounds
  apply (class_test_iff_centered s t B D r v z b left right sources large div hB bounds).mpr
  exact centered_of_remainder (denominator s x t B) (fact o.far) (levelPower f) F r v o.lifts o.rank
    (x*o.base) (amount s x t B D M L) ℓ (loss s x t B) (completionCost o.far o.base ℓ r v)
    z.auxiliary (phi s.leftModulus) (o.far*fact x) f o.base (logNum M F o.base)
    (meanError s x t B D M L) (levelSlack s x t B D M L) (g true) (g false) b hr.andE₂ charges gap prime

#print axioms centered_of_remainder
#print axioms class_of_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
