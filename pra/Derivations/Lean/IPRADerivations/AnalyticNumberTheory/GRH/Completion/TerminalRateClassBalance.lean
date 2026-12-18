import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRatePrimeTest

/-! It suffices to bound the class-one sum and the cost of a single
column at integer scale. The existing mesh pays for all prime errors. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column mask)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (completionCost)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount periodAt)

open TerminalSourceGain (primeSum selected_mesh)

variable {Γ : List (Fm PTm 1)}

def classBalance (K S E F r v m k c H a P Δ ℓ w A u X : PTm 1) (b : ZT 1) :=
  let j := succ (two+two+u*(two+two))
  let residual := complementNet K S E F r v m k c H a P zero Δ ℓ w A
  zle (ZT.ofNat E * (ZT.ofNat (K*r)*(ZT.ofNat (S*F)*b + ZT.ofNat (m*X+F)) +
    ZT.ofNat (S*F*succ j))) residual

theorem prime_of_class (K S E F r v m k c H a P Δ ℓ w A M u X T : PTm 1) (b : ZT 1)
    (mass : Γ ⊢[PRAAx] le (m*T) M)
    (pay : Γ ⊢[PRAAx] classBalance K S E F r v m k c H a P Δ ℓ w A u X b) :
    Γ ⊢[PRAAx] primeBalance K S E F r v m k c H a P Δ ℓ w A M u X T
      (ZT.ofNat (S*(M*F))*b) := by
  dsimp only [primeBalance,classBalance] at pay ⊢
  ipra_zle 𝔞 M*zsl pay + 𝔞 (E*K*r*F)*sl mass

variable (s : Inputs) (t B D r v : PTm 1) (z : Chart)

def classTest (b : ZT 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let a := schedule s x t B p D r z
  let M := a.mesh
  let L := a.horizon
  let F := fact L
  let E := levelPower (fullCount s.leftModulus x)
  let ℓ := TerminalAmountReserve.level s x t B
  classBalance (denominator s x t B) (fact o.far) E F r v o.lifts o.rank (totalPlaceCount x)
    (jet M L E (periodAt s x t D M L) (x*o.base)) (x*o.base) (logNum M F p)
    (amount s x t B D M L) ℓ (loss s x t B) (completionCost o.far o.base ℓ r v)
    z.auxiliary (classOne o (column M L) o.far (var 0)) b

theorem prime_test_of_class (b : ZT 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hr : Γ ⊢[PRAAx] le one r) (hd : Γ ⊢[PRAAx] le one z.degree)
    (hw : Γ ⊢[PRAAx] le one z.power)
    (pay : Γ ⊢[PRAAx] classTest s t B D r v z b) :
    Γ ⊢[PRAAx] primeTest s t B D r v z (ZT.ofNat (primeScale s t B D r z)*b) := by
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let a := schedule s x t B p D r z
  let M := a.mesh
  let L := a.horizon
  let F := fact L
  let E := levelPower (fullCount s.leftModulus x)
  let ℓ := TerminalAmountReserve.level s x t B
  have mass := selected_mesh s x t B D r z left sources large div hB bounds hr hd hw
  exact prime_of_class (denominator s x t B) (fact o.far) E F r v o.lifts o.rank (totalPlaceCount x)
    (jet M L E (periodAt s x t D M L) (x*o.base)) (x*o.base) (logNum M F p)
    (amount s x t B D M L) ℓ (loss s x t B) (completionCost o.far o.base ℓ r v)
    M z.auxiliary (classOne o (column M L) o.far (var 0)) (primeSum o mask) b mass pay

#print axioms prime_of_class
#print axioms prime_test_of_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
