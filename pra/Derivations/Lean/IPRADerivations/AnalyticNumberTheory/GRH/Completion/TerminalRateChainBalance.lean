import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateChainCredit

/-! The short balance at the actual clocks uses only the jet at the
excess length and the full unit column. One may optionally keep a
certified part of the diagram surplus. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateChainBalance

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelLogTarget (meanNumerator)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalOrbitCeiling (selected)
open TerminalOrbitComparison (Columns)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateChainCredit (divisor credit reduced apply_credit)
open TerminalRateClearing (denominator)
open TerminalRateDiagramLower (main)
open TerminalRateDiagramMean (defect)
open TerminalRateDiagramSurplus (surplus)
open TerminalRateDirection (jets periodAt amount)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateLevel (normalize)
open TerminalRateResidual (ceiling)
open TerminalRateSchedule (price)
open TerminalSourceMeshPrice (check)

variable {Γ : List (Fm PTm 1)}

def margin (s : Inputs) (x t B D M L : PTm 1) :=
  let p := level s x t D
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let u := length z.places
  let F := fact L
  let W := meanNumerator u f M F x z.far z.base
  let d := defect f u W (logNum M F x) (logNum M F z.far) (logNum M F (x*z.base))
  surplus (levelPower f) (diagram s x t B D M L) (branch x z.lifts f F (logNum M F p))
    (main s x t B D M L) (totalPlaceCount x) z.lifts (x*z.base) d

def test (s : Inputs) (t B D M L : PTm 1) (r : PTm 1) (cost creditLimit : ZT 1) (h : PTm 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let H := jet M L E (periodAt s x t D M L) (x*z.base)
  let U := allUnits z (column M L) z.far (var 0)
  let g := credit F f E z.lifts (x*z.base) z.rank (totalPlaceCount x) (logNum M F z.base)
    (logNum M F p) (fact z.far) H U h
  check z r (denominator s x t B) one (divisor F E z.lifts) M L cost creditLimit g

def balance (s : Inputs) (t B D M L : PTm 1) (a : Columns) (cost : ZT 1) (h : PTm 1) :=
  test s t B D M L (selected s t B a) cost (ceiling s t B a) h

theorem reduce (s : Inputs) (t B D demand N : PTm 1) (r : PTm 1) (cost creditLimit : ZT 1) (h : PTm 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] le h (margin s x t B D fee.mesh fee.horizon)) →
    (Γ ⊢[PRAAx] test s t B D fee.mesh fee.horizon r cost creditLimit h) →
    (Γ ⊢[PRAAx] TerminalRateDirectionBalance.test s t B D fee.mesh fee.horizon r cost creditLimit) := by
  intro x p fee keep paid
  let M := fee.mesh
  let L := fee.horizon
  let z := data s x t B p
  let b := z.base
  let f := fullCount s.leftModulus x
  let u := length z.places
  let E := levelPower f
  let F := fact L
  let A := logNum M F b
  let P := logNum M F p
  let X := logNum M F x
  let T := logNum M F z.far
  let Y := logNum M F (x*b)
  let W := meanNumerator u f M F x z.far b
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t D (succ demand) N sources.andE₁ sources.andE₂ places
  have gap := TerminalRateDirection.at_discriminant s x t B D M L left sources.andE₁ sources.andE₂
    large div hB bounds clock.andE₁ clock.andE₂.andE₁
  have actual := TerminalRateDiagramSurplus.at_discriminant s x t B D M L left sources.andE₁ sources.andE₂
    large div hB bounds clock.andE₁ clock.andE₂.andE₁
  have priceBound := reduced F f z.lifts (x*b) z.rank (totalPlaceCount x) A P Y W
    (diagram s x t B D M L) (branch x z.lifts f F P) (phi s.leftModulus) u X T
    (fact z.far) (amount s x t B D M L) (jet M L E (periodAt s x t D M L) (x*b))
    (allUnits z (column M L) z.far (var 0)) (jets s x t B D M L) (defect f u W X T Y)
    (margin s x t B D M L) h actual.andE₁ actual.andE₂.andE₁ actual.andE₂.andE₂.andE₁ gap.andE₁ keep
  exact apply_credit z r (denominator s x t B) M L F E z.lifts (phi s.leftModulus)
    cost creditLimit _ _ priceBound paid

theorem at_price (s : Inputs) (t B seed demand N : PTm 1) (a : Columns) (cost : ZT 1) (h : PTm 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] le h (margin s x t B D fee.mesh fee.horizon)) →
    (Γ ⊢[PRAAx] balance s t B D fee.mesh fee.horizon a cost h) →
    (Γ ⊢[PRAAx] TerminalRateDirectionBalance.balance s t B D fee.mesh fee.horizon a cost) := by
  intro x D p fee
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds s x t seed sources.andE₁ sources.andE₂ places
  exact reduce s t B D demand N (selected s t B a) cost (ceiling s t B a) h left
    sources large div hB bounds

#print axioms reduce
#print axioms at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateChainBalance
