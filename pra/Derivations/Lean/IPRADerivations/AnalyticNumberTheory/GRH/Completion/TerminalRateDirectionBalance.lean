import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDirectionCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateArchSchedule

/-! The reduced balance uses the main amount, the three diagram folds
and the branch cost. Its divisor is the square log denominator times
the level power, lift count and modulus totient. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDirectionBalance

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchBranchReserve (overhead)
open TerminalGainArchChain (lifts pack)
open TerminalGainArchCofinal (level)
open TerminalGainArchDiagramPrograms (rows input)
open TerminalGainCofinalSource (data)
open TerminalGainScalarMeshBudget (rate)
open TerminalGainWeight (column)
open TerminalOrbitCeiling (selected)
open TerminalOrbitComparison (Columns)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (jets periodAt amount)
open TerminalRateDirectionCredit (divisor credit apply_credit)
open TerminalRateLevel (normalize)
open TerminalRateResidual (ceiling)
open TerminalRateSchedule (price)
open TerminalSourceMeshPrice (check)

variable {Γ : List (Fm PTm 1)}

def diagram (s : Inputs) (x t B D M L : PTm 1) :=
  let z := data s x t B (level s x t D)
  let u := length z.places
  let c := totalPlaceCount x
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let V := periodAt s x t D M L
  let b := z.base
  let k := z.rank
  let r := auxiliaryRank x
  let m := z.lifts
  let y := input k r (x*b) b (offWeight x z.far b)
  ap2 (sumF (lifts (rows true false))) m (pack c k r M L E V y)+
    ap2 (sumF (lifts (rows false true))) m (pack u k r M L E V y)+
    ap2 (sumF (lifts (rows false false))) m (pack (monus f (c+u)) k r M L E V y)

def branch (x m f F P : PTm 1) := F*overhead x m+f*m*pw (auxiliaryRank x) (num 8)*P

def test (s : Inputs) (t B D M L : PTm 1) (r : PTm 1) (cost creditLimit : ZT 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let u := length z.places
  let b := z.base
  let F := fact L
  let E := levelPower f
  let q := phi s.leftModulus
  let A := logNum M F b
  let P := logNum M F p
  let W := u*A+monus f u*logNum M F (offWeight x z.far b)
  let g := credit F f E z.lifts (x*b) z.rank (totalPlaceCount x) A P (logNum M F (x*b)) W
    (diagram s x t B D M L) (branch x z.lifts f F P) q u (logNum M F x) (logNum M F z.far)
    (fact z.far) (amount s x t B D M L)
  check z r (denominator s x t B) one (divisor F E z.lifts q) M L cost creditLimit g

def balance (s : Inputs) (t B D M L : PTm 1) (a : Columns) (cost : ZT 1) :=
  test s t B D M L (selected s t B a) cost (ceiling s t B a)

theorem reduce (s : Inputs) (t B D demand N : PTm 1) (r : PTm 1) (cost creditLimit : ZT 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] test s t B D fee.mesh fee.horizon r cost creditLimit) →
    (Γ ⊢[PRAAx] TerminalRateArchSchedule.test s t B D fee.mesh fee.horizon r cost creditLimit) := by
  intro x p fee h
  let M := fee.mesh
  let L := fee.horizon
  let z := data s x t B p
  let b := z.base
  let f := fullCount s.leftModulus x
  let u := length z.places
  let F := fact L
  let A := logNum M F b
  let P := logNum M F p
  let W := u*A+monus f u*logNum M F (offWeight x z.far b)
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t D (succ demand) N sources.andE₁ sources.andE₂ places
  have main := TerminalRateDirection.at_discriminant s x t B D M L left sources.andE₁ sources.andE₂
    large div hB bounds clock.andE₁ clock.andE₂.andE₁
  exact apply_credit z r (denominator s x t B) M L F f z.lifts x b z.rank
    (totalPlaceCount x) A P (logNum M F (x*b)) W (diagram s x t B D M L)
    (jets s x t B D M L) (branch x z.lifts f F P) (rate z.far)
    (fact (harmonicHorizon (atNear s x t))) z.far (fact x) (fact z.far) (phi s.leftModulus)
    u (logNum M F x) (logNum M F z.far) (allUnits z (column M L) z.far (var 0))
    (amount s x t B D M L) cost creditLimit main.andE₁ h

theorem at_price (s : Inputs) (t B seed demand N : PTm 1) (a : Columns) (cost : ZT 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] balance s t B D fee.mesh fee.horizon a cost) →
    (Γ ⊢[PRAAx] TerminalRateArchSchedule.balance s t B D fee.mesh fee.horizon a cost) := by
  intro x D p fee
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds s x t seed sources.andE₁ sources.andE₂ places
  exact reduce s t B D demand N (selected s t B a) cost (ceiling s t B a) left
    sources large div hB bounds

#print axioms reduce
#print axioms at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDirectionBalance
