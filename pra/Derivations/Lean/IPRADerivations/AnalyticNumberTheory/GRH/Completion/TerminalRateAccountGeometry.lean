import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramLower

/-! One signed inequality for an actual chart. The copy bound pays the entire index term. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalRateChainBalance (margin)
open TerminalTraceGram (Data)
open TerminalIndexCofinal (copiesAt)
open TerminalRateVolumeBalance (indexAt)
open TerminalRateExactFees (fee)
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open TerminalJoinNearBound (loss)
open TerminalLongFormBudget (completionCost)
open TerminalRateDiagramLower (main)
open TerminalRateDirection (amount)

variable {Γ : List (Fm PTm 1)}

/-- The common denominators and the four terms of the joint allowance. -/
structure Geometry where
  farFactor : PTm 1
  levelFactor : PTm 1
  logFactor : PTm 1
  covolume : ZT 1
  debit : PTm 1
  volume : PTm 1
  completion : PTm 1

def Geometry.joint (g : Geometry) (b : TerminalLocalHeight.Budget) (u : PTm 1) :=
  TerminalRateVolumeCancellation.joint b u g.farFactor g.levelFactor g.logFactor
    g.covolume g.debit g.volume g.completion

def geometryAllowance (s : Inputs) (t B D r v : PTm 1) (z : Chart) : Geometry :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let M := c.mesh
  let L := c.horizon
  let K := denominator s x t B
  let ℓ := TerminalAmountReserve.level s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let F := fact L
  let S := fact o.far
  let debit := E*(x*o.base)*totalPlaceCount x*logNum M F p
  ⟨S, E, F,
    (ZT.ofNat (K*r)*(ZT.ofNat (main s x t B D M L)-ZT.ofNat debit)+ZT.ofNat (E*F*(two*(r*ℓ)))),
    (K*v*o.lifts*o.rank*amount s x t B D M L), (S*E*F*v*(ℓ+loss s x t B)),
    completionCost o.far o.base ℓ r v⟩

def geometryUsing (s : Inputs) (t B D r v : PTm 1) (z : Chart) (b : TerminalLocalHeight.Budget) :=
  (geometryAllowance s t B D r v z).joint b z.auxiliary

def geometry (s : Inputs) (t B D r v : PTm 1) (z : Chart) (a : Arch) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let b := TerminalRateExactFees.budget a z o (denominator s x t B) c.mesh c.horizon
  geometryUsing s t B D r v z b

theorem volume_of_geometry (s : Inputs) (t B D r v d : PTm 1) (a : Data 1)
    (L P τ h k : PTm 1) (g w : PTm 2) (A : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] le one P)
    (fit : Γ ⊢[PRAAx] le (τ*k) (copiesAt s t B v d)) :
    let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
    let z := chart a L r o P τ h k g w
    (Γ ⊢[PRAAx] geometry s t B D r v z A) →
    (Γ ⊢[PRAAx] volumeBalance s t B D r v d z A) := by
  intro o z pay
  have idx := index_paid s t B D r v d a L P τ h k g w left right sources large div hB bounds hm hp fit
  exact .andI pay idx

#print axioms volume_of_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
