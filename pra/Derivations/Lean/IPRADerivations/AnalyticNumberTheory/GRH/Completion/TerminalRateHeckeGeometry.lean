import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDiagrams
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeForms

/-! # Using both height bounds in the projected geometry

The translate count supplies the index separately. The two remaining
inputs are the short covolume bound and the norm of each auxiliary
column. The chart here can already include the joint mesh reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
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
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (rankFactor)
open TerminalRateAccount (schedule demand geometry)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateExactFees (Arch)
open TerminalRateLevel (normalize)
open private auxiliary from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeForms

variable {Γ : List (Fm PTm 1)}

def projectedCost (s : Inputs) (t B D r : PTm 1) (z : Chart) (a : Arch) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact c.horizon
  let K := denominator s x t B
  let P := logNum c.mesh F p
  let R := diagram s x t B D c.mesh c.horizon
  let O := branch x o.lifts f F P+F*pw x (num 99)
  zle (ZT.ofNat (E*F)*a.covolume)
    (ZT.ofNat (K*r)*(ZT.ofNat (R+E*O)-ZT.ofNat (E*(x*o.base)*totalPlaceCount x*P)))

def heights (s : Inputs) (t B D r v : PTm 1) (z : Chart) (a : Arch) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let K := denominator s x t B
  let ℓ := TerminalAmountReserve.level s x t B
  let T := fact o.far*levelPower (fullCount s.leftModulus x)*fact c.horizon
  let b := TerminalRateExactFees.budget a z o K c.mesh c.horizon
  let Δ := amount s x t B D c.mesh c.horizon
  zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*o.rank*Δ))
    (ZT.ofNat (T*v*(ℓ+loss s x t B))) ⋏ zle b.gamma (ZT.ofNat ℓ)

theorem geometry_of_heights (s : Inputs) (t B seed r v : PTm 1) (z : Chart) (a : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (missing : z.auxiliary = monus v r) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let o := data s x t B (level s x t D)
    let ℓ := TerminalAmountReserve.level s x t B
    (Γ ⊢[PRAAx] projectedCost s t B D r z a) →
    (Γ ⊢[PRAAx] zle a.short (ZT.ofNat (rankFactor o.far o.base*ℓ))) →
    (Γ ⊢[PRAAx] heights s t B D r v z a) →
    (Γ ⊢[PRAAx] geometry s t B D r v z a) := by
  intro x D o ℓ cov short paid
  let K := denominator s x t B
  let c := schedule s x t B (level s x t D) D r z
  let b := TerminalRateExactFees.budget a z o K c.mesh c.horizon
  have first := TerminalRateVolumeDiagram.projected_at_price s t B seed (demand z o r K)
    (z.extent o) r a.covolume left right sources large div hB cov
  unfold geometry
  refine TerminalRateVolumeCancellation.of_separate first paid.andE₁ ?_
  rw [missing]
  exact auxiliary b v o.far o.base ℓ r v (le_refl _) short paid.andE₂

#print axioms geometry_of_heights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
