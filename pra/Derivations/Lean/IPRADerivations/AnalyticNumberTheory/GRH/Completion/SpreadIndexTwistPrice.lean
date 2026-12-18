import IPRADerivations.Foundations.SignedFloorOffset
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitSample

/-! # Compute both archimedean allowances for the selected orbit

Use the largest signed integer allowed by the diagram comparison.
The short-column allowance is integral before division. The chart
has already been fixed when these two bounds are chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_refl)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor scaled_maximum)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open TerminalLatticeSample (unitArch)
open TerminalRateHeckeBudget (projectedCost)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (rankFactor)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirectionBalance (diagram branch)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (t B D r : PTm 1) (z : Chart)

def orbitNumerator :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact c.horizon
  let P := logNum c.mesh F p
  let R := diagram s x t B D c.mesh c.horizon
  let O := branch x o.lifts f F P+F*pw x (num 99)
  ZT.ofNat (R+E*O)-ZT.ofNat (E*(x*o.base)*totalPlaceCount x*P)

def orbitDivisor :=
  let x := cutoffCoordinate
  let p := level s x t D
  let c := schedule s x t B p D r z
  levelPower (fullCount s.leftModulus x)*fact c.horizon

def orbitAllowance :=
  let K := denominator s cutoffCoordinate t B
  zfloor (ZT.ofNat r * (ZT.ofNat K * orbitNumerator s t B D r z)) (orbitDivisor s t B D r z)

def shortAllowance :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  ZT.ofNat (rankFactor o.far o.base*TerminalAmountReserve.level s x t B)

theorem divisor_positive (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate) :
    Γ ⊢[PRAAx] le one (orbitDivisor s t B D r z) := by
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have count := cofinal_count_bounds s cutoffCoordinate t large src.andE₁ six
  let f := fullCount s.leftModulus cutoffCoordinate
  let p := level s cutoffCoordinate t D
  let l := schedule s cutoffCoordinate t B p D r z
  exact Common.one_le_mul _ _
    (Common.one_le_mul _ _ Common.one_le_two count.andE₁) (factorial_positive l.horizon)

theorem allowances (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate) :
    let c := orbitAllowance s t B D r z
    let v := shortAllowance s t B D
    let A := unitArch c v
    (Γ ⊢[PRAAx] projectedCost s t B D r z A) ∧
    (Γ ⊢[PRAAx] zle A.short v) ∧
    ∀ d, (Γ ⊢[PRAAx] projectedCost s t B D r z (unitArch d v)) → (Γ ⊢[PRAAx] zle d c) := by
  intro c v A
  have h := scaled_maximum (denominator s cutoffCoordinate t B) r _ (orbitNumerator s t B D r z)
    (divisor_positive s t B D r z left src large)
  exact ⟨h.1,zle_refl _,h.2⟩

#print axioms divisor_positive
#print axioms allowances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
