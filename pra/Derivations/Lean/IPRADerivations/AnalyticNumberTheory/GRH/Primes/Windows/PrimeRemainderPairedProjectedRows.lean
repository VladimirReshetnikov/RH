import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimePaidRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedSourceConfiguration

/-! Both original sources on the shared configured window reach their
own local charts, using a common scan and harmonic factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedProjectedRows

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeLiteralRows (projectedLiteralRows)
open CenteredGeometricPrimeModelGuard (scaledNormalizer)
open CenteredGeometricPrimePaidRows (paid_projected_rows)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open PrimeRemainderCenterName (source)
open PrimeRemainderChartCutoffGrowth (chartCutoff)
open PrimeRemainderChosenMeshChart (chart)
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderPairFineClock (chosenRowError cutoffDemand)
open PrimeRemainderPairScale (pairFineExtra)
open PrimeRemainderPairedSourceConfiguration
  (Inputs seed commonGrid orderedGrid fineDenominator centerBound scanDemand eulerStage logMinimum sourceStages
    harmonicHorizon centerStage originalSource fine_clock_paid harmonic_horizons_paid coarse_grid_paid)
open PrimeRemainderSharedScanSchedule (sharedCoarseFloor)
open PrimeRemainderUniformCenterCap (cap)
open SignedGammaComputedMesh (meshPairAt)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

private theorem scalar_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt,η,Syn.subst_id]

/-- The exact projected rows consumed by the chosen moment comparison. -/
def chosenRows (s : Inputs) (q : PTm 1) : Fm PTm 1 :=
  let x : PTm 1 := var 0
  let f := originalSource s q
  let Q := fineDenominator s
  let l := (sourceStages s q).log
  let a := s.geometry.scale
  let K := (orderedGrid s).order
  let r := meshPairAt f.grid f.horizon (sourcePos f) (sourceNeg f) x Q l
  let C := chart q s.twist s.length a one Q K
  let E := chosenRowError q s.twist s.length (pw a (num 3)) K
  projectedLiteralRows f r (scaledNormalizer f x) C Q E (pw Q (succ K))

private theorem source_rows (s : Inputs) (q : PTm 1)
    (hq : Γ ⊢[PRAAx] source q s.twist)
    (ha : Γ ⊢[PRAAx] le one s.geometry.scale)
    (hQ : Γ ⊢[PRAAx] le one (fineDenominator s))
    (hW : Γ ⊢[PRAAx] le (cap q s.twist s.length) (centerBound s))
    (hA : Γ ⊢[PRAAx] le (pw s.geometry.scale (num 3)) (fineDenominator s))
    (hChart : Γ ⊢[PRAAx] le (coarseFloor q s.twist s.length one) (pw s.geometry.scale (num 3)))
    (hFine : Γ ⊢[PRAAx] le (fineFloor q s.twist s.length (orderedGrid s).order) (fineDenominator s))
    (hDemand : Γ ⊢[PRAAx] le (chartCutoff q s.geometry.scale (fineDenominator s) (orderedGrid s).order) (scanDemand s))
    (hLater : Γ ⊢[PRAAx] le (sourceStages s q).arithmeticHorizon (harmonicHorizon s)) :
    Γ ⊢[PRAAx] chosenRows s q := by
  let x : PTm 1 := var 0
  let data := seed s q
  let Q := fineDenominator s
  let W := centerBound s
  let u := eulerStage s q
  let l := (sourceStages s q).log
  let z := centerStage s q
  have hSrc : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x) := by
    rw [show x = (var 0 : PTm 1) from rfl, scalar_variable, scalar_variable]
    change Γ ⊢[PRAAx] source q s.twist
    exact hq
  have ha' : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x) := by
    rw [show x = (var 0 : PTm 1) from rfl, scalar_variable]
    change Γ ⊢[PRAAx] le one s.geometry.scale
    exact ha
  have hQ' : Γ ⊢[PRAAx] le one (scalarAt Q x) := by
    simpa only [x,scalar_variable] using hQ
  have coarse := coarse_grid_paid (Γ := Γ) s x
  have paid := paid_projected_rows data Q W (scanDemand s) u (logMinimum s) s.rootMin s.harmonicMin
    (harmonicHorizon s) l z s.length x hSrc ha' coarse.andE₁ hQ'
  simp only [x,scalar_variable] at paid coarse
  exact paid hW rfl rfl hA hChart hFine hDemand coarse.andE₂.andE₂ hLater

/-- The same shared grid, cutoff and later arithmetic horizon pay both
original signed sample families, each with its own center allowance. -/
theorem paired_projected_rows (s : Inputs)
    (hleft : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (hright : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (ha : Γ ⊢[PRAAx] le one s.geometry.scale)
    (leftChart : Γ ⊢[PRAAx] le (coarseFloor s.leftModulus s.twist s.length one) (pw s.geometry.scale (num 3)))
    (rightChart : Γ ⊢[PRAAx] le (coarseFloor s.rightModulus s.twist s.length one) (pw s.geometry.scale (num 3))) :
    Γ ⊢[PRAAx] chosenRows s s.leftModulus ⋏ chosenRows s s.rightModulus := by
  let a := s.geometry.scale
  let A := pw a (num 3)
  let K := (orderedGrid s).order
  let Q := fineDenominator s
  let L := fineFloor s.leftModulus s.twist s.length K
  let R := fineFloor s.rightModulus s.twist s.length K
  let X := chartCutoff s.leftModulus a Q K
  let Y := chartCutoff s.rightModulus a Q K
  have fine := fine_clock_paid s ha
  have extra : Γ ⊢[PRAAx] le (A+(L+R)) Q := fine.andE₂.andE₂.andE₂.andE₂
  have hA := le_trans (le_add_right A (L+R)) extra
  have radii := le_trans (le_add_left (L+R) A) extra
  have leftFine := le_trans (le_add_right L R) radii
  have rightFine := le_trans (le_add_left R L) radii
  have demand := le_add_left (Γ := Γ) (X+Y) s.externalCutoff
  have leftDemand : Γ ⊢[PRAAx] le X (scanDemand s) :=
    le_trans (le_add_right X Y) demand
  have rightDemand : Γ ⊢[PRAAx] le Y (scanDemand s) :=
    le_trans (le_add_left Y X) demand
  have later := harmonic_horizons_paid (Γ := Γ) s (var 0)
  simp only [scalar_variable] at later
  exact .andI
    (source_rows s s.leftModulus hleft ha fine.andE₁ (le_add_right _ _) hA leftChart leftFine leftDemand later.andE₁)
    (source_rows s s.rightModulus hright ha fine.andE₁ (le_add_left _ _) hA rightChart rightFine rightDemand later.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedProjectedRows
