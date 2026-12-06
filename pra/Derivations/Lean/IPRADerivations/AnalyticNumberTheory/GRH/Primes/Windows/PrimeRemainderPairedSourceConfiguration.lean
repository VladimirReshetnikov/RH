import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeWindowWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenMeshChart
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairFineClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairScale
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedHarmonicHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowFloorReadiness

/-! The two original source columns are built on one geometry and one
factorial argument, retaining their own Euler observations and centers. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedSourceConfiguration

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeLiteralDirections (literalError)
open CenteredGeometricPrimeMoment (Data common hData)
open CenteredGeometricPrimePhysicalWindow (linearMassCap)
open CenteredGeometricPrimeWindow (matchingParameters)
open CenteredGeometricPrimeWindowWeights (withPhysicalWeights)
open PrimeRemainderChartCutoffGrowth (chartStage)
open PrimeRemainderChosenMeshChart (centerClock)
open PrimeRemainderGeometricHinge (lastCutoff primeHinge)
open PrimeRemainderOriginalCenter (withOriginalCenter)
open PrimeRemainderPairFineClock (chosenRowError cutoffDemand pairFineDenominator pair_fine_clock)
open PrimeRemainderPairScale (pairFineExtra)
open PrimeRemainderSharedHarmonicHorizon (commonHorizon common_horizon_at withArithmeticHorizon)
open PrimeRemainderSharedScanSchedule (sharedCoarseFloor sharedHorizon sharedRatio)
open PrimeRemainderSharedSourceStages (Stages later_coarse_at stages withLaterCoarseGrid withSourceStages)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderWindowFloorReadiness (floorLogStage)
open SignedGammaMomentBudget (order)
open SignedGammaPhysicalWindowClock (splitCost)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Inputs where
  geometry : Grid
  exponent : PTm 1
  leftModulus : PTm 1
  rightModulus : PTm 1
  twist : PTm 1
  length : PTm 1
  externalCutoff : PTm 1
  coarseMin : PTm 1
  logMin : PTm 1
  rootMin : PTm 1
  harmonicMin : PTm 1

/-- Match the order of the eventual physical window weights before
choosing the two precision stages. -/
def orderedGrid (s : Inputs) : Grid := { s.geometry with order := order (succ s.exponent) }

def centerBound (s : Inputs) : PTm 1 :=
  cap s.leftModulus s.twist s.length+cap s.rightModulus s.twist s.length

def fineDenominator (s : Inputs) : PTm 1 :=
  let a := s.geometry.scale
  let K := (orderedGrid s).order
  pairFineDenominator s.leftModulus s.rightModulus s.twist s.length a K s.externalCutoff
    (pairFineExtra s.leftModulus s.rightModulus s.twist s.length a K)

def scanDemand (s : Inputs) : PTm 1 :=
  cutoffDemand s.leftModulus s.rightModulus s.geometry.scale (fineDenominator s)
    (orderedGrid s).order s.externalCutoff

def commonGrid (s : Inputs) : Grid :=
  withLaterCoarseGrid (orderedGrid s) (fineDenominator s) (centerBound s) (scanDemand s) s.coarseMin

def scan (s : Inputs) : PTm 1 := sharedHorizon (commonGrid s) (fineDenominator s) (centerBound s) (scanDemand s)

def seed (s : Inputs) (q : PTm 1) : Data :=
  ⟨commonGrid s,zero,⟨s.twist,q,zero,zero,zero⟩,zero,zero,zero⟩

def eulerStage (s : Inputs) (q : PTm 1) : PTm 1 :=
  chartStage q s.geometry.scale (fineDenominator s) (orderedGrid s).order

def centerStage (s : Inputs) (q : PTm 1) : PTm 1 :=
  centerClock q s.length s.geometry.scale (fineDenominator s) (orderedGrid s).order

/-- Include the original integer rounding mesh in both later log clocks. -/
def logMinimum (s : Inputs) : PTm 1 := s.logMin+floorLogStage (commonGrid s) (var 0) s.exponent

def sourceStages (s : Inputs) (q : PTm 1) : Stages :=
  stages (seed s q) (fineDenominator s) (centerBound s) (scanDemand s) (eulerStage s q)
    (logMinimum s) s.rootMin s.harmonicMin

def harmonicHorizon (s : Inputs) : PTm 1 :=
  two*commonHorizon (sourceStages s s.leftModulus) (sourceStages s s.rightModulus)

def configuredSource (s : Inputs) (q : PTm 1) : Data :=
  withArithmeticHorizon
    (withSourceStages (seed s q) (fineDenominator s) (centerBound s) (scanDemand s) (eulerStage s q)
      (logMinimum s) s.rootMin s.harmonicMin)
    (harmonicHorizon s)

def originalSource (s : Inputs) (q : PTm 1) : Data :=
  withOriginalCenter (configuredSource s q) (centerStage s q) s.length

private theorem scalar_at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt,η,Syn.subst_id]

/-- Read the exact fine denominator, shared cutoff demand and center
cap as the scalar terms used in the original one-input proof. -/
theorem fine_programs_at_variable (s : Inputs) :
    let a := s.geometry.scale
    let K := order (succ s.exponent)
    let x : PTm 1 := var 0
    let Q := pairFineDenominator s.leftModulus s.rightModulus s.twist s.length a K s.externalCutoff
      (pairFineExtra s.leftModulus s.rightModulus s.twist s.length a K)
    scalarAt (fineDenominator s) x = Q ∧
      scalarAt (centerBound s) x = cap s.leftModulus s.twist s.length+cap s.rightModulus s.twist s.length ∧
      scalarAt (scanDemand s) x = cutoffDemand s.leftModulus s.rightModulus a Q K s.externalCutoff := by
  simp only [scalar_at_variable,fineDenominator,centerBound,scanDemand,orderedGrid,and_self]

/-- The two signed moment budgets and the physical step floor use the
fine denominator of this exact configuration. -/
theorem fine_clock_paid (s : Inputs) {Γ : List (Fm PTm 1)}
    (ha : Γ ⊢[PRAAx] le one s.geometry.scale) :
    let a := s.geometry.scale
    let K := (orderedGrid s).order
    let Q := fineDenominator s
    let A := pw a (num 3)
    let T := succ (sharedRatio A (centerBound s) (pw Q (succ K)) (scanDemand s))
    let E := chosenRowError s.leftModulus s.twist s.length A K
    let F := chosenRowError s.rightModulus s.twist s.length A K
    Γ ⊢[PRAAx] le one Q ⋏ le (SignedGammaSharpPhysicalStep.fineFloor a T) Q ⋏
      le (splitCost K (literalError a K T E (linearMassCap A T (cap s.leftModulus s.twist s.length)))) Q ⋏
      le (splitCost K (literalError a K T F (linearMassCap A T (cap s.rightModulus s.twist s.length)))) Q ⋏
      le (pairFineExtra s.leftModulus s.rightModulus s.twist s.length a K) Q :=
  pair_fine_clock s.leftModulus s.rightModulus s.twist s.length s.geometry.scale (orderedGrid s).order s.externalCutoff
    (pairFineExtra s.leftModulus s.rightModulus s.twist s.length s.geometry.scale (orderedGrid s).order) ha

/-- Doubling the shared later horizon pays the original harmonic
interval on each source, including the extra coarse block. -/
theorem doubled_harmonic_horizons_paid (s : Inputs) (x : PTm n) :
    let H := scalarAt (harmonicHorizon s) x
    Γ ⊢[PRAAx] le (two*scalarAt (sourceStages s s.leftModulus).arithmeticHorizon x) H ⋏
      le (two*scalarAt (sourceStages s s.rightModulus).arithmeticHorizon x) H := by
  intro H
  let B := commonHorizon (sourceStages s s.leftModulus) (sourceStages s s.rightModulus)
  have read : H = two*scalarAt B x := by
    simp only [H,harmonicHorizon,B,scalarAt,two,one,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
  have both := common_horizon_at (Γ := Γ) (sourceStages s s.leftModulus) (sourceStages s s.rightModulus) x
  rw [read]
  exact .andI (mul_le_mul_left two both.andE₁) (mul_le_mul_left two both.andE₂)

/-- Recover the original later-stage comparisons used by the vertex guards. -/
theorem harmonic_horizons_paid (s : Inputs) (x : PTm n) :
    let H := scalarAt (harmonicHorizon s) x
    Γ ⊢[PRAAx] le (scalarAt (sourceStages s s.leftModulus).arithmeticHorizon x) H ⋏
      le (scalarAt (sourceStages s s.rightModulus).arithmeticHorizon x) H := by
  intro H
  have both := doubled_harmonic_horizons_paid (Γ := Γ) s x
  have double (L : PTm n) : Γ ⊢[PRAAx] le L (two*L) :=
    le_congr (one_mul L) (.eqRefl _) (mul_le_mul_right L Common.one_le_two)
  exact .andI (le_trans (double _) both.andE₁) (le_trans (double _) both.andE₂)

/-- The shared actual grid satisfies the later scan floor and every
independent coarse lower bound supplied with the configuration. -/
theorem coarse_grid_paid (s : Inputs) (x : PTm n) :
    let S := scalarAt (commonGrid s).denominator x
    let A := pw (scalarAt s.geometry.scale x) (num 3)
    let K := scalarAt (orderedGrid s).order x
    Γ ⊢[PRAAx] le one S ⋏ le (scalarAt s.coarseMin x) S ⋏
      le (sharedCoarseFloor A (scalarAt (fineDenominator s) x) K
        (scalarAt (centerBound s) x) (scalarAt (scanDemand s) x)) S :=
  later_coarse_at (orderedGrid s) (fineDenominator s) (centerBound s) (scanDemand s) s.coarseMin x

/-- Reading each actual source after the stored center was set still
recovers the common grid, literal scan, harmonic factorial argument,
and intended modulus and twist. -/
theorem original_source_readback (s : Inputs) (q : PTm 1) :
    let f := originalSource s q
    f.grid = commonGrid s ∧ f.horizon = scan s ∧
      f.arithmetic.horizon = harmonicHorizon s ∧ f.arithmetic.modulus = q ∧
      f.arithmetic.twist = s.twist ∧ hData f = f.arithmetic :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem common_of_geometry (f g : Data) (hg : g.grid = f.grid) (hh : g.horizon = f.horizon)
    (x : PTm n) : common g x = common f x := by
  change fact (scalarAt (lastCutoff g.grid g.horizon) x)*
      pw (scalarAt (primeHinge g.grid g.horizon zero).largeBase x) (scalarAt g.horizon x) =
    fact (scalarAt (lastCutoff f.grid f.horizon) x)*
      pw (scalarAt (primeHinge f.grid f.horizon zero).largeBase x) (scalarAt f.horizon x)
  rw [hg,hh]

private theorem exact_parameters (grid : Grid) (H : PTm 1) (d : Data) (x : PTm n)
    (ha : grid.scale = d.grid.scale) (hS : grid.denominator = d.grid.denominator)
    (hK : grid.order = d.grid.order) (hH : H = d.horizon) :
    Γ ⊢[PRAAx] matchingParameters grid H d x := by
  unfold matchingParameters
  rw [ha,hS,hK,hH]
  exact .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _)))

private theorem physical_matches_source (grid : Grid) (H : PTm 1) (f g d : Data)
    (b u c : PTm 1) (x : PTm n) (hGrid : d.grid = grid) (hH : d.horizon = H)
    (hOrder : grid.order = order (succ b)) :
    Γ ⊢[PRAAx] matchingParameters (withPhysicalWeights grid f g b u c) H d x := by
  apply exact_parameters _ _ _ _
  · exact (congrArg Grid.scale hGrid).symm
  · exact (congrArg Grid.denominator hGrid).symm
  · exact (hOrder.symm.trans (congrArg Grid.order hGrid).symm)
  · exact hH.symm

private theorem term_eq (a b : PTm n) (h : a = b) : Γ ⊢[PRAAx] a ≐ b :=
  h ▸ .eqRefl a

/-- The post-center sources share the exact geometry, scan and both
common factors used by the original weighted integer selector. -/
theorem pair_matches_physical_window (s : Inputs) (u c : PTm 1) (x : PTm n) :
    let f := originalSource s s.leftModulus
    let g := originalSource s s.rightModulus
    let w := withPhysicalWeights (commonGrid s) f g s.exponent u c
    Γ ⊢[PRAAx] matchingParameters w (scan s) f x ⋏ matchingParameters w (scan s) g x ⋏
      (common g x ≐ common f x) ⋏
      (fact (scalarAt g.arithmetic.horizon x) ≐ fact (scalarAt f.arithmetic.horizon x)) := by
  intro f g w
  have hf := original_source_readback s s.leftModulus
  have hg := original_source_readback s s.rightModulus
  have orderAt : (commonGrid s).order = order (succ s.exponent) := rfl
  have matchF := physical_matches_source (Γ := Γ) (commonGrid s) (scan s) f g f s.exponent u c x hf.1 hf.2.1 orderAt
  have matchG := physical_matches_source (Γ := Γ) (commonGrid s) (scan s) f g g s.exponent u c x hg.1 hg.2.1 orderAt
  have factor := common_of_geometry f g (hg.1.trans hf.1.symm) (hg.2.1.trans hf.2.1.symm) x
  have factorial := congrArg (fun H => fact (scalarAt H x)) (hg.2.2.1.trans hf.2.2.1.symm)
  exact .andI matchF (.andI matchG (.andI (term_eq _ _ factor) (term_eq _ _ factorial)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedSourceConfiguration
