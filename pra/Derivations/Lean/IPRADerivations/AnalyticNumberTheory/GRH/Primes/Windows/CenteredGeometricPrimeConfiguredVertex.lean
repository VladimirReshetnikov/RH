import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalCofactorMinorBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeUniformRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedSourceGuards

/-! The configured original scan supplies the guard bundle of the
uniform literal chart at a numerical vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeConfiguredVertex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open CenteredGeometricPrimeUniformRows (VertexGuards)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderCenterName (source)
open PrimeRemainderChartCutoffGrowth (chartCutoff chartStage)
open PrimeRemainderChosenMeshChart (centerClock)
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderFixedGapMesh (logClock)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderMeshChargePayment (chargeFloor chargeTarget)
open PrimeRemainderOriginalCenter (withOriginalCenter)
open PrimeRemainderRationalModelComposition (scaledPrime)
open PrimeRemainderRationalPhysicalEntryFold (physicalNumerator physicalDenominator)
open PrimeRemainderSharedScanSchedule
  (chartPrimePrecision sharedCoarseFloor sharedTarget sharedRatio shared_coarse_payments shared_scan_payments)
open PrimeRemainderSharedSourceGuards (configured_source_guards)
open PrimeRemainderSharedSourceStages (stages withSourceStages)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open PrincipalRightVaryingMomentName (momentClock)
open SignedGammaComputedMesh (precision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A later common arithmetic horizon preserves the mesh and phase
choices and increases only the available factorial payment. -/
theorem vertex_guards_from_configured_source_with_upper_cap
    (data : Data) (Q W demand u pMin fMin LMin commonHorizon s J : PTm 1) (x j l : PTm n)
    (hq : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x)) :
    let g₀ := withSourceStages data Q W demand u pMin fMin LMin
    let g := { g₀ with arithmetic := { g₀.arithmetic with horizon := commonHorizon } }
    let G := withOriginalCenter g s J
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let J₀ := scalarAt J x
    let A := pw a (num 3)
    let Q₀ := scalarAt Q x
    let D := pw Q₀ (succ K)
    let r := succ (chartPrimePrecision A D)
    let T := sharedTarget A (scalarAt W x) D (scalarAt demand x)
    let X := scalarAt (lastCutoff data.grid (pred g.horizon)) x
    let p := scalarAt (stages data Q W demand u pMin fMin LMin).log x
    let f := scalarAt (stages data Q W demand u pMin fMin LMin).rootFloor x
    let τ := precision G.grid G.horizon (sourcePos G) (sourceNeg G) x Q₀
    let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
    let U := physicalNumerator G.grid x Q₀ l L τ j
    let V := physicalDenominator G.grid x Q₀ l L τ j
    let b := meshBase a Q₀
    let m := meshIncrement a one Q₀ j
    let E := observedMean q d (p+num 552) p (realRootClock X f p b m) b m X
    (Γ ⊢[PRAAx] le (cap q d J₀) (scalarAt W x)) →
    (scalarAt s x = centerClock q J₀ a Q₀ K) →
    (scalarAt u x = chartStage q a Q₀ K) →
    (Γ ⊢[PRAAx] le A Q₀) →
    (Γ ⊢[PRAAx] le (coarseFloor q d J₀ one) A) →
    (Γ ⊢[PRAAx] le (fineFloor q d J₀ K) Q₀) →
    (Γ ⊢[PRAAx] le (chartCutoff q a Q₀ K) (scalarAt demand x)) →
    (Γ ⊢[PRAAx] le (sharedCoarseFloor A Q₀ K (scalarAt W x) (scalarAt demand x)) S) →
    (Γ ⊢[PRAAx] le (scalarAt g₀.arithmetic.horizon x) (scalarAt commonHorizon x)) →
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime G x (radiusPoint U V))
      (qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) E)) one D) →
    VertexGuards Γ g s J x Q₀ l r T j X f p (scalarAt u x) one := by
  intro g₀ g G a S K q d J₀ A Q₀ D r T X p f τ L U V b m E
    hCenterCap readCenter readStage hA hChart hFine hDemand hShared hLater hPrime
  have scan := shared_scan_payments data.grid Q W demand x ha hS hQ
  have floors := shared_coarse_payments A Q₀ K (scalarAt W x) (scalarAt demand x) S hShared
  have common := configured_source_guards (Γ := Γ) data Q W demand u pMin fMin LMin x
  have stage := common.andE₂.andE₂
  have harmonic := stage.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hMesh := harmonic.andE₁
  have hBlock := le_trans harmonic.andE₂.andE₁ hLater
  have hRound := le_trans harmonic.andE₂.andE₂.andE₂.andE₂
    (RationalCofactorMinorBounds.factorial_mono _ _ hLater)
  have hRoot : Γ ⊢[PRAAx] le (momentClock (chartStage q a Q₀ K) A zero) f := by
    rw [← readStage]
    exact stage.andE₂.andE₁
  have hLog : Γ ⊢[PRAAx] le (logClock (chartStage q a Q₀ K) a Q₀ X) p := by
    rw [← readStage]
    exact stage.andE₁
  have hNamed : Γ ⊢[PRAAx] le (chartStage q a Q₀ K) (scalarAt u x) := by
    rw [readStage]
    exact le_refl _
  have hCharge : Γ ⊢[PRAAx] le (chargeTarget A (cap q d J₀) D) (chargeTarget A (scalarAt W x) D) :=
    add_le_add_right (num 4*A*A*D) (mul_le_mul_right D (mul_le_mul_right A hCenterCap))
  have hTarget : Γ ⊢[PRAAx] le (chargeTarget A (cap q d J₀) D) T := le_trans hCharge scan.andE₁
  have hCut := le_trans hDemand scan.andE₂.andE₁
  have hHorizon := scan.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  exact ⟨hq,ha,hS,hQ,hMesh,hBlock,readCenter,hA,hChart,hFine,hNamed,hCut,hRoot,hLog,hRound,
    hTarget,floors.andE₂,hHorizon.andE₁,hHorizon.andE₂,hPrime⟩

/-- A later common arithmetic horizon preserves the mesh and phase
choices and increases only the available factorial payment. -/
theorem vertex_guards_from_configured_source_at_later_horizon
    (data : Data) (Q W demand u pMin fMin LMin commonHorizon s J : PTm 1) (x j l : PTm n)
    (hq : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x)) :
    let g₀ := withSourceStages data Q W demand u pMin fMin LMin
    let g := { g₀ with arithmetic := { g₀.arithmetic with horizon := commonHorizon } }
    let G := withOriginalCenter g s J
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let J₀ := scalarAt J x
    let A := pw a (num 3)
    let Q₀ := scalarAt Q x
    let D := pw Q₀ (succ K)
    let r := succ (chartPrimePrecision A D)
    let T := sharedTarget A (scalarAt W x) D (scalarAt demand x)
    let X := scalarAt (lastCutoff data.grid (pred g.horizon)) x
    let p := scalarAt (stages data Q W demand u pMin fMin LMin).log x
    let f := scalarAt (stages data Q W demand u pMin fMin LMin).rootFloor x
    let τ := precision G.grid G.horizon (sourcePos G) (sourceNeg G) x Q₀
    let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
    let U := physicalNumerator G.grid x Q₀ l L τ j
    let V := physicalDenominator G.grid x Q₀ l L τ j
    let b := meshBase a Q₀
    let m := meshIncrement a one Q₀ j
    let E := observedMean q d (p+num 552) p (realRootClock X f p b m) b m X
    (scalarAt W x = cap q d J₀) →
    (scalarAt s x = centerClock q J₀ a Q₀ K) →
    (scalarAt u x = chartStage q a Q₀ K) →
    (Γ ⊢[PRAAx] le A Q₀) →
    (Γ ⊢[PRAAx] le (coarseFloor q d J₀ one) A) →
    (Γ ⊢[PRAAx] le (fineFloor q d J₀ K) Q₀) →
    (Γ ⊢[PRAAx] le (chartCutoff q a Q₀ K) (scalarAt demand x)) →
    (Γ ⊢[PRAAx] le (sharedCoarseFloor A Q₀ K (scalarAt W x) (scalarAt demand x)) S) →
    (Γ ⊢[PRAAx] le (scalarAt g₀.arithmetic.horizon x) (scalarAt commonHorizon x)) →
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime G x (radiusPoint U V))
      (qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) E)) one D) →
    VertexGuards Γ g s J x Q₀ l r T j X f p (scalarAt u x) one := by
  intro g₀ g G a S K q d J₀ A Q₀ D r T X p f τ L U V b m E
    readW readCenter readStage hA hChart hFine hDemand hShared hLater hPrime
  have hCenterCap : Γ ⊢[PRAAx] le (cap q d J₀) (scalarAt W x) := by
    rw [readW]
    exact le_refl _
  exact vertex_guards_from_configured_source_with_upper_cap data Q W demand u pMin fMin LMin
    commonHorizon s J x j l hq ha hS hQ hCenterCap readCenter readStage hA hChart hFine hDemand hShared hLater hPrime

/-- Use the actual cutoff, log stage, root floor and factorial horizon
chosen by the common source schedules. The analytic prime comparison
uses the original finite observation at this same vertex. -/
theorem vertex_guards_from_configured_source
    (data : Data) (Q W demand u pMin fMin LMin s J : PTm 1) (x j l : PTm n)
    (hq : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x)) :
    let g := withSourceStages data Q W demand u pMin fMin LMin
    let G := withOriginalCenter g s J
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let J₀ := scalarAt J x
    let A := pw a (num 3)
    let Q₀ := scalarAt Q x
    let D := pw Q₀ (succ K)
    let r := succ (chartPrimePrecision A D)
    let T := sharedTarget A (scalarAt W x) D (scalarAt demand x)
    let X := scalarAt (lastCutoff data.grid (pred g.horizon)) x
    let p := scalarAt (stages data Q W demand u pMin fMin LMin).log x
    let f := scalarAt (stages data Q W demand u pMin fMin LMin).rootFloor x
    let τ := precision G.grid G.horizon (sourcePos G) (sourceNeg G) x Q₀
    let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
    let U := physicalNumerator G.grid x Q₀ l L τ j
    let V := physicalDenominator G.grid x Q₀ l L τ j
    let b := meshBase a Q₀
    let m := meshIncrement a one Q₀ j
    let E := observedMean q d (p+num 552) p (realRootClock X f p b m) b m X
    (scalarAt W x = cap q d J₀) →
    (scalarAt s x = centerClock q J₀ a Q₀ K) →
    (scalarAt u x = chartStage q a Q₀ K) →
    (Γ ⊢[PRAAx] le A Q₀) →
    (Γ ⊢[PRAAx] le (coarseFloor q d J₀ one) A) →
    (Γ ⊢[PRAAx] le (fineFloor q d J₀ K) Q₀) →
    (Γ ⊢[PRAAx] le (chartCutoff q a Q₀ K) (scalarAt demand x)) →
    (Γ ⊢[PRAAx] le (sharedCoarseFloor A Q₀ K (scalarAt W x) (scalarAt demand x)) S) →
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime G x (radiusPoint U V))
      (qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) E)) one D) →
    VertexGuards Γ g s J x Q₀ l r T j X f p (scalarAt u x) one := by
  intro g G a S K q d J₀ A Q₀ D r T X p f τ L U V b m E
    readW readCenter readStage hA hChart hFine hDemand hShared hPrime
  exact vertex_guards_from_configured_source_at_later_horizon data Q W demand u pMin fMin LMin
    g.arithmetic.horizon s J x j l hq ha hS hQ
    readW readCenter readStage hA hChart hFine hDemand hShared (le_refl _) hPrime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeConfiguredVertex
