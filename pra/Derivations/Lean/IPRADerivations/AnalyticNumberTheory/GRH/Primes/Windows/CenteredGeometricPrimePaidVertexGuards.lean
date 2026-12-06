import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeConfiguredVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartProgramReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedPackedPrime

/-! Pay the exact numerical prime comparison on the configured source
and use it in the original projected chart guard bundle. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimePaidVertexGuards

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeConfiguredVertex (vertex_guards_from_configured_source_with_upper_cap)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open CenteredGeometricPrimeUniformRows (VertexGuards)
open PrimeRemainderCenterName (source)
open PrimeRemainderChartCutoffGrowth (chartCutoff chartStage)
open PrimeRemainderChartProgramReadback (computed_mesh_precision_at literal_harmonic_horizon_at)
open PrimeRemainderChosenMeshChart (centerClock)
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderOriginalCenter (withOriginalCenter)
open PrimeRemainderSharedHarmonicHorizon (withArithmeticHorizon)
open PrimeRemainderSharedPackedPrime (guards paidDistance configured_prime_at_arbitrary_vertex)
open PrimeRemainderSharedScanSchedule (chartPrimePrecision sharedCoarseFloor sharedTarget)
open PrimeRemainderSharedSourceStages (stages withSourceStages)
open PrimeRemainderUniformCenterCap (cap)
open SignedGammaComputedMesh (precision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual later configured source satisfies the full guard bundle
at each numerical vertex up to its original order. -/
theorem paid_vertex_guards_with_upper_cap (data : Data) (Q W demand u pMin fMin LMin H l s J : PTm 1)
    (x j : PTm n)
    (hq : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x))
    (hj : Γ ⊢[PRAAx] le j (scalarAt data.grid.order x)) :
    let g := withArithmeticHorizon (withSourceStages data Q W demand u pMin fMin LMin) H
    let st := stages data Q W demand u pMin fMin LMin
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
    let p := scalarAt st.log x
    let f := scalarAt st.rootFloor x
    (Γ ⊢[PRAAx] le (cap q d J₀) (scalarAt W x)) →
    (scalarAt s x = centerClock q J₀ a Q₀ K) →
    (scalarAt u x = chartStage q a Q₀ K) →
    (Γ ⊢[PRAAx] le A Q₀) →
    (Γ ⊢[PRAAx] le (coarseFloor q d J₀ one) A) →
    (Γ ⊢[PRAAx] le (fineFloor q d J₀ K) Q₀) →
    (Γ ⊢[PRAAx] le (chartCutoff q a Q₀ K) (scalarAt demand x)) →
    (Γ ⊢[PRAAx] le (sharedCoarseFloor A Q₀ K (scalarAt W x) (scalarAt demand x)) S) →
    (Γ ⊢[PRAAx] le (scalarAt st.arithmeticHorizon x) (scalarAt H x)) →
    VertexGuards Γ g s J x Q₀ (scalarAt l x) r T j X f p (scalarAt u x) one := by
  intro g st a S K q d J₀ A Q₀ D r T X p f hCenterCap readCenter readStage hA hChart hFine hDemand hShared hLater
  let G := withOriginalCenter g s J
  let L := RationalHarmonicInterval.horizon (succ data.grid.denominator) data.grid.denominator (mesh l)
  let τ := precision G.grid G.horizon (sourcePos G) (sourceNeg G) (var 0) Q
  have hL : Γ ⊢[PRAAx] le (mesh (scalarAt l x)*succ S) (scalarAt L x) := by
    rw [literal_harmonic_horizon_at data.grid.denominator l x]
    exact RationalHarmonicInterval.left_horizon (succ S) S (mesh (scalarAt l x))
  have primeGuards : Γ ⊢[PRAAx] guards data Q W demand l L st.arithmeticHorizon H x j :=
    .andI ha (.andI hS (.andI hQ (.andI hj (.andI hq.andE₁ (.andI hq.andE₂.andE₁
      (.andI hq.andE₂.andE₂.andE₁ (.andI hq.andE₂.andE₂.andE₂ (.andI hL (.andI hShared hLater)))))))))
  have prime := configured_prime_at_arbitrary_vertex data Q W demand u pMin fMin LMin H l L τ x j primeGuards
  unfold paidDistance at prime
  rw [literal_harmonic_horizon_at data.grid.denominator l x, computed_mesh_precision_at G Q x] at prime
  exact vertex_guards_from_configured_source_with_upper_cap data Q W demand u pMin fMin LMin H s J
    x j (scalarAt l x) hq ha hS hQ hCenterCap readCenter readStage hA hChart hFine hDemand hShared hLater prime

/-- The actual later configured source satisfies the full guard bundle
at each numerical vertex up to its original order. -/
theorem paid_vertex_guards (data : Data) (Q W demand u pMin fMin LMin H l s J : PTm 1)
    (x j : PTm n)
    (hq : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x))
    (hj : Γ ⊢[PRAAx] le j (scalarAt data.grid.order x)) :
    let g := withArithmeticHorizon (withSourceStages data Q W demand u pMin fMin LMin) H
    let st := stages data Q W demand u pMin fMin LMin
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
    let p := scalarAt st.log x
    let f := scalarAt st.rootFloor x
    (scalarAt W x = cap q d J₀) →
    (scalarAt s x = centerClock q J₀ a Q₀ K) →
    (scalarAt u x = chartStage q a Q₀ K) →
    (Γ ⊢[PRAAx] le A Q₀) →
    (Γ ⊢[PRAAx] le (coarseFloor q d J₀ one) A) →
    (Γ ⊢[PRAAx] le (fineFloor q d J₀ K) Q₀) →
    (Γ ⊢[PRAAx] le (chartCutoff q a Q₀ K) (scalarAt demand x)) →
    (Γ ⊢[PRAAx] le (sharedCoarseFloor A Q₀ K (scalarAt W x) (scalarAt demand x)) S) →
    (Γ ⊢[PRAAx] le (scalarAt st.arithmeticHorizon x) (scalarAt H x)) →
    VertexGuards Γ g s J x Q₀ (scalarAt l x) r T j X f p (scalarAt u x) one := by
  intro g st a S K q d J₀ A Q₀ D r T X p f readW readCenter readStage hA hChart hFine hDemand hShared hLater
  have hCenterCap : Γ ⊢[PRAAx] le (cap q d J₀) (scalarAt W x) := by
    rw [readW]
    exact le_refl _
  exact paid_vertex_guards_with_upper_cap data Q W demand u pMin fMin LMin H l s J x j
    hq ha hS hQ hj hCenterCap readCenter readStage hA hChart hFine hDemand hShared hLater

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimePaidVertexGuards
