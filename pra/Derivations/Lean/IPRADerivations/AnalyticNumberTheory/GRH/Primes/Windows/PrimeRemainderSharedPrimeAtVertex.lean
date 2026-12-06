import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedSourceGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalMeshOperandReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPhysicalRatioPrograms

/-! The configured original scan supplies the scaled prime contribution
at the literal rational node with the fine chart's error denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedPrimeAtVertex

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data harmonicSlope)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderNamedMeshClock (clock)
open PrimeRemainderRationalMeshOperandReadback (prime_operand_at_mesh)
open PrimeRemainderRationalModelComposition (scaledPrime)
open PrimeRemainderRationalPhysicalEntryFold (physicalDenominator physicalNumerator)
open PrimeRemainderRationalPhysicalRatioPrograms (numeratorProgram denominatorProgram numerator_at denominator_at)
open PrimeRemainderRationalScaledMeshPrime (literal_scaled_mesh_prime_against_finite)
open PrimeRemainderSharedScanSchedule
  (distance_at_chart_denominator sharedCoarseFloor sharedTarget shared_coarse_payments shared_scan_payments)
open PrimeRemainderSharedSourceGuards (configured_source_guards)
open PrimeRemainderSharedSourceStages (stages withSourceStages)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaNamedExponentialRate (cutoff cutoff_positive)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pay the prime error on the configured actual source with the same
finite mean, root clock and mesh coordinates used by the chart. The
harmonic programs read the original physical node. -/
theorem configured_prime_at_vertex (data : Data) (Q W demand u pMin fMin LMin l L τ i : PTm 1)
    (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x))
    (hi : Γ ⊢[PRAAx] le (scalarAt i x) (scalarAt data.grid.order x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hd : Γ ⊢[PRAAx] Primes.prime (scalarAt data.arithmetic.twist x))
    (ho : Γ ⊢[PRAAx] par (scalarAt data.arithmetic.twist x) ≐ one)
    (hc : Γ ⊢[PRAAx] gcd (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x) ≐ one) :
    let s := stages data Q W demand u pMin fMin LMin
    let g := withSourceStages data Q W demand u pMin fMin LMin
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let Q₀ := scalarAt Q x
    let j := scalarAt i x
    let T := scalarAt data.grid.order x
    let A := pw a (num 3)
    let D := pw Q₀ (succ T)
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let X := scalarAt (lastCutoff g.grid (pred g.horizon)) x
    let p := scalarAt s.log x
    let f := scalarAt s.rootFloor x
    let U := physicalNumerator g.grid x Q₀ (scalarAt l x) (scalarAt L x) (scalarAt τ x) j
    let V := physicalDenominator g.grid x Q₀ (scalarAt l x) (scalarAt L x) (scalarAt τ x) j
    let b := meshBase a Q₀
    let m := meshIncrement a one Q₀ j
    let E := observedMean q d (p+num 552) p (realRootClock X f p b m) b m X
    (Γ ⊢[PRAAx] le (mesh (scalarAt l x)*succ S) (scalarAt L x)) →
    (Γ ⊢[PRAAx] le (sharedCoarseFloor A Q₀ T (scalarAt W x) (scalarAt demand x)) S) →
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime g x (radiusPoint U V))
      (qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) E)) one D) := by
  intro s g a S Q₀ j T A D q d X p f U V b m E hL hCoarse
  let M := mesh (scalarAt l x)
  let L₀ := scalarAt L x
  let Z := harmonicSlope a S M L₀
  let k := cutoff Z (clock S a Q₀ (succ T) (scalarAt τ x)+powerClock Z (succ T) (scalarAt τ x))
  let U₀ := numeratorProgram g.grid Q l L τ i
  let V₀ := denominatorProgram g.grid Q l L τ i
  let target := sharedTarget A (scalarAt W x) D (scalarAt demand x)
  have hM : Γ ⊢[PRAAx] le one M := GammaEulerConstantName.mesh_positive _
  have hk : Γ ⊢[PRAAx] le one k := cutoff_positive _ _
  have eU : scalarAt U₀ x = U := numerator_at _ _ _ _ _ _ _
  have eV : scalarAt V₀ x = V := denominator_at _ _ _ _ _ _ _
  have scan := shared_scan_payments data.grid Q W demand x ha hS hQ
  have coarse := (shared_coarse_payments A Q₀ T (scalarAt W x) (scalarAt demand x) S hCoarse).andE₁
  have guards := configured_source_guards (Γ := Γ) data Q W demand u pMin fMin LMin x
  have afterMinimum := guards.andE₂.andE₂.andE₂.andE₂
  have harmonic := afterMinimum.andE₂.andE₂.andE₂.andE₂
  have meshRead : scalarAt g.arithmetic.mesh x = GammaEulerConstantName.mesh p := by
    change scalarAt (GammaEulerConstantName.mesh s.log) x = GammaEulerConstantName.mesh p
    exact GammaEulerConstantName.subst_mesh _ _
  have near := literal_scaled_mesh_prime_against_finite g U₀ V₀ x Q₀ j T M L₀ k p f (binaryLength D) target
    ha hS scan.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ hQ hi hM hL hk
    scan.andE₂.andE₂.andE₂.andE₂.andE₁ harmonic.andE₁ (meshRead ▸ .eqRefl _)
    (eU.symm ▸ .eqRefl U) (eV.symm ▸ .eqRefl V)
    scan.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ scan.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
    scan.andE₂.andE₂.andE₂.andE₁ harmonic.andE₂.andE₂.andE₁ harmonic.andE₂.andE₂.andE₂.andE₁
    coarse afterMinimum.andE₂.andE₂.andE₁ hq hd ho hc afterMinimum.andE₁ afterMinimum.andE₂.andE₁
  rw [eU,eV] at near
  exact distance_at_chart_denominator Q₀ T _ _ one hQ
    (distance_congr (.eqRefl _) (prime_operand_at_mesh q d a Q₀ j X f p) (.eqRefl _) (.eqRefl _) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedPrimeAtVertex
