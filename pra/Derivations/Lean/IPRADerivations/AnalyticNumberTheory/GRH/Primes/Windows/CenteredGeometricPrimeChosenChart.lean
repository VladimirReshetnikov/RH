import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMeshCharges
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenMeshChart

/-! Connect the computed chart and its center to the literal model.
Only the normalized prime entry payment remains separate. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeChosenChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeLiteralChart (literal_vertex_against_projected_chart)
open CenteredGeometricPrimeLiteralRows (literalModel)
open CenteredGeometricPrimeMeshCharges (stored_charges_at_mesh_vertex)
open CenteredGeometricPrimeModelGuard (scaledNormalizer)
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaRealValues (projection)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderCenterProgram (original_center_at)
open PrimeRemainderChosenMeshChart
  (centerClock chart finite_against_chart_at_vertex retimingFloor)
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderFixedGapMesh (logClock meshPrecision)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderMeshChargePayment (chargeFloor chargeTarget)
open PrimeRemainderOriginalCenter (withOriginalCenter)
open PrimeRemainderRationalModelComposition (scaledPrime)
open PrimeRemainderRationalPhysicalEntryFold (physicalNumerator physicalDenominator)
open PrimeRemainderSignedLocalMean (tailCost)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open PrimeRemainderVariableFiniteTransform (transformedObservation workingPrecision)
open PrimeRemainderZerothChargeSchedule (centerCap)
open PrimeRemainderZerothGridSchedule (horizonRatio)
open PrincipalRightVaryingMomentName (momentClock)
open SignedGammaComputedMesh (meshPairAt precision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def observedAtVertex (q d a Q j X floor p : PTm n) : PTm n :=
  let b := meshBase a Q
  let m := meshIncrement a one Q j
  observedMean q d (p+num 552) p (realRootClock X floor p b m) b m X

/-- Use the computed polynomial and its actual finite center at a
literal vertex. The same original root, phase, and cutoff data
determine the prime payment and the finite Euler observation. -/
theorem chosen_chart_at_literal_vertex (data : Data) (s J : PTm 1)
    (x Q l r target j X floor p u v E : PTm n)
    (hSrc : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hj : Γ ⊢[PRAAx] le j (scalarAt data.grid.order x))
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hBlock : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ (scalarAt data.grid.denominator x))
      (scalarAt data.arithmetic.horizon x)) :
    let g := withOriginalCenter data s J
    let a := scalarAt data.grid.scale x
    let A := pw a (num 3)
    let S := scalarAt data.grid.denominator x
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let J₀ := scalarAt J x
    let K := scalarAt data.grid.order x
    let D := pw Q (succ K)
    let T := horizonRatio A r target
    let c := centerClock q J₀ a Q K
    let C := center c q d J₀ (table q d)
    let W := centerCap C
    let P := chart q d J₀ a one Q K
    let E₄ := one+(one+(tailCost q d J₀ K K+pw K (succ K)))
    let j₀ := meshPairAt g.grid g.horizon (sourcePos g) (sourceNeg g) x Q l
    let τ := precision g.grid g.horizon (sourcePos g) (sourceNeg g) x Q
    let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
    let U := physicalNumerator g.grid x Q l L τ j
    let V := physicalDenominator g.grid x Q l L τ j
    let b := meshBase a Q
    let m := meshIncrement a one Q j
    let F := observedAtVertex q d a Q j X floor p
    scalarAt s x = c →
    (Γ ⊢[PRAAx] le A Q) →
    (Γ ⊢[PRAAx] le (coarseFloor q d J₀ one) A) →
    (Γ ⊢[PRAAx] le (fineFloor q d J₀ K) Q) →
    (Γ ⊢[PRAAx] le (meshPrecision (workingPrecision (succ (binaryLength D)) a) q d a one Q (succ K)) u) →
    (Γ ⊢[PRAAx] le (retimingFloor q a Q K) u) →
    (Γ ⊢[PRAAx] le u v) →
    (Γ ⊢[PRAAx] le (finiteCutoff u A) X) →
    (Γ ⊢[PRAAx] le (momentClock u A zero) floor) →
    (Γ ⊢[PRAAx] le (logClock u a Q X) p) →
    (Γ ⊢[PRAAx] le D (fact (scalarAt data.arithmetic.horizon x))) →
    (Γ ⊢[PRAAx] le (chargeTarget A W D) target) →
    (Γ ⊢[PRAAx] le (chargeFloor A D K) S) →
    (Γ ⊢[PRAAx] le (S*T) (scalarAt data.horizon x)) →
    (Γ ⊢[PRAAx] le (scalarAt data.horizon x) (S*succ T)) →
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime g x (radiusPoint U V))
      (qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) F)) E D) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (scaledNormalizer g x) (literalModel g j₀ j))
      (projection (evaluate P (radiusPoint j Q))) (E+(one+A+W)+two+E₄) D) := by
  intro g a A S q d J₀ K D T c C W P E₄ j₀ τ L U V b m F
    hc hA hChart hFine hu huRetimed hv hX hf hp hRound hTarget hCoarse hLower hUpper hPrime
  let z := center s data.arithmetic.modulus data.arithmetic.twist J
    (table data.arithmetic.modulus data.arithmetic.twist)
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le hQ _
  have readCenter : scalarAt z x = C := by
    rw [show z = _ from rfl, original_center_at, hc]
  have finite := finite_against_chart_at_vertex q d J₀ a one Q K j X floor p u v hSrc ha
    (le_refl one) hQ hj hChart hFine hu huRetimed hv hX hf hp
  have charges :=
    stored_charges_at_mesh_vertex data z x Q l r target K D j ha hS hSrc.andE₁ hQ hD hA hj
      hMesh hBlock hRound
  rw [readCenter] at charges
  have paid := charges hTarget hCoarse hLower hUpper
  have atNode := literal_vertex_against_projected_chart g x Q l j F C P E two (one+A+W) E₄ D
    ha hS hSrc.andE₁ hQ hD hPrime paid.andE₂ paid.andE₁ finite
  exact GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) atNode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeChosenChart
