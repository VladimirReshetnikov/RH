import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeUniformCapChart
import IPRADerivations.Core.BinderTactics

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeUniformRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeLiteralRows (literalModel projectedLiteralRows)
open CenteredGeometricPrimeUniformCapChart (uniform_chart_at_literal_vertex)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderCenterName (source)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderChartCutoffGrowth (chartStage chartCutoff)
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderFixedGapMesh (logClock)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderMeshChargePayment (chargeTarget chargeFloor)
open PrimeRemainderOriginalCenter (withOriginalCenter)
open PrimeRemainderRationalModelComposition (scaledPrime)
open PrimeRemainderRationalPhysicalEntryFold (physicalNumerator physicalDenominator)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open PrimeRemainderZerothGridSchedule (horizonRatio)
open PrincipalRightVaryingMomentName (momentClock)
open SignedGammaGeometricRowPayment (nodeCount subst_nodeCount)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeModelGuard (scaledNormalizer)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open PrimeRemainderChosenMeshChart (chart centerClock localChartClock chartReportClock)
open PrimeRemainderCorrectedLocalPolynomial (correctedPolynomial)
open PrimeRemainderCorrectedNamedChart (nameClock)
open PrimeRemainderFineMeshChartClock (meshStage)
open PrimeRemainderFineMeshPrincipalClock (principalMeshStage)
open PrimeRemainderLocalPolynomialClock (localCenterStage)
open PrimeRemainderPrincipalLogDerivative (reportLength)
open PrimeRemainderSignedLocalMean (normalizedPolynomial tailCost)
open SignedGammaComputedMesh (meshPairAt mesh_pair_at_input precision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalar_value (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

private theorem subst_mesh_pair (σ : Fin n → PTm m) (data : Data) (x Q l : PTm n) :
    Syn.subst σ (meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l) =
      meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) (Syn.subst σ x) (Syn.subst σ Q) (Syn.subst σ l) := by
  simp [meshPairAt,subst_scalar_value,SignedGammaComputedMesh.precision,SignedGammaGeometricRowPayment.baseClock,
    SignedGammaGeometricRowPayment.rowGain,SignedGammaGeometricAmplitudeBound.weightDenominator,PTm.subst_num]

private theorem subst_common (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (CenteredGeometricPrimeMoment.common data x) =
      CenteredGeometricPrimeMoment.common data (Syn.subst σ x) := by
  let source := PrimeRemainderGeometricHinge.primeHinge data.grid data.horizon zero
  let atTerm (y : PTm n) := Products.fact (scalarAt (PrimeRemainderGeometricHinge.lastCutoff data.grid data.horizon) y)*
    pw (scalarAt source.largeBase y) (scalarAt data.horizon y)
  change Syn.subst σ (atTerm x) = _
  change Syn.subst σ (atTerm x) =
    Products.fact (scalarAt (PrimeRemainderGeometricHinge.lastCutoff data.grid data.horizon) (Syn.subst σ x))*
      pw (scalarAt source.largeBase (Syn.subst σ x)) (scalarAt data.horizon (Syn.subst σ x))
  simp [atTerm,subst_scalar_value,Products.fact]

private theorem subst_source_denominator (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (CenteredGeometricPrimeModel.sourceDenominator data x) =
      CenteredGeometricPrimeModel.sourceDenominator data (Syn.subst σ x) := by
  change Syn.subst σ (CenteredGeometricPrimeMoment.common data x*phi (scalarAt data.arithmetic.modulus x)*
    Products.fact (scalarAt data.arithmetic.horizon x)) =
    CenteredGeometricPrimeMoment.common data (Syn.subst σ x)*phi (scalarAt data.arithmetic.modulus (Syn.subst σ x))*
      Products.fact (scalarAt data.arithmetic.horizon (Syn.subst σ x))
  simp [subst_common,subst_scalar_value,Products.fact]

private theorem subst_scaled_normalizer (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (scaledNormalizer data x) = scaledNormalizer data (Syn.subst σ x) := by
  simp [scaledNormalizer,CenteredGeometricPrimeModelGuard.scaledDenominator,subst_source_denominator,
    CenteredGeometricPrimeModel.amplitudeScale,CenteredGeometricPrimeMoment.momentScale,
    SignedGammaGeometricAmplitudeBound.weightDenominator,subst_scalar_value,PTm.subst_num]

/-- Clock and source payments at one actual literal vertex. The final
condition is the comparison with the same finite Euler observation. -/
def VertexGuards (Γ : List (Fm PTm n)) (data : Data) (s J : PTm 1)
    (x Q l r target j X floor p v E : PTm n) : Prop :=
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
  let u := chartStage q a Q K
  let τ := precision g.grid g.horizon (sourcePos g) (sourceNeg g) x Q
  let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  let U := physicalNumerator g.grid x Q l L τ j
  let V := physicalDenominator g.grid x Q l L τ j
  let b := meshBase a Q
  let m := meshIncrement a one Q j
  let F := observedMean q d (p+num 552) p (realRootClock X floor p b m) b m X
  (Γ ⊢[PRAAx] source q d) ∧
  (Γ ⊢[PRAAx] le one a) ∧ (Γ ⊢[PRAAx] le one S) ∧ (Γ ⊢[PRAAx] le one Q) ∧
  (Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x)) ∧
  (Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ S) (scalarAt data.arithmetic.horizon x)) ∧
  (scalarAt s x = centerClock q J₀ a Q K) ∧
  (Γ ⊢[PRAAx] le A Q) ∧
  (Γ ⊢[PRAAx] le (coarseFloor q d J₀ one) A) ∧
  (Γ ⊢[PRAAx] le (fineFloor q d J₀ K) Q) ∧
  (Γ ⊢[PRAAx] le u v) ∧ (Γ ⊢[PRAAx] le (chartCutoff q a Q K) X) ∧
  (Γ ⊢[PRAAx] le (momentClock u A zero) floor) ∧
  (Γ ⊢[PRAAx] le (logClock u a Q X) p) ∧
  (Γ ⊢[PRAAx] le D (fact (scalarAt data.arithmetic.horizon x))) ∧
  (Γ ⊢[PRAAx] le (chargeTarget A (cap q d J₀) D) target) ∧
  (Γ ⊢[PRAAx] le (chargeFloor A D K) S) ∧
  (Γ ⊢[PRAAx] le (S*T) (scalarAt data.horizon x)) ∧
  (Γ ⊢[PRAAx] le (scalarAt data.horizon x) (S*succ T)) ∧
  (Γ ⊢[PRAAx] distanceBounded (scaledPrime g x (radiusPoint U V))
    (qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) F)) E D)

/-- The combined vertex allowance is independent of the vertex. -/
def vertexError (q d J a K E : PTm n) : PTm n :=
  E+(one+pw a (num 3)+cap q d J)+two+(one+(one+(tailCost q d J K K+pw K (succ K))))

private theorem vertex_against_chart (data : Data) (s J : PTm 1)
    (x Q l r target j X floor p v E : PTm n)
    (hj : Γ ⊢[PRAAx] le j (scalarAt data.grid.order x))
    (hGuards : VertexGuards Γ data s J x Q l r target j X floor p v E) :
    let g := withOriginalCenter data s J
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let J₀ := scalarAt J x
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let C := chart q d J₀ a one Q K
    let P := meshPairAt g.grid g.horizon (sourcePos g) (sourceNeg g) x Q l
    Γ ⊢[PRAAx] distanceBounded (qmul (scaledNormalizer g x) (literalModel g P j))
      (GaussianGammaRealValues.projection (GaussianRationalHorner.evaluate C (radiusPoint j Q)))
      (vertexError q d J₀ a K E) (pw Q (succ K)) := by
  intro g q d J₀ a K C P
  rcases hGuards with ⟨hSrc,ha,hS,hQ,hMesh,hBlock,hCenter,hA,hChart,hFine,hv,hX,hf,hp,hRound,hTarget,
    hCoarse,hLower,hUpper,hPrime⟩
  exact uniform_chart_at_literal_vertex data s J x Q l r target j X floor p v E hSrc ha hS hQ hj hMesh hBlock
    hCenter hA hChart hFine hv hX hf hp hRound hTarget hCoarse hLower hUpper hPrime

/-- Lift the original pointwise comparison at the common computed mesh
to the exact projected sample rows used by the signed moment. -/
theorem projected_rows_at_uniform_chart (data : Data) (s J : PTm 1)
    (x Q l r target X floor p v E B : PTm n) :
    let g := withOriginalCenter data s J
    let K := scalarAt data.grid.order x
    let C := chart (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x)
      (scalarAt J x) (scalarAt data.grid.scale x) one Q K
    let P := meshPairAt g.grid g.horizon (sourcePos g) (sourceNeg g) x Q l
    let Δ := lt (var 0) (nodeCount g.grid (Syn.shift P)) :: Γ.map Fm.shift
    let sh := fun (t : PTm n) => Syn.shift t
    (sh C = chart (scalarAt data.arithmetic.modulus (sh x)) (scalarAt data.arithmetic.twist (sh x))
      (scalarAt J (sh x)) (scalarAt data.grid.scale (sh x)) one (sh Q) (scalarAt data.grid.order (sh x))) →
    VertexGuards Δ data s J (sh x) (sh Q) (sh l) (sh r) (sh target) (var 0)
      (sh X) (sh floor) (sh p) (sh v) (sh E) →
    (Δ ⊢[PRAAx] le (vertexError (scalarAt data.arithmetic.modulus (sh x))
      (scalarAt data.arithmetic.twist (sh x)) (scalarAt J (sh x))
      (scalarAt data.grid.scale (sh x)) (scalarAt data.grid.order (sh x)) (sh E)) (sh B)) →
    (Γ ⊢[PRAAx] projectedLiteralRows g P (scaledNormalizer g x) C Q B (pw Q (succ K))) := by
  intro g K C P Δ sh chartRead hGuard hBudget
  unfold projectedLiteralRows
  ipra_enter [hj]
  let j : PTm (n+1) := var 0
  let x' := sh x
  let Q' := sh Q
  let l' := sh l
  let K' := scalarAt data.grid.order x'
  let P' := meshPairAt g.grid g.horizon (sourcePos g) (sourceNeg g) x' Q' l'
  have pairRead : sh P = P' := subst_mesh_pair (fun i => var i.succ) g x Q l
  have lengthRead : Δ ⊢[PRAAx] nodeCount g.grid (sh P) ≐ succ K' := by
    rw [pairRead]
    exact congrSucc (Prf.eqCongr g.grid.order (fun _ =>
      mesh_pair_at_input g.grid g.horizon (sourcePos g) (sourceNeg g) x' Q' l'))
  have hIndex : Δ ⊢[PRAAx] le j K' := Order.le_of_lt_succ (lt_congr (.eqRefl j) lengthRead hj)
  have point := vertex_against_chart data s J x' Q' l' (sh r) (sh target) j
    (sh X) (sh floor) (sh p) (sh v) (sh E) hIndex hGuard
  have hQ : Δ ⊢[PRAAx] le one Q' := hGuard.2.2.2.1
  have row := distance_radius_mono_same (pw_one_le hQ (succ K')) hBudget point
  have scaleRead : Syn.shift (scaledNormalizer g x) = scaledNormalizer g x' :=
    subst_scaled_normalizer (fun i => var i.succ) g x
  have orderRead : Syn.shift K = K' :=
    subst_scalar_value (fun i => var i.succ) data.grid.order x
  change Δ ⊢[PRAAx] distanceBounded
    (qmul (Syn.shift (scaledNormalizer g x)) (literalModel g (Syn.shift P) j))
    (GaussianGammaRealValues.projection (GaussianRationalHorner.evaluate (Syn.shift C) (radiusPoint j Q')))
    (sh B) (pw Q' (succ (Syn.shift K)))
  rw [show Syn.shift P = P' from pairRead, scaleRead, show Syn.shift C = _ from chartRead, orderRead]
  exact row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeUniformRows
