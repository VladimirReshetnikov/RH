import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryVertices

/-! Read the physical pole, spectral coordinate and two observation
clocks on the paired query grid. The horizon guard holds on that same
grid before the vertex or barrier clock is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryRead

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightPrincipalChart (chart_vertex_point)
open FarRightValue (explicitPart)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (meshScale nodeDen nodeNum)
open PrimeRemainderMellinDirichletPrefix (panels)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedHorizontalContourGeometry (centered point)
open RHContourChartPoles (pole)
open RHContourMellinExplicit (explicit)
open RHContourMellinModel (normalizer)
open RHContourMellinTaylor (order)
open RHContourQuery (atPoint fixed argument lift lifted)
open RHContourQuerySeed (parts)
open RHContourShortCutoff (bits)
open RHContourShortGrid (cutoff gridClock logClock)
open SignedGammaWindowSelection.Grid (scalarAt)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem physical (J a b j C E K κ f : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] explicitPart K (radiusPoint C E) κ f (point a b j (b*one)) ≐
      explicitPart K (chartPole (chartOrigin J) (pole J C E)) κ f
        (chartPoint (chartOrigin J) (centeredVertex J b one a j)) := by
  have beta : Γ ⊢[PRAAx] chartPole (chartOrigin J) (pole J C E) ≐ radiusPoint C E := by
    ipra_gauss_eq with [hE] using [chartPole,chartOrigin,pole,centered,radiusPoint,radiusNumerator]
  ipra_rw [beta,chart_vertex_point J a b j one hb] using [explicitPart]

variable (qF dF bF rF extraF : PTm 1)

theorem clocks (x a j m : PTm n) (hr : Γ ⊢[PRAAx] scalarAt rF x ≐ succ m) :
    let q := scalarAt qF x
    let b := scalarAt bF x
    let d := scalarAt dF x
    let r := scalarAt rF x
    let e := scalarAt extraF x
    let g := fixed qF dF bF rF extraF
    let y := atPoint x a j
    let N := panels g (cutoff q b r) y
    Γ ⊢[PRAAx] scalarAt g.offset y ≐ zero ⋏
      scalarAt g.gridClock y ≐ gridClock q b (succ m) e ⋏
      scalarAt g.logClock y ≐ logClock q d b (succ m) e ⋏
      le (meshScale g y*(nodeNum g N y+nodeDen g y)) (scalarAt g.source.horizon y) := by
  intro q b d r e g y N
  let l := bits q b r
  have read := RHContourShortGrid.read (Γ := Γ) (lift qF) (lift dF) (lift bF) (lift rF)
    (lift extraF) y
  have eq := lifted (Γ := Γ) qF x a j
  have ed := lifted (Γ := Γ) dF x a j
  have eb := lifted (Γ := Γ) bF x a j
  have er := (lifted rF x a j).eqTrans hr
  have ee := lifted (Γ := Γ) extraF x a j
  have base := RHContourQueryReady.at_vertex (Γ := Γ) qF dF bF rF extraF x a j zero
    (order zero l zero) zero (by ipra_le! using [RHContourMellinPayment.cost,
      RHContourMellinTaylor.radius]) (le_refl _)
  refine .andI read.andE₁ (.andI (read.andE₂.andE₁.eqTrans ?_)
    (.andI (read.andE₂.andE₂.andE₁.eqTrans ?_) base.andE₁.andE₂.andE₁))
  · unfold y q b e
    ipra_congr! with [eq,eb,er,ee]
  · unfold y q d b e
    ipra_congr! with [eq,ed,eb,er,ee]

theorem as_parts (x J t C E K κ m T a j : PTm n) :
    let b := scalarAt bF x
    let q := scalarAt qF x
    let f := normalizer q
    let g := fixed qF dF bF rF extraF
    let y := atPoint x a j
    let N := panels g (cutoff q b (scalarAt rF x)) y
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] le one E) →
    (Γ ⊢[PRAAx] distanceBounded (explicit g g.logClock (argument bF) (lift bF*lift bF)
      N y t C E K κ f) (explicitPart K (radiusPoint C E) κ f (point a b j (b*one))) T (unit m)) →
    (Γ ⊢[PRAAx] parts qF dF bF rF extraF x J t C E K κ m T a j) := by
  intro b q f g y N hb hE h
  exact distance_congr (.eqRefl _) (physical J a b j C E K κ f hb hE) (.eqRefl _) (.eqRefl _) h

#print axioms physical
#print axioms clocks
#print axioms as_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryRead
