import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratedGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaledCandidates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSeedMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredGram

/-! # Column lengths for the ordinary coset projection

The realified coset columns are orthonormal before clearing. Restoring
the clearing and applying the cyclic differences gives a bound independent
of the chosen greedy basis and of the matrix entries of the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalSyntheticBounds (natCode)
open GaussianMatrixEnergy (realified columnGram)
open RationalProjectedEnergy.Regular (Span)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArithmetic (multiply)
open RationalCyclicAction (bound scaled_euclidean)
open RationalIndependentColumns (columnCap)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadColumnBasis (seed_rotations seed_cap sumWidth unitClasses unitFactors)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMetricTraceInequalities (orthProjector)
open TerminalReferenceGram (blank)
open SpreadRamifiedIndex (pool)
open TerminalGainArchCofinal (level)
open TerminalReferenceGram (blank_columns)

variable (u : GaussianWitness) (r : Request)

def cosetCap :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t (succ u.data.M) (level S cutoffCoordinate t (fieldDiscriminant S))
  let c := (u.cosetSource r).clearing r
  multiply (multiply c c) (bound (natCode one) o.placeCount)

theorem clearedWith_gram (c : PTm 1) {Γ : List (Fm PTm 1)}
    (hq : Γ ⊢[PRAAx] le two (querySpan r u.data.projection.span).q)
    (hp : Γ ⊢[PRAAx] le two (querySpan r u.data.projection.span).p)
    (cols : Γ ⊢[PRAAx] columnGram u.W (querySpan r u.data.projection.span).N u.s) :
    let a := ((u.clearedWith r c).compressedProjection r).orbit.maps
    Γ ⊢[PRAAx] matEq (metricGram a.G a.Z a.target a.width)
      (scaleMat (multiply c c) (identityMat a.width) a.width a.width) a.width a.width := by
  intro a
  let e := querySpan r u.data.projection.span
  let X := realified (Span.normalizedSource c u.W e.N u.s) e.N u.s
  let g := e.generated X two (u.s*two)
  have width : a.width = u.s*two := rfl
  have span : ((u.clearedWith r c).compressedProjection r).projection.span = g := rfl
  have metric : a.G = g.metric := congrArg Span.metric span
  have target : a.target = g.target := congrArg Span.target span
  have cols_eq : a.Z = g.originalColumns := rfl
  rw [width,metric,target,cols_eq]
  exact e.normalized_gram c hq hp cols

theorem average_gram {Γ : List (Fm PTm 1)}
    (hq : Γ ⊢[PRAAx] le two (querySpan r u.data.projection.span).q)
    (hp : Γ ⊢[PRAAx] le two (querySpan r u.data.projection.span).p)
    (cols : Γ ⊢[PRAAx] columnGram u.W (querySpan r u.data.projection.span).N u.s) :
    let a := (u.averageProjection r).orbit.maps
    let c := u.clearing r
    Γ ⊢[PRAAx] matEq (metricGram a.G a.Z a.target a.width)
      (scaleMat (multiply c c) (identityMat a.width) a.width a.width) a.width a.width :=
  u.clearedWith_gram r (u.clearing r) hq hp cols

theorem coset_gram (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let a := (u.cosetProjection r).orbit.maps
    let c := (u.cosetSource r).clearing r
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] matEq (metricGram a.G a.Z a.target a.width)
      (scaleMat (multiply c c) (identityMat a.width) a.width a.width) a.width a.width := by
  intro a c
  let v := u.cosetSource r
  have fields := query_fields r v.data hN
  have src := u.coset_source r hN
  have eq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] (v.generated r).W ≐ v.W :=
    (u.seeded r (pred (u.selectedCopies r))).generated_coset r (u.selectedGroups r)
  have cols := selectedAverageTests_congr_basis eq.eqSymm src.andE₂.andE₂
  exact v.average_gram r fields.andE₁.andE₁ fields.andE₂.andE₁ cols.andE₁

theorem blank_cap {Γ : List (Fm PTm 1)} {s z f B G Z c P m : PTm 1}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (sim : Γ ⊢[PRAAx] matEq (metricGram G Z m s)
      (scaleMat (multiply c c) (identityMat s) s s) s s)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth blank zero zero (pw (succ z) f * B)) :
    Γ ⊢[PRAAx] columnCap G (pool blank zero zero (unitClasses blank zero B)
      (unitFactors one f B) one f z B P Z m s) m s (multiply (multiply c c) (bound (natCode one) f)) := by
  have laws := seed_rotations blank_columns dim
  exact scaled_euclidean gs gp pr sim laws.andE₁ laws.andE₂ (seed_cap blank_columns dim)

theorem coset_input_cap (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let w := (u.cosetProjection r).orbit
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] columnCap w.maps.G
      (w.inputPool S t (fieldDiscriminant S)) w.maps.target w.maps.width (u.cosetCap r) := by
  intro w S t
  have h := u.coset_orbit_data r hN
  have p := h.andE₁.andE₂.andE₂
  have shape := h.andE₂.andE₁
  have dim := shape.andE₂.andE₂.andE₂.andE₂.andE₁
  have proj := h.andE₂.andE₂.andE₁.andE₂.andE₂.andE₁
  have cap := blank_cap p.andE₁ p.andE₂.andE₁ proj (u.coset_gram r hN) dim
  exact cap

theorem coset_direct {v : PTm 1} (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (test : [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.cosetProjection r).orbit.measuredPowerTest
      r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)
      (zabs (numeratorOf (u.cosetCap r))) (denominatorOf (u.cosetCap r)) v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.cosetProjection r).orbit.directVolumeTest
      r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) v :=
  (u.cosetProjection r).direct_of_cap _ _ _ (u.coset_orbit_data r hN) (u.coset_input_cap r hN) test

#print axioms clearedWith_gram
#print axioms average_gram
#print axioms coset_gram
#print axioms coset_input_cap
#print axioms coset_direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
