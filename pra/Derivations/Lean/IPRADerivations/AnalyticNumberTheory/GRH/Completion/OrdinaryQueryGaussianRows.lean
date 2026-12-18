import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSampledRotationTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRotationRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGaussianProjection

/-! # Gaussian rotation estimates at the two prime levels

Use the selected regular span only through its Gram matrix and its
compressions. All the bounds on the two error families are taken
at the complex dimension before doubling the coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (permutation factorModulus)
open GaussianMatrixEnergy
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (symmetric_matKron)
open RationalMatrixAlgebra (matEq identityMat)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)
open RationalProjectedEnergy (ProjectionData gramOp)
open RationalProjectedEnergy.ProjectionData (rawFamily rawData sampled_mass)
open RationalProjectedEnergy.Regular (Span pointAction)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep keep_zero test)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness) (v : SeedPair) (reference : Bool) (a W s : PTm 1)
  (T : Bool → PTm 2) (t : Bool → PTm 1)

def gaussianFilter (side : Bool) : ProjectionData 1 :=
  let e := (onGroup r w).projection.span
  let K := (withSeeds r w (v.extend e)).projection
  let D := if side then K.first else K.second
  D.filtered keep e.q e.p e.d e.f (sampleParameters e e.q) (sampleParameters e e.p)

def gaussianMeasurements (side : Bool) :=
  let g := w.gaussian s
  let e := (onGroup r g).projection.span
  let D := gaussianFilter r g v side
  let U := pointAction (permutation true)
  let u := pairT e.N e.args
  let z := factorModulus side (sampleParameters e e.q) (sampleParameters e e.p)
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let E := rawFamily side test U (T side)
  let d := rawData W e.N s u (t side) e.args z
  rationalLE (multiply (natCode (pw b (num 30))) (secondMoment E s e.N d))
    (natCode (D.subgroupSize*s)) ⋏
    D.unitaryBounds (T side) s (t side) ⋏
    D.defectBounds side test U (T side) W e.N s e.N b u (t side) e.args z

def gaussianLevel (side : Bool) :=
  let g := w.gaussian s
  let e := (onGroup r g).projection.span
  let D := gaussianFilter r g v side
  realizes D.model (T side) s e.N D.modelArg (t side) ⋏ gaussianMeasurements r w v W s T t side

def gaussianGramBounds :=
  let g := w.gaussian s
  let p := (onGroup r g).projection
  let e := p.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let D := gaussianFilter r g v true
  let z := factorModulus true (sampleParameters e e.q) (sampleParameters e e.p)
  D.gramBounds true test (pointAction (permutation true)) (T true) W e.N s e.N b
      (pairT e.N e.args) (t true) e.args z

def gaussianRowTests :=
  let g := w.gaussian s
  let p := (onGroup r g).projection
  localTrace r g p.first false reference a ⋏ localTrace r g p.second true reference a ⋏
    gaussianLevel r w v W s T t true ⋏ gaussianLevel r w v W s T t false ⋏
    gaussianGramBounds r w v W s T t

theorem rows_of_gaussian (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let g := w.gaussian s
    let p := (onGroup r g).projection
    let e := p.span
    ([r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionRows Span.actions (pointAction (permutation true))
      e.metric p.normalized W e.target e.N s e.N e.actionCode (pairT e.N e.args)) →
    ([r.supplyGuard r.tailOrder] ⊢[PRAAx] matEq (gramOp e.metric (sourceMetric s) p.normalized e.target (s*two))
      (realified (compressed (identityMat e.N) W (identityMat e.N) e.N s) s s) (s*two) (s*two)) →
    ([r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianRowTests r w v reference a W s T t) →
    ([r.supplyGuard r.tailOrder] ⊢[PRAAx] rotationRowTests r g v reference a) := by
  intro g p e rows gram h
  let D := gaussianFilter r g v true
  let J := gaussianFilter r g v false
  let z := sampleParameters e e.q
  let y := sampleParameters e e.p
  let l := factorModulus true z y
  let j := factorModulus false z y
  have fields := query_fields r g hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have hn := Simultaneous.Samples.size_pos e.d e.f hp
    (keep_zero (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f hp)
  have emb := Simultaneous.Samples.embedding z hq hp hn
  dsimp only [gaussianRowTests,gaussianLevel,gaussianMeasurements] at h
  ipra_rcases h as ⟨tq,tp,⟨x,mx,ux,dx⟩,⟨y',my,uy,dy⟩,gx⟩
  refine .andI (symmetric_matKron _ _ _ _ (sym s) (sym two)) (.andI
    (positivePivots_matKron _ _ _ _ (sym s) (pivots s) (sym two) (pivots two))
      (.andI tq (.andI tp ?_)))
  refine .andI (sampled_mass (D := D) true test e.args l rows x mx)
    (.andI (sampled_mass (D := J) false test e.args j rows y' my) ?_)
  refine .andI (D.sampled_nearlyUnitary true Span.actions test e.metric p.normalized e.target
    e.actionCode e.args l x emb ux) (.andI (J.sampled_nearlyUnitary false Span.actions test e.metric
      p.normalized e.target e.actionCode e.args j y' emb uy) ?_)
  exact .andI (D.sampled_gramRows true test e.args l rows gram x emb gx)
    (.andI (D.sampled_defectRows true test e.args l rows x emb dx)
      (J.sampled_defectRows false test e.args j rows y' emb dy))

#print axioms rows_of_gaussian

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
