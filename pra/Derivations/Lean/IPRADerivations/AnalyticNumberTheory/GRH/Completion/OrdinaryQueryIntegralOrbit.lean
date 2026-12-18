import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntegralSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetGram

/-! # Replace the basis of the retained cosets with a prescribed one

The support, width, place count and source shape remain those of the
original query. A real table may replace its orthonormal basis provided
its range projector is unchanged. Its chosen common denominator now
controls the length bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (columnGram)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalArithmetic (multiply)
open RationalCyclicAction (bound)
open RationalIndependentColumns (columnCap)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalRowSpanGaussianEmbedding (matrix)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadSplit.Bessel (selectedRange)
open TerminalGainArchCofinal (level)

variable (u : GaussianWitness) (r : Request) (A d : PTm 1)

def denominatorSource :=
  let v := u.cosetSource r
  let N := (querySpan r v.data.projection.span).N
  v.withBasis (matrix A N v.s) v.s

def integerProjection := (u.clearedWith r (u.integerScale r d)).compressedProjection r

def denominatorProjection := (u.denominatorSource r A).integerProjection r d

def denominatorTests :=
  let v := u.denominatorSource r A
  let e := querySpan r v.data.projection.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  le one d ⋏ v.hasDenominator r d ⋏ columnGram v.W e.N v.s ⋏
    selectedRange cosetTest v.W v.s e.q e.p ρ k e.f (u.selectedData r)

theorem denominator_withBasis {Γ : List (Fm PTm 1)}
    (h : let e := querySpan r u.data.projection.span
         Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A e.N u.s) e.N u.s) :
    let e := querySpan r u.data.projection.span
    let v := u.withBasis (matrix A e.N u.s) u.s
    Γ ⊢[PRAAx] v.hasDenominator r d :=
  GaussianMatrixEnergy.integer_realified_matrix h

theorem orbit_of_denominator (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorTests r A d) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.denominatorProjection r A d).orbit.orbitData
      r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) := by
  let v := u.cosetSource r
  let w := u.denominatorSource r A
  have src := u.coset_source r hN
  dsimp only [denominatorTests] at h
  ipra_rcases h as ⟨hd,den,cols,range⟩
  have shape := v.withBasis_shape r w.W v.s src.andE₁ (.eqRefl _)
  have raw := w.raw_of_denominator r d hN rfl rfl rfl shape src.andE₂.andE₁ den
  have tests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] selectedAverageTests r w.data cosetTest
      (u.selectedData r) w.W w.s :=
    .andI cols (.andI range src.andE₂.andE₂.andE₂.andE₂)
  have ready := w.conditions_of_cut r cosetTest (u.selectedData r) hN rfl
    (selectedAverageTests_congr_basis (v.generated_basis r A v.s) tests)
  exact (w.clearedWith r (w.integerScale r d)).orbit_of_compression r hN raw
    (w.clearedWith_compression r (w.integerScale_nonzero r d hN hd) ready)

def denominatorCap :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t (succ u.data.M)
    (level S cutoffCoordinate t (fieldDiscriminant S))
  let c := u.integerScale r d
  multiply (multiply c c) (bound (natCode one) o.placeCount)

theorem denominator_input_cap (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorTests r A d) :
    let w := (u.denominatorProjection r A d).orbit
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] columnCap w.maps.G
      (w.inputPool S t (fieldDiscriminant S)) w.maps.target w.maps.width (u.denominatorCap r d) := by
  intro w S t
  let v := u.denominatorSource r A
  have orbit := u.orbit_of_denominator r A d hN h
  have fields := query_fields r v.data hN
  dsimp only [denominatorTests] at h
  have gram := v.clearedWith_gram r (v.integerScale r d) fields.andE₁.andE₁ fields.andE₂.andE₁
    h.andE₂.andE₂.andE₁
  have p := orbit.andE₁.andE₂.andE₂
  have dim := orbit.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have proj := orbit.andE₂.andE₂.andE₁.andE₂.andE₂.andE₁
  exact blank_cap p.andE₁ p.andE₂.andE₁ proj gram dim

#print axioms denominator_withBasis
#print axioms orbit_of_denominator
#print axioms denominator_input_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
