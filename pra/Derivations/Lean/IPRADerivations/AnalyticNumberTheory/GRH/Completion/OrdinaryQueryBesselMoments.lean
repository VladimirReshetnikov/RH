import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMomentRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAxisCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselCount

/-! # Normalizing the ordinary moments by the retained group

Parameterize the frame estimate by the order of the middle groups.
Its identity amount is then the actual number of samples times the
matrix dimension. The exact index gives an entrywise precision for
approximating the residual over the whole group. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open FinalLevelPlaceCount (fullCount)
open GaussianMatrixEnergy (differences differenceData secondMoment levelRadius samplePrecision
  sampled_of_precision)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open ModularArithmetic.ColumnFrames (tupleOrder)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkFilling (bessel)
open SpreadLinkRatio (unipotent)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep indexFactor)

variable (r : Request) (w : RegularWitness)

def sampleCount :=
  let e := querySpan r w.projection.span
  Simultaneous.Samples.length keep e.q e.p e.d e.f (sampleParameters e e.q) (sampleParameters e e.p)

def middleOrder :=
  let e := querySpan r w.projection.span
  let k := sourceRank cutoffCoordinate
  tupleOrder e.q k e.f * tupleOrder e.p k e.f

def sampleRatio :=
  let e := querySpan r w.projection.span
  let k := sourceRank cutoffCoordinate
  let ρ := rank (nearRank cutoffCoordinate)
  indexFactor e.q ρ k e.f * indexFactor e.p ρ k e.f

def sampleParametersAt (R s L C P : PTm 1) :=
  momentParameters r r.tailOrder R s L (middleOrder r w) C P

theorem sample_count (R s L C P : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let a := sampleParametersAt r w R s L C P
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] sampleCount r w ≐ a.B*unipotent a.level a.f a.ρ a.k := by
  intro a
  let e := querySpan r w.projection.span
  have hf : a.f = e.f := by
    change fullCount r.movingInputs.leftModulus cutoffCoordinate = fullCount (num 18480) cutoffCoordinate
    rw [query_modulus r]
  rw [hf]
  exact (sample_orders r w hN).andE₂

theorem sample_identity (R s L C P : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] sampleCount r w*s ≐
      (sampleParametersAt r w R s L C P).identityAmount :=
  congrMul (sample_count r w R s L C P hN) (.eqRefl _)

def cutoffPrecision (s : PTm 1) :=
  let a := sampleParametersAt r w one s one one one
  samplePrecision (pw a.b (num 20)) (sampleRatio r w) s

theorem sample_gap (X Y : PTm 2) (s x y : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (approx : [r.supplyGuard r.tailOrder] ⊢[PRAAx] levelRadius (differences X Y) s
      (querySpan r w.projection.span).N (differenceData s x y) one (cutoffPrecision r w s)) :
    let e := querySpan r w.projection.span
    let a := sampleParametersAt r w one s one one one
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] rationalLE (multiply (natCode (pw a.b (num 40)))
      (secondMoment (differences X Y) s e.N (differenceData s x y))) (natCode (sampleCount r w*s)) := by
  intro e a
  have src := r.supply_sources r.tailOrder
  have b := SpreadBesselCofinal.base _ _ _ src.andE₁ src.andE₂ (r.supply_large r.tailOrder)
  have hb : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one a.b := le_trans (by ipra_le!) b.andE₁
  have h := sampled_of_precision (sample_index r w hN) (pw_one_le hb (num 20)) approx
  exact rationalLE_congr (multiply_congr (natCode_congr (by ipra_pow_eq)) (.eqRefl _)) (.eqRefl _) h

#print axioms sample_identity
#print axioms sample_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
