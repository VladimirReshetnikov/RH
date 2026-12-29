import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGeneratorDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedGeneratorRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUniformReader

/-! # Shifted diagonal tests in the ordinary determinant comparison

For each cut span the basis reader is already a left inverse.
Consequently the regular-space row test discharges the trace input
to query_determinants_of_generators without further splitting data. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (radicalGram)
open OrdinaryInvolutionQueryRule (Request)
open RationalProjectedEnergy.Regular (shiftedGeneratorRows generatorRows_of_shifted)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)

def queryShiftedRows (K T K' T' k : PTm 1) :=
  let a := (markedProjection q w).span
  let b := (markedProjection q w').span
  shiftedGeneratorRows a.q a.p a.d a.f (radicalGram a.q a.d) a.m b.m
    a.basis a.reader a.metric K T a.target b.basis b.reader b.metric K' T' b.target k

theorem query_generatorRows_of_shifted {K T K' T' k : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (rows : Γ ⊢[PRAAx] queryShiftedRows q w w' K T K' T' k) :
    Γ ⊢[PRAAx] queryGeneratorRows q w w' K T K' T' k := by
  have fields := query_span_fields q w.projection.span guard
  exact generatorRows_of_shifted fields.andE₁.andE₁ fields.andE₂.andE₁
    (markedProjection q w).span.reader_left (markedProjection q w').span.reader_left rows

#print axioms query_generatorRows_of_shifted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
