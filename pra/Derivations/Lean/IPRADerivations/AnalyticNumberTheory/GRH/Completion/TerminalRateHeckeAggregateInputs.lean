import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeAggregateHeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeRationalPrices

/-! # Input data for the aggregate valuation test

The chart and the schedule use only the two counts, the signed rows
and the cost of the rational lift multiplier. The multiplier is reduced
to its finite part, so no hypotheses about its support are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open RationalFinitePart (family finiteRow)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftCompression (Lift)
open RationalLogarithmRate (scalarFactors)
open SignedPrimeHeight (ScalarLevel NormList Evaluation)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLocalHeight (Chart)

structure AggregateInputs where
  P : PTm 1
  M : PTm 2
  u : PTm 1
  rows : ZB
  f : PTm 1
  h : PTm 1

namespace AggregateInputs

variable {Γ : List (Fm PTm 1)} (d : AggregateInputs)

private def unitEval : Evaluation := ⟨one,zero,⟨zero,zero⟩,⟨zero,zero⟩⟩

private def slots (k : PTm 1) : HeckeSlots := ⟨k,unitEval,zero,zero,⟨zero,zero⟩⟩

/-- The chart uses the two counts. Fill the unused algebraic slots by units. -/
def models : NormModels :=
  let X : ScalarLevel := ⟨one,scalarOne,scalarOne,zero⟩
  let U := X.comparison (Lift.scalar d.M) d.u
  let factors : NormList := ⟨scalarOne,zero,one⟩
  ⟨X.model,X.unit.model,U,zero,zero,slots d.f,slots d.h,factors,factors⟩

/-- The scheduled comparison installs its own norm and projection. -/
def prices (N K : PTm 1) : PriceInputs :=
  let unit : NormInput := ⟨one,zero,zero,one,one,one,one,one,one,ZT.ofNat zero⟩
  let line : SignedPrimeHeight.Projection 2 := ⟨one,one,one,one,one,one,one,one,one,one⟩
  ⟨unit,line,unitEval,unitEval,zero,zero,zero,zero,one,one,zero,one,one,one,ZT.ofNat zero,
    d.rows,finiteRow d.M d.u N K,d.rows⟩

def tests (s : Inputs) (t B : PTm 1) (o : SourceData) (z : Chart) (v q₁ q₂ : PTm 1) (R : ZB) :=
  d.models.aggregate s t B o z v q₁ q₂ R d.M d.u

theorem log (m N K : PTm 1) (hd : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scalarFactors (family d.M) (d.prices N K).cost m (pairT N d.u) K (var 0) :=
  RationalFinitePart.factors d.M d.u N K m hd

def ofCyclic (a : CyclicInputs) (E : LocalField) (N : PTm 1) (R : ZB) : AggregateInputs :=
  ⟨E.power N,a.U.L.factor,a.U.u,R,a.F.count,a.H.count⟩

#print axioms log

end AggregateInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
