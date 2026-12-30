import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotExtension
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPairedExpansions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanPowerPreservation

/-! # Exact local traces for the two powers in a generator test

The two commutation hypotheses on the selected span suffice
for every power of the symmetrized test followed by a positive
power of the second generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1390000
set_option maxRecDepth 25300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth kernelWeight)
open RationalInvariantSubspace (extension)
open RationalMetricTraceInequalities (powerTest)
open RationalProjectedEnergy.Regular (Span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {j r t K T : PTm n}

def generatorTest (b : Span n) (K T i u w : PTm n) :=
  testProduct b.q b.p b.d b.f b.m
    (extension b.basis b.reader (powerTest b.metric K b.target i) b.rows b.target)
    (extension b.basis b.reader T b.rows b.target) u w

theorem generatorTest.exactTrace (b : Span n) (a h i u w : PTm n)
    (hf : Γ ⊢[PRAAx] field b.q b.d) (hp : Γ ⊢[PRAAx] le two b.p)
    (hj : Γ ⊢[PRAAx] lt j b.f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total b.q b.d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total b.q b.d one) (monus b.f (succ j))*Tuple.total b.p b.d b.f))
    (pk : Γ ⊢[PRAAx] RationalProjectedEnergy.preserves Span.actions K b.N b.target b.actionCode)
    (pt : Γ ⊢[PRAAx] RationalProjectedEnergy.preserves Span.actions T b.N b.target b.actionCode) :
    let Q := pw b.q (signatureDepth a b.d h)
    let X := generatorTest b K T i u w
    Γ ⊢[PRAAx] exactSlotTrace residueProgram b.q b.p b.d b.f j r t a h (kernelWeight b.q b.d a h)
      (slotExtension b.q b.p b.d b.f j r t b.m X a h) (Tuple.total Q b.d one) (pairT Q b.d) b.m X :=
  slotExtension.exactTrace a h hf hp hj hr ht (b.preserves_generatorProduct i u w hf.andE₁ hp pk pt)

#print axioms generatorTest.exactTrace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
