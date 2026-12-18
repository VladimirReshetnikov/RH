import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegralSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSeedReadout

/-! # Use a prescribed denominator for the empty source

A denominator for the original realified table suffices. The integer
lift uses the transpose of the full seed readout. The only additional
factor in the clearing is the order of the simultaneous group. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total_pos)
open GaussianMatrixEnergy (realified integer_realified_matrix)
open GaussianRationalSyntheticBounds (natCode)
open OrdinaryInvolutionQueryRule (Request)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalNaturalScaling (nat_nonzero)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy.Regular (Span)
open RationalRowSpanGaussianEmbedding (matrix)
open SpreadRamifiedIndex (LocalLift)
open TerminalReferenceGram (blank blank_columns)

variable (u : GaussianWitness) (r : Request) (d : PTm 1)

def hasDenominator :=
  let e := querySpan r u.data.projection.span
  integerRect (scaleMat (natCode d) (realified u.W e.N u.s) (e.N*two) (u.s*two))
    (e.N*two) (u.s*two)

def integerScale := natCode ((querySpan r u.data.projection.span).N*d)

theorem denominator_of_real {Γ : List (Fm PTm 1)} {A : PTm 1}
    (eq : u.W = matrix A (querySpan r u.data.projection.span).N u.s)
    (h : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A
      (querySpan r u.data.projection.span).N u.s) (querySpan r u.data.projection.span).N u.s) :
    Γ ⊢[PRAAx] u.hasDenominator r d := by
  dsimp only [hasDenominator]
  rw [eq]
  exact integer_realified_matrix h

theorem group_positive (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one (querySpan r u.data.projection.span).N := by
  have fields := query_fields r u.data hN
  exact total_pos _ _ fields.andE₁.andE₁ fields.andE₂.andE₁

theorem integerScale_nonzero (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hd : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one d) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] nonzero (u.integerScale r d) :=
  nat_nonzero _ (Common.one_le_mul _ _ (u.group_positive r hN) hd)

theorem raw_of_denominator (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (empty : u.data.src.shape = blank) (rows : u.data.src.rows = zero) (cell : u.data.src.cell = zero)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r)
    (power : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.frame.power)
    (int : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.hasDenominator r d) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.clearedWith r (u.integerScale r d)).rawSource r := by
  apply u.raw_of_lift r _ h power
  intro e S t D a o f z I X Γ steps cond
  dsimp only [a] at cond ⊢
  rw [empty,rows,cell] at cond ⊢
  exact LocalLift.raw_of_integer I steps blank_columns cond
    (Span.integer_normalized_source (W := u.W) (d := d) (s := u.s) (u.group_positive r hN) int)

#print axioms denominator_of_real
#print axioms group_positive
#print axioms integerScale_nonzero
#print axioms raw_of_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
