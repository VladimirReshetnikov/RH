import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurRowBound
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurSlices

/-! # Schur coefficients with independent tables of integration nodes

The signed numerator uses a single list of samples. For each of the
two positive sums we can use a different table and a different bound
on its length. Only the two sum comparisons enter the price. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.SchurSum.Samples

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (balance nodes node_row)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalEnergyComparison (majorizes signed_bound)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D R P C i y X Y : PTm n}

def admissible (a : Samples) (i y D R P C : PTm n) :=
  let w := inst2 a.length i y
  let p := pairT i y
  let q := inst2 a.divisor i y
  le one q ⋏ majorizes a.signed a.pair.amplitude w p p ⋏ a.pair.ratios w p P C ⋏
    le (D*C*(inst2 a.left i y*inst2 a.right i y)) (R*P*pw q two)

theorem row_price (a : Samples) (hp : Γ ⊢[PRAAx] le one P)
    (data : Γ ⊢[PRAAx] a.admissible i y D R P C)
    (first : Γ ⊢[PRAAx] le (ap2 (sumF a.pair.first) (inst2 a.length i y) (pairT i y))
      (X*inst2 a.left i y))
    (second : Γ ⊢[PRAAx] le (ap2 (sumF a.pair.second) (inst2 a.length i y) (pairT i y))
      (Y*inst2 a.right i y)) :
    Γ ⊢[PRAAx] le (D*pw (zabs (numeratorOf (inst2 a.code i y))) two)
      (X*Y*R*pw (denominatorOf (inst2 a.code i y)) two) := by
  unfold admissible at data
  dsimp only at data
  ipra_rcases data as ⟨hq,bound,ratio,scale⟩
  have rep : Γ ⊢[PRAAx] RationalArithmetic.represents (inst2 a.code i y)
      (a.signed.sum (inst2 a.length i y) (pairT i y)) (inst2 a.divisor i y) := by
    ipra_rw [code_at] using [RationalArithmetic.subst_represents]
    exact normalize_preserves_value _ _ hq
  have h := balance hq (signed_bound rep bound) hp (a.pair.estimate ratio)
    (le_congr (one_mul _).eqSymm (.eqRefl _) first)
    (le_congr (one_mul _).eqSymm (.eqRefl _) second) scale
  exact le_congr (by ipra_ring) (.eqRefl _) h

def quadrature (a : Samples) (F A B : PTm 2) (N y x L K u v D R : PTm n) : SchurSum n :=
  ⟨a.code,F,oB (nodes A),oB (nodes B),N,y,x,pairT L u,pairT K v,D,R⟩

#print axioms row_price

end LeanProofs.IPRA.Analysis.SchurSum.Samples
