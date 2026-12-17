import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFlagSteps
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankCell
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagClimb

/-! # A shared rank from one local occurrence and the flag comparisons

The comparisons depend on the action and the standard frame, but
are independent of the cut. At a proposed cut only the first image
equation is needed. The minor test is still separate. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBorderedColumns (minorBlock)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTailSystem (solvable comparisons comparisons_from steps_of_first)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X p d s j h : PTm n}

namespace RationalIntegralPlane

def flagComparisons (X p d s h : PTm n) :=
  let F := inclusions p h (s*h)
  comparisons (matMul X F d d (s*h+h)) F d zero h s

def firstBlock (X p d s j h : PTm n) :=
  let F := inclusions p h (s*h)
  solvable (matMul X F d d (s*h+h)) F d (j*h) h (j*h+h)

theorem tests_of_first (small : Γ ⊢[PRAAx] le j s)
    (tests : Γ ⊢[PRAAx] flagComparisons X p d s h)
    (first : Γ ⊢[PRAAx] firstBlock X p d s j h) :
    Γ ⊢[PRAAx] flagTests X p d (j*h) (monus (s*h) (j*h)) h :=
  tests_of_steps small (steps_of_first (comparisons_from tests small) first)

#print axioms tests_of_first

end RationalIntegralPlane

namespace PairedDiscriminants.TraceProgram

theorem rank_of_first {q : TraceProgram n} {z : FrameModel n} {x : CutData n} {u N f : PTm n}
    (small : Γ ⊢[PRAAx] le x.rank z.blocks)
    (value : Γ ⊢[PRAAx] q.termValue x z u N f X) :
    let h := two*f
    let d := u*h
    let m := x.rank*h
    let k := monus (z.blocks*h) m
    let Z := sourceProducts X N q.g z.blocks h d
    let δ := determinant (minorBlock Z m k h) m
    (Γ ⊢[PRAAx] flagComparisons X (q.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] firstBlock X (q.g*h) d z.blocks x.rank h) →
    (Γ ⊢[PRAAx] x.minor ≐ pw N h*magnitude δ) →
    (Γ ⊢[PRAAx] nonzero δ) →
    (Γ ⊢[PRAAx] q.rankCell x z u N f X) := by
  intro h d m k Z δ tests first size nz
  have flags := tests_of_first small tests first
  exact .andI value (.orI₂ (.andI small (.andI size (.andI flags nz))))

#print axioms rank_of_first

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis
