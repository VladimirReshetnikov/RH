import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCoarseImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidualDistance

/-! # Coarse comparison from a bound on the residual

The companion constraints may be any homogeneous system.
Use its computed solution unchanged for all coarse tuples. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (readingContext subst_readingContext listedWeights listedArgs subst_listedArgs
  deepLifts listedLiftArgs subst_listedLiftArgs subst_coarseIntegral)
open RationalInnerInverse (constrainedSolution subst_constrainedSolution constrainedResidual
  subst_constrainedResidual)
open RationalFiberSum (columnWeight)
open RationalFiniteSum (near subst_near)
open RationalMatrixAlgebra (smallEntries subst_smallEntries near_of_small_residual)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2}
  {q p d f l s X Y j r t a h u R x L N D b T : PTm n}

theorem coarseComparison_of_residual (ht : Γ ⊢[PRAAx] le one T)
    (e : let M := Tuple.total q d one
      let C := coarseConstraints G q a d h L (readingContext q a d h u R x) N
      let A := fixedTraceColumn q p d f l s X Y j r t
      Γ ⊢[PRAAx] smallEntries (constrainedResidual C D A M N b one) M one one T) :
    let M := Tuple.total q d one
    let y := readingContext q a d h u R x
    let C := coarseConstraints G q a d h L y N
    let A := fixedTraceColumn q p d f l s X Y j r t
    let W := constrainedSolution C D A M N b one
    Γ ⊢[PRAAx] coarseComparison deepLifts (listedWeights G columnWeight) q p d f l s X Y j r t N
      (listedLiftArgs q a d h) (listedArgs L y W) T := by
  dsimp only [coarseComparison]
  ipra_enter [hi] with [ht,e] using [subst_fixedTrace,subst_near,Tuple.subst_total,
    subst_tupleDual,subst_coarseIntegral,subst_listedLiftArgs,subst_listedArgs,subst_readingContext,
    subst_constrainedSolution,subst_constrainedResidual,subst_smallEntries,subst_fixedTraceColumn,
    subst_coarseConstraints]
  ipra_scope i sh Δ shifting [p,f,l,s,X,Y,j,r,t,a,h,L,u,R,x,N]
  have row := near_of_small_residual ht e hi (le_refl one)
  exact near.congr (fixedTraceColumn_at p' f' l' s' X' Y' j' r' t' hi)
    (coarseRow_product G a' h' L' u' R' x' N' _ hi) row

#print axioms coarseComparison_of_residual

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
