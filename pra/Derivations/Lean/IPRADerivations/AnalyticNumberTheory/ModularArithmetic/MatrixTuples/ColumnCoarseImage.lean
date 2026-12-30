import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCoarseConstraints
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSampleTrace
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformDistance

/-! # Recover the coarse comparison from the column equation

The entries of the prescribed column are signed traces.
The comparison follows at any positive precision from equality
of rational values in the matrix equation. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 26700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (readingContext subst_readingContext listedWeights listedArgs subst_listedArgs
  deepLifts listedLiftArgs subst_listedLiftArgs subst_coarseIntegral)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiberSum (columnWeight)
open RationalFiniteSum (near subst_near)
open RationalMatrixAlgebra (matEq matMul matEq_at subst_matEq subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G : PTm 2}
  {q p d f l s X Y j r t a h u R x L N W T : PTm n}

theorem coarseComparison_of_coarseConstraints (ht : Γ ⊢[PRAAx] le one T)
    (eq : let M := Tuple.total q d one
      Γ ⊢[PRAAx] matEq (fixedTraceColumn q p d f l s X Y j r t)
        (matMul (coarseConstraints G q a d h L (readingContext q a d h u R x) N) W M N one) M one) :
    Γ ⊢[PRAAx] coarseComparison deepLifts (listedWeights G columnWeight) q p d f l s X Y j r t N
      (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h u R x) W) T := by
  unfold coarseComparison
  ipra_enter [hi] with [ht,eq] using [subst_fixedTrace,subst_near,Tuple.subst_total,
    subst_tupleDual,subst_coarseIntegral,subst_listedLiftArgs,subst_listedArgs,subst_readingContext,
    subst_matEq,subst_matMul,subst_fixedTraceColumn,subst_coarseConstraints]
  ipra_scope i sh Δ shifting [p,f,l,s,X,Y,j,r,t,a,h,L,u,R,x,N,W]
  have row := matEq_at eq hi (le_refl one)
  have val := fixedTraceColumn_at p' f' l' s' X' Y' j' r' t' hi
  have prod := coarseRow_product G a' h' L' u' R' x' N' W' hi
  exact near.of_rationalEq ht (rationalEq_trans (rationalEq_of_eq val.eqSymm)
    (rationalEq_trans row (rationalEq_of_eq prod)))

#print axioms coarseComparison_of_coarseConstraints

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
