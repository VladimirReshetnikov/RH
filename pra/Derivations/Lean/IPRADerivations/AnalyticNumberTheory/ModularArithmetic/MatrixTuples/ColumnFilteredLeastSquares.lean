import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFilteredResidual
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstrainedLeastSquares

/-! # Best squared trace error under the cell equations

Any signed prediction satisfying the homogeneous constraints gives
an upper bound for the total squared error of the computed weights.
The comparison has no factor depending on the number of deep codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
set_option maxRecDepth 23400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (readingContext localFamily sharedTests massConstraints massHeight)
open RationalArgmin (rationalLE)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (constrainedResidual constrainedResidual_least constrainedResidual_shift)
open RationalMatrixAlgebra (identityMat matEq matMul)
open RationalMatrixHorner (companionCoefficients)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (hsNormSq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {q d a h L v R x N W : PTm n}

theorem filteredResidual_shift (p f l s X Y j r t : PTm n)
    (z : let y := readingContext q a d h v R x
      let b := massHeight q a d L
      let D := massConstraints companionCoefficients (localFamily G) (sharedTests G H) G q a d h L y N
      Γ ⊢[PRAAx] matEq (matMul D W b N one) (zeroMat b one) b one) :
    let y := readingContext q a d h v R x
    let M := Tuple.total q d one
    let D := massConstraints companionCoefficients (localFamily G) (sharedTests G H) G q a d h L y N
    let C := coarseConstraints G q a d h L y N
    let A := fixedTraceColumn q p d f l s X Y j r t
    let E := matSub A (matMul C W M N one) M one
    Γ ⊢[PRAAx] matEq (constrainedResidual C D E M N (massHeight q a d L) one)
      (filteredResidual G H q p d f l s X Y j r t a h L v R x N) M one := by
  intro y M D C A E
  exact constrainedResidual_shift C A M z

theorem filteredResidual_least (p f l s X Y j r t : PTm n)
    (z : let y := readingContext q a d h v R x
      let b := massHeight q a d L
      let D := massConstraints companionCoefficients (localFamily G) (sharedTests G H) G q a d h L y N
      Γ ⊢[PRAAx] matEq (matMul D W b N one) (zeroMat b one) b one) :
    let y := readingContext q a d h v R x
    let M := Tuple.total q d one
    let C := coarseConstraints G q a d h L y N
    let A := fixedTraceColumn q p d f l s X Y j r t
    let E := matSub A (matMul C W M N one) M one
    let Z := filteredResidual G H q p d f l s X Y j r t a h L v R x N
    Γ ⊢[PRAAx] rationalLE (hsNormSq (identityMat M) (identityMat one) Z M one)
      (hsNormSq (identityMat M) (identityMat one) E M one) := by
  intro y M C A E Z
  exact constrainedResidual_least C A M z

#print axioms filteredResidual_shift
#print axioms filteredResidual_least

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
