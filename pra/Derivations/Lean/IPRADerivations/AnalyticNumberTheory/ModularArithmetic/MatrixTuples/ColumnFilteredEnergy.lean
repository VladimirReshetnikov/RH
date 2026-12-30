import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFilteredLeastSquares
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstrainedAccuracy

/-! # Trace approximation by a feasible column of weights

The mass equations must hold exactly. For the coarse trace,
a bound on the sum of squared errors suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 26300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth readingContext resolvedFamily sharedDepth localFamily
  sharedTests massConstraints massHeight)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockTriangular (zeroMat)
open RationalFiberSum (columnWeight)
open RationalInnerInverse (constrainedResidual_small)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixHorner (companionCoefficients)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (energyBound)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {q p d f l s X Y j r t a L x N E v h k R W : PTm n}

theorem traceApproximation_of_filteredEnergy (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a d h) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (z : let y := readingContext q a d h v R x
      let b := massHeight q a d L
      let D := massConstraints companionCoefficients (localFamily G) (sharedTests G H) G q a d h L y N
      Γ ⊢[PRAAx] matEq (matMul D W b N one) (zeroMat b one) b one)
    (e : let y := readingContext q a d h v R x
      let M := Tuple.total q d one
      let C := coarseConstraints G q a d h L y N
      let A := fixedTraceColumn q p d f l s X Y j r t
      Γ ⊢[PRAAx] energyBound (matSub A (matMul C W M N one) M one) M one
        (two * traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (listedMasses G H columnWeight) q p d f l s X Y j r t := by
  have ht := Common.one_le_two_mul _ (traceScale_pos (Γ := Γ) q p d f l s X Y j r t)
  exact traceApproximation_of_filteredResidual hf alg prec row hd fam depth
    (constrainedResidual_small ht z e)

#print axioms traceApproximation_of_filteredEnergy

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
