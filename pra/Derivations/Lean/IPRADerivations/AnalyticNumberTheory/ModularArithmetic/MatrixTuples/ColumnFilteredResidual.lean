import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFilteredImage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCoarseResidual

/-! # A finite residual bound for the filtered local trace

The error is the projection of the fixed trace column along
the attainable coarse sums. Its size can be tested before
constructing any weights or comparing individual chart cells. -/

set_option autoImplicit false
set_option maxHeartbeats 1590000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth readingContext subst_readingContext resolvedFamily
  sharedDepth localFamily sharedTests massConstraints subst_massConstraints massHeight subst_massHeight)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalFiberSum (columnWeight)
open RationalInnerInverse (constrainedResidual subst_constrainedResidual constrainedSolution
  constrainedImage_iff_zero)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra (matEq smallEntries)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {q p d f l s X Y j r t a L x N E v h k R : PTm n}

def filteredResidual (G H : PTm 2) (q p d f l s X Y j r t a h L v R x N : PTm n) :=
  let y := readingContext q a d h v R x
  let C := coarseConstraints G q a d h L y N
  let D := massConstraints companionCoefficients (localFamily G) (sharedTests G H) G q a d h L y N
  constrainedResidual C D (fixedTraceColumn q p d f l s X Y j r t)
    (Tuple.total q d one) N (massHeight q a d L) one

ipra_subst filteredResidual [subst_constrainedResidual,subst_massConstraints,subst_coarseConstraints,
  subst_readingContext,subst_fixedTraceColumn,subst_massHeight,Tuple.subst_total]

theorem filteredImage_iff_residual_zero :
    (Γ ⊢[PRAAx] filteredImage G H q p d f l s X Y j r t a h L v R x N) ↔
    (Γ ⊢[PRAAx] matEq (filteredResidual G H q p d f l s X Y j r t a h L v R x N)
      (zeroMat (Tuple.total q d one) one) (Tuple.total q d one) one) := by
  unfold filteredImage filteredResidual
  exact constrainedImage_iff_zero

theorem traceApproximation_of_filteredResidual (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a d h) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (e : Γ ⊢[PRAAx] smallEntries (filteredResidual G H q p d f l s X Y j r t a h L v R x N)
      (Tuple.total q d one) one one (two * traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (listedMasses G H columnWeight) q p d f l s X Y j r t := by
  have ht := Common.one_le_two_mul _ (traceScale_pos (Γ := Γ) q p d f l s X Y j r t)
  have bound : Γ ⊢[PRAAx] le one (cellPrecision q a d L (two * traceScale q p d f l s X Y j r t)) :=
    Common.one_le_mul _ _ (Common.one_le_succ _) (recordPrecision_pos q a d L ht)
  let y := readingContext q a d h v R x
  let C := coarseConstraints G q a d h L y N
  let D := massConstraints companionCoefficients (localFamily G) (sharedTests G H) G q a d h L y N
  let A := fixedTraceColumn q p d f l s X Y j r t
  have z := constrainedSolution.zero (Γ := Γ) C D A (Tuple.total q d one) N (massHeight q a d L) one
  unfold filteredResidual at e
  exact traceApproximation_of_listed hf alg prec row hd fam depth
    (coarseComparison_of_residual ht e) (latticeComparison_of_massConstraints bound z)

#print axioms filteredImage_iff_residual_zero
#print axioms traceApproximation_of_filteredResidual

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
