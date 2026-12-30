import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnListedTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnMassLattice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCoarseImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstrainedImage

/-! # A single matrix image test for the filtered trace approximation

Use the same signed column for both cell masses and the coarse sums.
The projection onto the constraint kernel enforces every cell identity.
Only the prescribed trace column has to be in the remaining image. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 28800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth readingContext subst_readingContext resolvedFamily
  sharedDepth localFamily sharedTests massConstraints subst_massConstraints massHeight subst_massHeight)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalFiberSum (columnWeight)
open RationalInnerInverse (constrainedImage subst_constrainedImage)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {q p d f l s X Y j r t a L x N E v h k R : PTm n}

def filteredImage (G H : PTm 2) (q p d f l s X Y j r t a h L v R x N : PTm n) :=
  let y := readingContext q a d h v R x
  let C := coarseConstraints G q a d h L y N
  let D := massConstraints companionCoefficients (localFamily G) (sharedTests G H) G q a d h L y N
  constrainedImage C D (fixedTraceColumn q p d f l s X Y j r t)
    (Tuple.total q d one) N (massHeight q a d L) one

ipra_subst filteredImage [subst_constrainedImage,subst_massConstraints,subst_coarseConstraints,
  subst_readingContext,subst_fixedTraceColumn,subst_massHeight,Tuple.subst_total]

theorem traceApproximation_of_filteredImage (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a d h) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (fit : Γ ⊢[PRAAx] filteredImage G H q p d f l s X Y j r t a h L v R x N) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (listedMasses G H columnWeight) q p d f l s X Y j r t := by
  have ht := Common.one_le_two_mul _ (traceScale_pos (Γ := Γ) q p d f l s X Y j r t)
  have bound : Γ ⊢[PRAAx] le one (cellPrecision q a d L (two * traceScale q p d f l s X Y j r t)) :=
    Common.one_le_mul _ _ (Common.one_le_succ _) (recordPrecision_pos q a d L ht)
  unfold filteredImage at fit
  have sol := constrainedImage.solve fit
  exact traceApproximation_of_listed hf alg prec row hd fam depth
    (coarseComparison_of_coarseConstraints ht sol.andE₁)
    (latticeComparison_of_massConstraints bound sol.andE₂)

#print axioms traceApproximation_of_filteredImage

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
