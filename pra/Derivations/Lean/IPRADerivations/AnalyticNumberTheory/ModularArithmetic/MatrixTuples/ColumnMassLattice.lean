import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMassConstraints
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnLatticeComparison
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformDistance

/-! # The cell comparison from a column in the constraint kernel

Exact equality on the selected rows supplies the required comparison
at every positive precision, with no restriction on the other rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalFiberSum (columnWeight)
open RationalFiniteSum (near subst_near)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B H : PTm 2} {p a m h L u R x N W T : PTm n}

theorem latticeComparison_of_massConstraints (ht : Γ ⊢[PRAAx] le one T)
    (z : let M := massHeight p a m L
      Γ ⊢[PRAAx] matEq (matMul (massConstraints F G B H p a m h L
        (readingContext p a m h u R x) N) W M N one) (zeroMat M one) M one) :
    let y := readingContext p a m h u R x
    Γ ⊢[PRAAx] latticeComparison F G B deepLifts (listedWeights H columnWeight)
      p a m L y N (listedLiftArgs p a m h) (listedArgs L y W) T := by
  dsimp only [latticeComparison,matchedCells]
  ipra_enter [hv,hj,hit] with [ht,z] using [subst_pieceLimit,subst_chartHit,subst_pieceResidue,
    subst_pieceModulus,subst_size,subst_near,subst_cellMass,subst_standardMass,subst_orbitMinimum,
    subst_listedLiftArgs,subst_listedArgs,subst_readingContext,subst_matEq,subst_matMul,subst_zeroMat,
    subst_massConstraints,subst_massHeight,subst_ap2,subst_fstT]
  exact near.of_rationalEq ht (massConstraints.balance hv hj (massGate_on hit) z)

#print axioms latticeComparison_of_massConstraints

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
