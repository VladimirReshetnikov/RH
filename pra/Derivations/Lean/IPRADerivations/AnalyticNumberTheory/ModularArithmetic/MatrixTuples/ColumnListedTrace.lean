import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSampleTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedSupport

/-! # A trace comparison from one filtered table of weights

Use the same filtered table for the coarse tests and for the two
lattice coordinates of each cell. Coverage follows from the
signature test. Both error bounds are on sums of weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signatureDepth_ge listedWeights listedArgs listedLiftArgs
  readingContext resolvedFamily sharedDepth localFamily sharedTests deepLifts acceptedTable
  signatureWeight orbitWeight orbitWeight_central standardWeights standardArgs pieceModulus_ge_two)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H W : PTm 2}
  {q p d f l s X Y j r t a L x N w E v h k R : PTm n}

def listedMasses (G H W : PTm 2) : PTm 2 :=
  massEntries (unitDensity (signatureWeight (orbitWeight
    (standardWeights deepLifts (listedWeights G W))))) (splitTerms (localFamily G) (sharedTests G H))

theorem traceApproximation_of_listed (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a d h) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (coarse : Γ ⊢[PRAAx] coarseComparison deepLifts (listedWeights G W) q p d f l s X Y j r t N
      (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h v R x) w)
      (two * traceScale q p d f l s X Y j r t))
    (cells : Γ ⊢[PRAAx] latticeComparison companionCoefficients (localFamily G) (sharedTests G H)
      deepLifts (listedWeights G W) q a d L (readingContext q a d h v R x) N
      (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h v R x) w)
      (cellPrecision q a d L (two * traceScale q p d f l s X Y j r t))) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram (listedMasses G H W)
      q p d f l s X Y j r t := by
  have hp := hf.andE₂.andE₂
  have ht := traceScale_pos (Γ := Γ) q p d f l s X Y j r t
  have tab := resolvedFamily.accepted hp alg (le_trans (signatureDepth_ge a d h) prec) row hd fam depth
  have cover := listedWeights.support W N w hp alg prec row hd fam depth
  let V := standardWeights deepLifts (listedWeights G W)
  let z := standardArgs q a d N (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h v R x) w)
  exact traceApproximation_of_weighted (D := orbitWeight V) (C := scalarOne)
    (u := PackedRectangle.orbitArgs (PackedRectangle.pieceModulus q a) d z)
    hf (acceptedTable.integrals tab) cover (orbitWeight_central V d z (pieceModulus_ge_two a hp))
    (sampleErrors.of_comparisons hp ht coarse cells)

#print axioms traceApproximation_of_listed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
