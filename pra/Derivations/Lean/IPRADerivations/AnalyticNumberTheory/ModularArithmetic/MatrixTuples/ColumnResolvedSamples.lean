import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSampleErrors
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMatchingSupport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOrbitWeight

/-! # A trace approximation from matching samples and class representatives

The samples need only match the fixed power traces of the listed
prototypes. The table of rational values is arbitrary. Reading its
entries at least conjugates makes the weight central exactly, even
when the entries themselves are approximations. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 26800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (pieceDepth pieceModulus pieceModulus_ge_two signatureWeight localFamily
  sharedTests readingContext resolvedFamily sharedDepth acceptedTable matchingSupport orbitWeight
  orbitArgs orbitWeight_central)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow splitAtEveryPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D G H K J W : PTm 2}
  {q p d f l s X Y j r t a L x N y w u C E v h k R : PTm n}

theorem traceApproximation_of_matching (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (split : Γ ⊢[PRAAx] splitAtEveryPrecision q E v h)
    (support : Γ ⊢[PRAAx] matchingSupport G K J q E v d h L x N y)
    (e : Γ ⊢[PRAAx] sampleErrors companionCoefficients (orbitWeight D)
      (localFamily G) (sharedTests G H) (localFamily K) W q p d f l s X Y j r t a L
      (readingContext q a d h v R x) N (readingContext q a d h v R y) w
      (orbitArgs (pieceModulus q a) d u) C (traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (massEntries (unitDensity (signatureWeight (orbitWeight D))) (splitTerms (localFamily G)
        (sharedTests G H))) q p d f l s X Y j r t := by
  have hp := hf.andE₂.andE₂
  have tab := resolvedFamily.accepted hp alg prec row hd fam depth
  have cover := matchingSupport.chartSupport hp alg prec row hd fam depth split support
  exact traceApproximation_of_samples hf (acceptedTable.integrals tab) cover
    (orbitWeight_central D d u (pieceModulus_ge_two a hp)) e

#print axioms traceApproximation_of_matching

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
