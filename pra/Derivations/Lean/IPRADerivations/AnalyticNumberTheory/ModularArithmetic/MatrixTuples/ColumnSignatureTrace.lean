import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnAmbientTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSignatureEstimate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDifferenceTable

/-! # From a signed action and a controlled expansion to trace approximation

Use the difference of the actual trace tables. A finite expansion
need only match these tables after collecting common signatures.
Only its unfiltered total and a tail envelope are estimated separately. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 33700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signaturePrefix readingContext resolvedFamily sharedDepth
  levelExtension keyCount traceTable actionArgs multiplicativeAction commutingTest)
open RationalMatrixAverages (traceDifferenceWeights differenceTable)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A B P Q K F D : PTm 2}
  {q p d f l s X Y j r t a L x E v h k R c U m y b V e z : PTm n}
  {u u' o o' S S' C C' J J' N t₀ g e₀ : PTm n}

theorem traceApproximation_of_signatureEstimates (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a d h) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (act' : Γ ⊢[PRAAx] multiplicativeAction B (pw q (signatureDepth a d h)) d e z)
    (comm' : Γ ⊢[PRAAx] commutingTest B (pw q (signatureDepth a d h)) d e z V)
    (pos : Γ ⊢[PRAAx] levelExtension A P q a d h u m y o S C U J)
    (neg : Γ ⊢[PRAAx] levelExtension B Q q a d h u' e z o' S' C' V J')
    (front : Γ ⊢[PRAAx] signaturePrefix G K q a d h L (readingContext q a d h v R x) N t₀)
    (est : Γ ⊢[PRAAx] signatureEstimates G K F D (differenceTable (traceTable A) (traceTable B))
      q p d f l s X Y j r t a h L (readingContext q a d h v R x)
      (pairT (actionArgs c U m y) (actionArgs b V e z)) N t₀ g e₀
      (two * traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (listedMasses G H (differenceTable (traceTable A) (traceTable B))) q p d f l s X Y j r t := by
  have ht := Common.one_le_two_mul _ (traceScale_pos (Γ := Γ) q p d f l s X Y j r t)
  have diff := traceDifferenceWeights.canonical (Γ := Γ) (traceTable A) (traceTable B)
    (keyCount q a d h) (actionArgs c U m y) (actionArgs b V e z)
  exact traceApproximation_of_extensions hf alg prec row hd fam depth diff act comm act' comm' pos neg
    (signatureEstimates.coarse ht front est)

#print axioms traceApproximation_of_signatureEstimates

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
