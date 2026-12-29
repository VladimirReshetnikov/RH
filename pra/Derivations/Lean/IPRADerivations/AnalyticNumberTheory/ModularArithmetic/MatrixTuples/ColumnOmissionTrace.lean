import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnAmbientTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnOmissionEstimates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDifferenceTable

/-! # Trace approximation using only the discarded residues

Represent each geometric term by a local matrix. The test at the
original level is compared with the full trace table. No estimate
on individual retained residues is required. -/

set_option autoImplicit false
set_option maxHeartbeats 2130000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signaturePrefix characteristicClasses deepLifts listedLiftArgs readingContext resolvedFamily sharedDepth
  levelExtension keyCount traceTable actionArgs multiplicativeAction commutingTest)
open RationalMatrixAverages (traceDifferenceWeights differenceTable)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A B P Q K I Z F D O : PTm 2}
  {q p d f l s X Y j r t a L x E v h k R c U m y b V e z : PTm n}
  {u u' o o' S S' C C' J J' N M t₀ g b₀ e₀ : PTm n}

theorem traceApproximation_of_omissionEstimates (hf : Γ ⊢[PRAAx] field q d)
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
    (classes : Γ ⊢[PRAAx] characteristicClasses K I Z q d N M t₀)
    (front : Γ ⊢[PRAAx] signaturePrefix G Z q a d h L (readingContext q a d h v R x) M t₀)
    (raw : Γ ⊢[PRAAx] coarseComparison deepLifts (differenceTable (traceTable A) (traceTable B))
      q p d f l s X Y j r t (keyCount q a d h) (listedLiftArgs q a d h)
      (pairT (actionArgs c U m y) (actionArgs b V e z)) (two * (two * traceScale q p d f l s X Y j r t)))
    (est : Γ ⊢[PRAAx] omissionEstimates G K I (differenceTable (traceTable A) (traceTable B))
      F D O q d a h L (readingContext q a d h v R x) N M t₀
      (pairT (actionArgs c U m y) (actionArgs b V e z)) g b₀ e₀
      (two * (two * traceScale q p d f l s X Y j r t))) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (listedMasses G H (differenceTable (traceTable A) (traceTable B))) q p d f l s X Y j r t := by
  have ht := Common.one_le_two_mul _ (traceScale_pos (Γ := Γ) q p d f l s X Y j r t)
  have diff := traceDifferenceWeights.canonical (Γ := Γ) (traceTable A) (traceTable B)
    (keyCount q a d h) (actionArgs c U m y) (actionArgs b V e z)
  exact traceApproximation_of_extensions hf alg prec row hd fam depth diff act comm act' comm' pos neg
    (omissionEstimates.coarse hf.andE₂.andE₂ hf.andE₂.andE₁ ht classes front raw est)

#print axioms traceApproximation_of_omissionEstimates

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
