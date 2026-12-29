import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTransferTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnAmbientTransfers

/-! # Trace approximation from two level extensions

An extension for each sign supplies the transfers simultaneously
for every row of the table. The estimate on coarse traces and
the arithmetic input to the trace filter remain explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
set_option maxRecDepth 30400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signatureDepth_ge listedWeights listedArgs listedLiftArgs
  readingContext resolvedFamily sharedDepth levelExtension deepLifts acceptedTable
  keyCount traceTable actionArgs multiplicativeAction commutingTest)
open RationalMatrixAverages (traceDifferenceWeights)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H W A B P Q : PTm 2}
  {q p d f l s X Y j r t a L x w E v h k R c U m y b V e z : PTm n}
  {u u' o o' S S' C C' J J' : PTm n}

theorem traceApproximation_of_extensions (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a d h) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W (traceTable A) (traceTable B)
      (keyCount q a d h) w (actionArgs c U m y) (actionArgs b V e z))
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (act' : Γ ⊢[PRAAx] multiplicativeAction B (pw q (signatureDepth a d h)) d e z)
    (comm' : Γ ⊢[PRAAx] commutingTest B (pw q (signatureDepth a d h)) d e z V)
    (pos : Γ ⊢[PRAAx] levelExtension A P q a d h u m y o S C U J)
    (neg : Γ ⊢[PRAAx] levelExtension B Q q a d h u' e z o' S' C' V J')
    (coarse : Γ ⊢[PRAAx] coarseComparison deepLifts (listedWeights G W) q p d f l s X Y j r t
      (keyCount q a d h) (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h v R x) w)
      (two * traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram (listedMasses G H W)
      q p d f l s X Y j r t := by
  have hp := hf.andE₂.andE₂
  have tab := resolvedFamily.accepted hp alg (le_trans (signatureDepth_ge a d h) prec) row hd fam depth
  have data := acceptedTable.integrals tab
  exact traceApproximation_of_transfers hf alg prec row hd fam depth diff act comm act' comm'
    (tableTransfers.of_extension c hp data act comm pos)
    (tableTransfers.of_extension b hp data act' comm' neg) coarse

#print axioms traceApproximation_of_extensions

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
