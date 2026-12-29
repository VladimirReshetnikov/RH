import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBalancedTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTableTransfers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignedCentral

/-! # Approximating a fixed trace by a signed pair of actions

The commuting tests give centrality, and the two sets of transfer
matrices give the fine balances. Only the coarse comparison uses
a numerical error estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signatureDepth_ge listedWeights listedArgs listedLiftArgs
  readingContext resolvedFamily sharedDepth localFamily sharedTests deepLifts acceptedTable
  keyCount traceTable actionArgs multiplicativeAction commutingTest)
open RationalMatrixAverages (traceDifferenceWeights)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H W A B : PTm 2}
  {q p d f l s X Y j r t a L x w E v h k R c U m y b V e z : PTm n}

theorem traceApproximation_of_transfers (hf : Γ ⊢[PRAAx] field q d)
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
    (pos : Γ ⊢[PRAAx] tableTransfers companionCoefficients (localFamily G) (sharedTests G H)
      A q a d h L (readingContext q a d h v R x) c U m y)
    (neg : Γ ⊢[PRAAx] tableTransfers companionCoefficients (localFamily G) (sharedTests G H)
      B q a d h L (readingContext q a d h v R x) b V e z)
    (coarse : Γ ⊢[PRAAx] coarseComparison deepLifts (listedWeights G W) q p d f l s X Y j r t
      (keyCount q a d h) (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h v R x) w)
      (two * traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram (listedMasses G H W)
      q p d f l s X Y j r t := by
  have hp := hf.andE₂.andE₂
  have tab := resolvedFamily.accepted hp alg (le_trans (signatureDepth_ge a d h) prec) row hd fam depth
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (signatureDepth a d h)
  have central := PackedRectangle.traceDifferenceWeights.centralActions hq diff act comm act' comm'
  have bal := tableTransfers.signedBalance hp (acceptedTable.integrals tab) diff act act' pos neg
  exact traceApproximation_of_balances hf alg prec row hd fam depth central bal coarse

#print axioms traceApproximation_of_transfers

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
