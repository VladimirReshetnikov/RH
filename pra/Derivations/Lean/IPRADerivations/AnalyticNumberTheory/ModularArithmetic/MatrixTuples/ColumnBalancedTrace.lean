import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTableBalances
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnListedTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCoarseTransfer

/-! # Approximating a fixed trace from a balanced table

It suffices to compare the actual trace at the coarse residues.
At the finer cells, centrality and the raw balances give exact
equality, independently of the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signatureDepth_ge listedWeights listedArgs listedLiftArgs
  readingContext resolvedFamily sharedDepth localFamily sharedTests deepLifts acceptedTable
  centralUnits keyCount)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H W : PTm 2}
  {q p d f l s X Y j r t a L x w E v h k R : PTm n}

theorem traceApproximation_of_balances (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField E v h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a d h) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k E v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q E v d h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (central : Γ ⊢[PRAAx] centralUnits W (pw q (signatureDepth a d h)) d w)
    (bal : Γ ⊢[PRAAx] tableBalances companionCoefficients (localFamily G) (sharedTests G H)
      W q a d h L (readingContext q a d h v R x) w)
    (coarse : Γ ⊢[PRAAx] coarseComparison deepLifts (listedWeights G W) q p d f l s X Y j r t
      (keyCount q a d h) (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h v R x) w)
      (two * traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram (listedMasses G H W)
      q p d f l s X Y j r t := by
  have hp := hf.andE₂.andE₂
  have tab := resolvedFamily.accepted hp alg (le_trans (signatureDepth_ge a d h) prec) row hd fam depth
  have ht := traceScale_pos (Γ := Γ) q p d f l s X Y j r t
  have bound := le_trans (Common.one_le_mul _ _ Common.one_le_two ht) (cellPrecision_ge q a d L _)
  have cells := tableBalances.comparison G v R x hp bound (acceptedTable.integrals tab) central bal
  exact traceApproximation_of_listed hf alg prec row hd fam depth coarse cells

#print axioms traceApproximation_of_balances

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
