import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTraceExpansion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedExpansionRows

/-! # Trace approximation from resolved rational operators

The rational inputs determine a common separation depth before a
local row is chosen. On the retained prefix the hypotheses are
integrality, block algebra membership, a resolved relation and an
integral right inverse. These give the local record tests, leaving
the central weight and the arithmetic expansion with its tail. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (pieceDepth pieceDepth_pos pieceModulus centralUnits signatureWeight
  localFamily sharedTests readingContext resolvedFamily sectionPrefix sharedDepth acceptedTable)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D G H W E : PTm 2}
  {q p d f l s X Y j r t a L x u C N w z K v h k R : PTm n}

theorem traceApproximation_of_resolved (hf : Γ ⊢[PRAAx] field q d)
    (alg : Γ ⊢[PRAAx] isRatField K v h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) k)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow q k K v h R)
    (hd : Γ ⊢[PRAAx] le one (d*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H q K v d h L x)
    (inv : Γ ⊢[PRAAx] sectionPrefix G q (d*h) L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H q d h L x) a)
    (c : Γ ⊢[PRAAx] centralUnits D (pieceModulus q a) d u)
    (e : Γ ⊢[PRAAx] traceExpansion companionCoefficients D (localFamily G) (sharedTests G H) W E
      q p d f l s X Y j r t a L (readingContext q a d h v R x) u C N w z (traceScale q p d f l s X Y j r t)) :
    Γ ⊢[PRAAx] traceApproximation companionCoefficients residueProgram
      (massEntries (unitDensity (signatureWeight D)) (splitTerms (localFamily G) (sharedTests G H)))
      q p d f l s X Y j r t := by
  have hp := hf.andE₂.andE₂
  have hk := le_trans (pieceDepth_pos a) (le_trans (le_add_right _ _) prec)
  have tab := resolvedFamily.accepted hp alg prec row hd fam depth
  exact traceApproximation_of_expansion hf (acceptedTable.coverage hp tab) (acceptedTable.integrals tab)
    (resolvedFamily.expansionRows a N hp hk alg row fam inv) c e

#print axioms traceApproximation_of_resolved

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
