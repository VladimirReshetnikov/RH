import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockTraceCoverage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedExpansionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTraceExtension

/-! # Coverage by fixed characteristic data

The comparison with a representative only needs the first mh
block power traces. In particular the choice of comparison index
and its certificate can precede the choice of local depth. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockTrace (sameBlockTraces)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation splitAtEveryPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {p a s E m h u R L i x K : PTm n}

theorem resolvedFamily.fixedCount (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) (hi : Γ ⊢[PRAAx] lt i L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h)) (mk : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (split : Γ ⊢[PRAAx] splitAtEveryPrecision p E u h)
    (eq : Γ ⊢[PRAAx] sameBlockTraces (inst2 G i x) K m h (m*h))
    (inv : Γ ⊢[PRAAx] hasIntegralSection p K (m*h)) :
    Γ ⊢[PRAAx] splitCount companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) (rationalEvaluation m h u R K) ≐ one := by
  have hs := le_trans (pieceDepth_pos a) (le_trans (le_add_right _ _) prec)
  exact resolvedFamily.traceCount hp field prec row hm fam depth hi ik mk split
    (sameBlockTraces.extend (m+a) hm eq) (hasIntegralSection.frame hp hs field row ik mk inv)

#print axioms resolvedFamily.fixedCount

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
