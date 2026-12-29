import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSimilarCoverage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockRelationTraces

/-! # Coverage from a finite list of block power traces

The split prime supplies a second reading at the separation depth
of the new pair. This auxiliary precision affects neither the table
nor its tests. No change of basis is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 25200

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

theorem resolvedFamily.traceCount (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) (hi : Γ ⊢[PRAAx] lt i L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h)) (mk : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (split : Γ ⊢[PRAAx] splitAtEveryPrecision p E u h)
    (eq : Γ ⊢[PRAAx] sameBlockTraces (inst2 G i x) K m h (m+a))
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m (rationalEvaluation m h u R K)) ≐ one) :
    Γ ⊢[PRAAx] splitCount companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) (rationalEvaluation m h u R K) ≐ one := by
  have k := le_trans (le_add_right _ _) prec
  ipra_obtain ⟨ib,mb,_⟩ := resolvedFamily.row fam hi
  refine resolvedFamily.count_of_transfer hp field prec row hm fam depth hi ik mk ?_ ?_ unit
  · exact traceSignature_of_blockTraces hp (le_trans (pieceDepth_pos a) k) k field row ib ik mb mk eq
  intro t coeff long
  exact relation_traces_of_blockTraces hp field split ib ik mb mk coeff
    (le_trans (le_add_right m a) (le_succ_self _)) long eq

#print axioms resolvedFamily.traceCount

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
