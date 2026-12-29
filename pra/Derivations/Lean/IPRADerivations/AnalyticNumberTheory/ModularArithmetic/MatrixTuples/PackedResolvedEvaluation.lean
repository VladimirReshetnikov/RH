import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStableEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRankProjectorChoice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStableClearing

/-! # Local plane selection from the block polynomial of a resolved split

Read the cleared block polynomial, then apply the rational polynomial
for the stable image on the full block space. Only the power traces
of the cleared action need match the representative. This does not
assume that a rational polynomial separates the factors of the
original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 27900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockKrylov (monic subst_monic monic_block)
open RationalCyclicAction (sameTraces)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (stableArgs stableDepth companionCoefficients stable_cleared)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (lowerAt)
open RationalPrimeSplitting (resolved)
open RationalPrimeSplitting (coef deg subst_coef subst_deg)
open RationalSignedInteger (natCode subst_natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a s E u h L m K t U b : PTm n}

def clearedMonic (b K m h t : PTm n) :=
  scaleMat (natCode b) (monic K (coef t) m h (deg t)) (m*h) (m*h)

ipra_subst clearedMonic [subst_scaleMat,subst_natCode,subst_monic,subst_coef,subst_deg]

theorem resolved_polynomialChoice (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (hm : Γ ⊢[PRAAx] le one (m*h)) (hb : Γ ⊢[PRAAx] le one b)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (width : Γ ⊢[PRAAx] le m a)
    (ia : Γ ⊢[PRAAx] integralRect p (clearedMonic b K m h t) (m*h) (m*h))
    (tr : Γ ⊢[PRAAx] sameTraces U (clearedMonic b K m h t) (m*h))
    (high : Γ ⊢[PRAAx] le (stableDepth p (m*h) U) a) :
    let V := rationalEvaluation m h u L (clearedMonic b K m h t)
    Γ ⊢[PRAAx] lt (polynomialChoice (scaledBody companionCoefficients) p a m (pred (m*h))
      (stableArgs p a (m*h) U) V) (shearCandidateSize p a (a+one) m) := by
  have k := le_trans (le_add_right _ _) prec
  have hs := le_trans (pieceDepth_pos a) k
  have f := monic_block field.andE₁ out.andE₁ mem
  have clear := stable_cleared hp hm hb ia tr high
  ipra_obtain ⟨_,memP,sq,_,live,proper⟩ := out
  exact shearChoice_of_rank hp field prec row (OrderTactics.one_le_of_mul_right hm) width
    memP sq live proper clear
    (lowerAt k (rationalEvaluation_stable hp hs field.andE₁ row hm hb f ia tr high))

#print axioms resolved_polynomialChoice

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
