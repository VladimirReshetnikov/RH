import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationAnnihilator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPolynomialSignature

/-! # Producing the scalar relation from one precision bound

The polynomial test uses twice the piece depth. The extra square
of the full dimension pays for the Newton recurrence on the
block matrix after changing its local quotient action. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_scale)
open RationalBlockKrylov (monic_block scaled_monic_integral)
open RationalMatrixAlgebra (integralRect matEq_refl)
open RationalMatrixHorner (scalarHorner_integral nestingBound polynomial_signature_at)
open RationalMatrixValuation (traceSignature eqAt lowerAt)
open RationalPrimeSplitting (coef deg)
open RationalSignedInteger (natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation blockReading_integral)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a s E u h R m B t Y : PTm n}

def signatureDepth (a m h : PTm n) :=
  (pieceDepth a + pieceDepth a) + (m*h)*(m*h)

ipra_subst signatureDepth [subst_pieceDepth]

theorem signatureDepth_ge (a m h : PTm n) :
    Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) (signatureDepth a m h) :=
  le_add_right _ _

theorem relationAt.of_signature (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (prec : Γ ⊢[PRAAx] le (signatureDepth a m h) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (coeff : Γ ⊢[PRAAx] isBlockAlgMat E u (deg t) one h (coef t))
    (long : Γ ⊢[PRAAx] le (nestingBound (m*h) (deg t)) (m+a))
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (digits : Γ ⊢[PRAAx] traceSignature p (signatureDepth a m h) m (m+a) Y ≐
      traceSignature p (signatureDepth a m h) m (m+a) (rationalEvaluation m h u R B)) :
    Γ ⊢[PRAAx] relationAt p a m h u R t B Y := by
  have hs := le_trans (pieceDepth_pos a)
    (le_trans (le_add_right _ _) (le_trans (signatureDepth_ge a m h) prec))
  have scale := RationalPrimeDivisibility.nat_integral p (relationScale p h t) hp
  have ic := relationScale_integral h t hp
  have it := scaled_monic_integral hp ib scale ic
  have mem := isBlockAlgMat_scale (natCode (relationScale p h t)) (monic_block alg coeff mb)
  have iv := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ib
  have iw := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ it
  have link := rationalEvaluation_monic hp hs alg row ib mb ic scale
  have hf := blockReading_integral hp row scale ic
  have iz := scalarHorner_integral _ (succ (deg t)) hp iy hf
  have dim : Γ ⊢[PRAAx] le m (succ (m+a)) := le_trans (le_add_right m a) (le_succ_self _)
  have sig := polynomial_signature_at hp iy iv iz iw hf digits dim long
    (eqAt hp (matEq_refl _ _ _)) (lowerAt prec link)
  exact evaluation_annihilator hp alg prec hs row it mem iz sig

#print axioms signatureDepth_ge
#print axioms relationAt.of_signature

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
