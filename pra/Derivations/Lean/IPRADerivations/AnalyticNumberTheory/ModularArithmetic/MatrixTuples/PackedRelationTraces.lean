import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceDetection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResolvedReading
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPolynomialSignature

/-! # Exact block power traces for a shared monic relation

When two local readings have the same sufficiently long signature,
applying any fixed monic relation gives equal power traces over the
rational field after clearing. The depth used for separation is
computed on the original cleared operators and does not depend on
the chosen eigenrow. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 27400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_scale)
open RationalBlockKrylov (monic_block scaled_monic_integral)
open RationalCyclicAction (sameTraces)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (nestingBound polynomial_signature_at)
open RationalMatrixValuation (lowerAt traceSignature)
open RationalPrimeSplitting (deg coef)
open RationalSignedInteger (natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation blockReading_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s k E u h L m A B t N : PTm n}

def relationDepth (p m h t A B : PTm n) :=
  let b := relationScale p h t
  readingDepth p m h (clearedMonic b A m h t) (clearedMonic b B m h t)

ipra_subst relationDepth [subst_readingDepth,subst_clearedMonic,subst_relationScale]

theorem sameTraces_of_relation (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (prec : Γ ⊢[PRAAx] le k s)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ma : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (coeff : Γ ⊢[PRAAx] isBlockAlgMat E u (deg t) one h (coef t))
    (deep : Γ ⊢[PRAAx] le (relationDepth p m h t A B) k)
    (dim : Γ ⊢[PRAAx] le m (succ N)) (long : Γ ⊢[PRAAx] le (nestingBound (m*h) (deg t)) N)
    (e : Γ ⊢[PRAAx] traceSignature p k m N (rationalEvaluation m h u L A) ≐
      traceSignature p k m N (rationalEvaluation m h u L B)) :
    let b := relationScale p h t
    Γ ⊢[PRAAx] sameTraces (clearedMonic b A m h t) (clearedMonic b B m h t) (m*h) := by
  intro b
  have scale := RationalPrimeDivisibility.nat_integral p b hp
  have ic := relationScale_integral h t hp
  have xa := scaled_monic_integral hp ia scale ic
  have xb := scaled_monic_integral hp ib scale ic
  have ya := isBlockAlgMat_scale (natCode b) (monic_block field.andE₁ coeff ma)
  have yb := isBlockAlgMat_scale (natCode b) (monic_block field.andE₁ coeff mb)
  refine sameTraces_of_readings hp hs prec field row xa xb ya yb deep (le_refl _) ?_
  exact polynomial_signature_at hp
    (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia)
    (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ib)
    (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ xa)
    (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ xb)
    (blockReading_integral hp row scale ic) e dim long
    (lowerAt prec (rationalEvaluation_monic hp hs field.andE₁ row ia ma ic scale))
    (lowerAt prec (rationalEvaluation_monic hp hs field.andE₁ row ib mb ic scale))

#print axioms sameTraces_of_relation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
