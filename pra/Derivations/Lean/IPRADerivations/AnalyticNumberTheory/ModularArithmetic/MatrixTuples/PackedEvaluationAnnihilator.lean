import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalCharacteristic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicQuotient

/-! # An annihilator for a matrix matching a local evaluation

The normalized row exhibits the evaluation as a split quotient.
High precision agreement of traces thus transfers the characteristic
relation of the full block matrix to the smaller local matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (monicAnnihilatorAt)
open RationalMatrixValuation (traceSignature lowerAt symmAt)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation readRow_integral
  inject_integral readRow_inject)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k s E u h R T Z m : PTm n}

theorem evaluation_annihilator (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (prec : Γ ⊢[PRAAx] le (k+(m*h)*(m*h)) s) (hs : Γ ⊢[PRAAx] le one s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (it : Γ ⊢[PRAAx] integralRect p T (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h T)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (sig : Γ ⊢[PRAAx] traceSignature p (k+(m*h)*(m*h)) m (m*h) Z ≐
      traceSignature p (k+(m*h)*(m*h)) m (m*h) (rationalEvaluation m h u R T)) :
    Γ ⊢[PRAAx] monicAnnihilatorAt RationalCharacteristicVariation.coefficients p k Z m (m*h)
      (pairT T (m*h)) := by
  have iw := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ it
  have sec := readRow_inject m hp row.andE₂.andE₂.andE₁
  have act := rationalEvaluation_action hp hs alg row it mem
  exact monicAnnihilatorAt.of_quotient_signature hp it (readRow_integral m hp row.andE₂.andE₁)
    (inject_integral m hp row.andE₁) iw iz (characteristic_integral hp it)
    (lowerAt prec sec) (lowerAt prec (symmAt hp act)) sig

#print axioms evaluation_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
