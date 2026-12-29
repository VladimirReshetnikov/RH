import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLocalProjectorChoice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralComposition

/-! # Pulling a successful local polynomial test back along a polynomial

If a second matrix is a polynomial in the first to the piece
precision, every successful test with integral coefficients on
the second supplies a successful test on the first. Its coefficient
data only use the two polynomials and the common size bound. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 21600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (scalarHorner companionCoefficients coefficientsIntegral compositionData
  composition_integral nestingBound composition_modAt)
open RationalMatrixValuation (modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {p a A B m D d e y z : PTm n}

theorem polynomialChoice_compose (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le m (succ D)) (hd : Γ ⊢[PRAAx] le (nestingBound d e) D)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z)
    (eq : Γ ⊢[PRAAx] modAt p (pieceDepth a) (scalarHorner G A m e z (succ e)) B m m)
    (ok : Γ ⊢[PRAAx] lt (polynomialChoice F p a m d y B) (shearCandidateSize p a (a+one) m)) :
    let x := compositionData F G D d y e z
    Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p D x ⋏
      lt (polynomialChoice companionCoefficients p a m D x A) (shearCandidateSize p a (a+one) m) :=
  .andI (composition_integral D hp hf hg)
    (shearChoice_of_modAt hp (composition_modAt hp hm hd ha hb hf hg eq) ok)

#print axioms polynomialChoice_compose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
