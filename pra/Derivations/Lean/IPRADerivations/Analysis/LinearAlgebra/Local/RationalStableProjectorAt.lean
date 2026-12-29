import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralFitting
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionProjectorAt

/-! # Transferring the stable projector at finite precision

The polynomial depends only on U. Its characteristic polynomial
need only annihilate A modulo p^k. The dimensions of A and U
can differ, and the characteristic polynomial may have repeated
factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1170000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCharacteristicVariation (coefficients)
open RationalDivision (rationalEq_refl)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalMatrixValuation (modAt)
open RationalSignedInteger (natCode)
open RationalStableProjector (fitting fitting_idempotent)
open RationalSumLinearity (scaledBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k a A m d U : PTm n}

theorem stable_companion_projector (p a U : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let C := hornerCompanion coefficients d (pairT U d)
    Γ ⊢[PRAAx] scaledProjector (natCode (pw p a)) (scalarHorner (scaledBody companionCoefficients)
      C d (pred d) (stableArgs p a d U) (succ (pred d))) d := by
  intro C
  let b := natCode (pw p a)
  have e := matEq_trans (scalarHorner_scaled companionCoefficients C d _ b (le_refl (succ (pred d))))
    (scaleMat_congr_matEq (rationalEq_refl b) (stable_polynomial_companion coefficients (pairT U d) hd))
  have sq := fitting_idempotent (Γ := Γ) C d
  unfold idempotent at sq
  have scaled : Γ ⊢[PRAAx] scaledProjector b (scaleMat b (fitting C d) d d) d := by
    unfold scaledProjector
    ipra_mat_expr [sq]
  exact matEq_trans (matEq_matMul e e) (matEq_trans scaled
    (scaleMat_congr_matEq (rationalEq_refl b) (matEq_symm e)))

theorem stable_projectorAt (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral coefficients p d (pairT U d))
    (high : Γ ⊢[PRAAx] le (stableDepth p d U) a)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt coefficients p k A m d (pairT U d)) :
    let R := scalarHorner (scaledBody companionCoefficients) A m (pred d)
      (stableArgs p a d U) (succ (pred d))
    Γ ⊢[PRAAx] modAt p k (matMul R R m m m) (scaleMat (natCode (pw p a)) R m m) m m :=
  scaledProjector.of_companionAt hp hd ia hf (stable_coefficients hp high) kill
    (stable_companion_projector p a U hd)

#print axioms stable_companion_projector
#print axioms stable_projectorAt

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
