import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionPolynomial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerFitting

/-! # The stable image projector as a polynomial in its own action

Use the last row of the stable projector of the companion. With a
common monic annihilator this produces the same coefficient list
for all the actions. In particular the action may itself be a
block polynomial over a rational presentation of a number field. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21800

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalCharacteristicVariation (monicAnnihilator)
open RationalMatrixAlgebra
open RationalStableProjector (fitting subst_fitting fitting_intertwine)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {A m y : PTm n}

def stableData (F : PTm 2) (m y : PTm n) :=
  pairT (fitting (hornerCompanion F m y) m) m

ipra_subst stableData [subst_pairT,subst_fitting,subst_hornerCompanion]

theorem stable_polynomial_companion (F : PTm 2) (y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    let C := hornerCompanion F m y
    Γ ⊢[PRAAx] matEq (scalarHorner companionCoefficients C m (pred m) (stableData F m y)
      (succ (pred m))) (fitting C m) m m := by
  let C := hornerCompanion F m y
  exact companion_polynomial hm
    (matEq_symm (fitting_intertwine (matEq_refl (matMul C C m m m) m m)))

theorem stable_polynomial (hm : Γ ⊢[PRAAx] le one m)
    (kill : Γ ⊢[PRAAx] monicAnnihilator F A m m y) :
    Γ ⊢[PRAAx] matEq (scalarHorner companionCoefficients A m (pred m) (stableData F m y)
      (succ (pred m))) (fitting A m) m m := by
  have base := prefixAction.self kill
  exact prefixAction.transfer hm kill
    (prefixAction.polynomial companionCoefficients (pred m) (stableData F m y) base)
    (prefixAction.fitting base) (stable_polynomial_companion F y hm)

#print axioms stable_polynomial_companion
#print axioms stable_polynomial

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
