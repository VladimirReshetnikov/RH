import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionPolynomial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerFitting

/-! # A polynomial for the stable projector of a polynomial action

Compute the stable projector of G(C) on the companion of the
annihilator. Its last row gives a polynomial of degree at most
m − 1 in the original action. The same coefficients work for
all matrices of that size with the given monic annihilator. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23600

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalCharacteristicVariation (monicAnnihilator)
open RationalMatrixAlgebra
open RationalStableProjector (fitting subst_fitting fitting_intertwine)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {A m y : PTm n}

def fittingData (F G : PTm 2) (m y e z : PTm n) :=
  let C := hornerCompanion F m y
  pairT (fitting (scalarHorner G C m e z (succ e)) m) m

ipra_subst fittingData [subst_pairT,subst_fitting,subst_scalarHorner,subst_hornerCompanion]

theorem fitting_polynomial_companion (F G : PTm 2) (y e z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    let C := hornerCompanion F m y
    Γ ⊢[PRAAx] matEq
      (scalarHorner companionCoefficients C m (pred m) (fittingData F G m y e z) (succ (pred m)))
      (fitting (scalarHorner G C m e z (succ e)) m) m m := by
  let C := hornerCompanion F m y
  exact companion_polynomial hm
    (matEq_symm (fitting_intertwine (matEq_symm (scalarHorner_commutes G C m e z))))

theorem fitting_polynomial (G : PTm 2) (e z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (kill : Γ ⊢[PRAAx] monicAnnihilator F A m m y) :
    Γ ⊢[PRAAx] matEq
      (scalarHorner companionCoefficients A m (pred m) (fittingData F G m y e z) (succ (pred m)))
      (fitting (scalarHorner G A m e z (succ e)) m) m m :=
  fitting_of_companion hm kill (fitting_polynomial_companion F G y e z hm)

#print axioms fitting_polynomial_companion
#print axioms fitting_polynomial

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
