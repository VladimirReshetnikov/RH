import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommonCharacteristic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionPolynomial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerMonomial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixAction

/-! # A common low-degree polynomial for arbitrary matrix powers

Evaluate a polynomial on the companion of a monic annihilator. The
last row supplies a reduced coefficient list valid for every matrix
with that annihilator. Equal power traces through the dimension give
a shared annihilator, so both matrices use the same reduced list. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalCharacteristicVariation (coefficients characteristic_monic_annihilator
  common_characteristic monicAnnihilator)
open RationalCyclicAction (power sameTraces)
open RationalMatrixAlgebra (matEq subst_matEq matEq_symm matEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m r z : PTm n} {G : PTm 2}

def reductionData (F G : PTm 2) (d y r z : PTm n) :=
  pairT (scalarHorner F (hornerCompanion G r z) r d y (succ d)) r

ipra_subst reductionData [subst_pairT,subst_scalarHorner,subst_hornerCompanion]

theorem scalarHorner_reduction (F : PTm 2) (d y : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (kill : Γ ⊢[PRAAx] monicAnnihilator G A m r z) :
    Γ ⊢[PRAAx] matEq (scalarHorner F A m d y (succ d))
      (scalarHorner companionCoefficients A m (pred r) (reductionData F G d y r z) r) m m := by
  have base := prefixAction.self kill
  have e := prefixAction.transfer hr kill
    (prefixAction.polynomial companionCoefficients (pred r) (reductionData F G d y r z) base)
    (prefixAction.polynomial F d y base)
    (companion_polynomial hr (scalarHorner_commutes F (hornerCompanion G r z) r d y))
  ipra_rw [← Common.pos_of_one_le hr] at e using [subst_matEq,subst_scalarHorner]
  exact matEq_symm e

theorem common_power_reduction (j : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (tr : Γ ⊢[PRAAx] sameTraces A B r) :
    ∃ w : PTm n, Γ ⊢[PRAAx] matEq (power A r j)
      (scalarHorner companionCoefficients A r (pred r) w r) r r ⋏
      matEq (power B r j) (scalarHorner companionCoefficients B r (pred r) w r) r r := by
  refine ⟨reductionData monomial coefficients j zero r (pairT A r), .andI ?_ ?_⟩
  · exact matEq_trans (matEq_symm (scalarHorner_monomial A r j))
      (scalarHorner_reduction monomial j zero hr (characteristic_monic_annihilator A r))
  exact matEq_trans (matEq_symm (scalarHorner_monomial B r j))
    (scalarHorner_reduction monomial j zero hr (common_characteristic tr))

#print axioms scalarHorner_reduction
#print axioms common_power_reduction

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
