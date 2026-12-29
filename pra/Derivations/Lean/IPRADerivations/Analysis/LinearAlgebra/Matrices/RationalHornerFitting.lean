import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingProjector

/-! # Transferring a Fitting projector from a Horner companion

Suppose H(C) projects onto the stable image of G(C) for the
companion C of a monic polynomial of degree m. The same formula
works on every matrix of size m annihilated by that polynomial.
For each vector, the prefix map intertwines both evaluations and
the stable projectors, and sends the first axis to the vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalCharacteristicVariation (monicAnnihilator)
open RationalColumnList (subst_axis)
open RationalMatrixAlgebra
open RationalStableProjector (fitting subst_fitting fitting_intertwine)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G H : PTm 2} {A m y e z r w : PTm n}

theorem prefixAction.fitting {P Q : PTm n} (h : Γ ⊢[PRAAx] prefixAction F A m m y P Q) :
    Γ ⊢[PRAAx] prefixAction F A m m y (fitting P m) (fitting Q m) := by
  dsimp only [prefixAction]
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_prefixMap,subst_axis,subst_fitting]
  exact matEq_symm (fitting_intertwine (matEq_symm (h.allOpen.wk.impE hi)))

theorem fitting_of_companion (hm : Γ ⊢[PRAAx] le one m)
    (kill : Γ ⊢[PRAAx] monicAnnihilator F A m m y)
    (h : let C := hornerCompanion F m y
      Γ ⊢[PRAAx] matEq (scalarHorner H C m r w (succ r))
        (fitting (scalarHorner G C m e z (succ e)) m) m m) :
    Γ ⊢[PRAAx] matEq (scalarHorner H A m r w (succ r))
      (fitting (scalarHorner G A m e z (succ e)) m) m m := by
  have base := prefixAction.self kill
  exact prefixAction.transfer hm kill (prefixAction.polynomial H r w base)
    (prefixAction.fitting (prefixAction.polynomial G e z base)) h

#print axioms prefixAction.fitting
#print axioms fitting_of_companion

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
