import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedHorner
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPaddedCharacteristic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixAction

/-! # One scalar polynomial for a pair of Horner evaluations

Evaluate both polynomials on a fixed shift and take the last row.
The resulting coefficient program is independent of the matrix to
which it will be applied. A padded characteristic polynomial is
used only in the proof of the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24600

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {d e D m : PTm n}

def compositionData (F G : PTm 2) (D d y e z : PTm n) :=
  let S := hornerCompanion (scalarZero : PTm 2) (succ D) zero
  pairT (nestedHorner F G S (succ D) d y e z) (succ D)

ipra_subst compositionData [subst_pairT,subst_nestedHorner,subst_hornerCompanion]

theorem scalarHorner_composition (F G : PTm 2) (A y z : PTm n)
    (hm : Γ ⊢[PRAAx] le m (succ D)) (hd : Γ ⊢[PRAAx] le (nestingBound d e) D) :
    Γ ⊢[PRAAx] matEq (scalarHorner companionCoefficients A m D
      (compositionData F G D d y e z) (succ D)) (nestedHorner F G A m d y e z) m m := by
  have kill := padded_annihilator A hm
  have base := prefixAction.self kill
  have outer := prefixAction.polynomial F d y (prefixAction.polynomial G e z base)
  have result := prefixAction.polynomial companionCoefficients D (compositionData F G D d y e z) base
  exact prefixAction.transfer (Common.one_le_succ D) kill result outer
    (nestedHorner_of_companion F G paddedCharacteristic scalarZero d y e z (pairT A m) zero
      (.eqRefl (succ D)) hd)

#print axioms scalarHorner_composition

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
