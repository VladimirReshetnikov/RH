import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerIntertwiner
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
open RationalCharacteristicVariation (monicAnnihilator subst_monicAnnihilator)
open RationalColumnList (axis subst_axis sameOnAxes)
open RationalMatrixAlgebra
open RationalStableProjector (fitting subst_fitting fitting_intertwine)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G H : PTm 2} {A m y e z r w : PTm n}

theorem fitting_of_companion (hm : Γ ⊢[PRAAx] le one m)
    (kill : Γ ⊢[PRAAx] monicAnnihilator F A m m y)
    (h : let C := hornerCompanion F m y
      Γ ⊢[PRAAx] matEq (scalarHorner H C m r w (succ r))
        (fitting (scalarHorner G C m e z (succ e)) m) m m) :
    Γ ⊢[PRAAx] matEq (scalarHorner H A m r w (succ r))
      (fitting (scalarHorner G A m e z (succ e)) m) m m := by
  dsimp only at h
  apply sameOnAxes.equal
  unfold sameOnAxes
  ipra_enter [_j] with [hm,kill,h] using [subst_monicAnnihilator,subst_matEq,subst_matMul,
    subst_axis,subst_fitting,subst_scalarHorner,subst_hornerCompanion]
  ipra_scope j _ _ shifting [m,e,z,r,w]
  let v := axis m' j
  have move := prefixMap_intertwines v kill
  have g := scalarHorner_intertwines G z' (le_refl (succ e')) move
  have q := scalarHorner_intertwines H w' (le_refl (succ r')) move
  have step := matEq_trans q (matEq_trans (matMul_congr_right _ m' m' m' h)
    (fitting_intertwine (matEq_symm g)))
  have u := prefixMap_first v hm kill
  exact ipra_chain matEq_trans [matMul_congr_right _ m' m' one (matEq_symm u),
    matMul_replace_left (axis m' zero) one step,matMul_replace_right _ m' u]

#print axioms fitting_of_companion

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
