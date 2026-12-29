import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerIntertwiner

/-! # Transfer through all prefix maps of a monic annihilator

The original action A and its companion C intertwine on the
prefix map of every axis. This relation is preserved by polynomial
evaluation. Two pairs related this way and agreeing at C must
agree at A, since each axis is the image of the first coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalCharacteristicVariation (monicAnnihilator subst_monicAnnihilator)
open RationalColumnList (axis subst_axis sameOnAxes)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {A m d y P Q U V : PTm n}

def prefixAction (F : PTm 2) (A m d y P Q : PTm n) :=
  let X := prefixMap F (Syn.shift A) (Syn.shift m) (Syn.shift d) (Syn.shift y)
    (axis (Syn.shift m) (var 0))
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    matEq (matMul (Syn.shift P) X (Syn.shift m) (Syn.shift m) (Syn.shift d))
      (matMul X (Syn.shift Q) (Syn.shift m) (Syn.shift d) (Syn.shift d)) (Syn.shift m) (Syn.shift d))

ipra_subst prefixAction [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_prefixMap,subst_axis]

theorem prefixAction.self (kill : Γ ⊢[PRAAx] monicAnnihilator F A m d y) :
    Γ ⊢[PRAAx] prefixAction F A m d y A (hornerCompanion F d y) := by
  dsimp only [prefixAction]
  ipra_enter [_j] with [kill] using [subst_monicAnnihilator,subst_matEq,subst_matMul,
    subst_prefixMap,subst_axis,subst_hornerCompanion]
  exact prefixMap_intertwines _ kill

theorem prefixAction.polynomial (G : PTm 2) (e z : PTm n)
    (h : Γ ⊢[PRAAx] prefixAction F A m d y P Q) :
    Γ ⊢[PRAAx] prefixAction F A m d y (scalarHorner G P m e z (succ e))
      (scalarHorner G Q d e z (succ e)) := by
  dsimp only [prefixAction]
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_prefixMap,subst_axis,subst_scalarHorner]
  exact scalarHorner_intertwines G _ (le_refl _) (h.allOpen.wk.impE hi)

theorem prefixAction.transfer (hd : Γ ⊢[PRAAx] le one d)
    (kill : Γ ⊢[PRAAx] monicAnnihilator F A m d y)
    (h : Γ ⊢[PRAAx] prefixAction F A m d y P Q)
    (k : Γ ⊢[PRAAx] prefixAction F A m d y U V)
    (e : Γ ⊢[PRAAx] matEq Q V d d) :
    Γ ⊢[PRAAx] matEq P U m m := by
  apply sameOnAxes.equal
  unfold sameOnAxes
  ipra_enter [hi] with [hd,kill,e] using [subst_monicAnnihilator,subst_matEq,subst_matMul,subst_axis]
  ipra_scope i _ _ shifting [m,d]
  have step := matEq_trans (h.allOpen.wk.impE hi) (matEq_trans (matMul_congr_right _ m' d' d' e)
    (matEq_symm (k.allOpen.wk.impE hi)))
  have u := prefixMap_first (axis m' i) hd kill
  exact ipra_chain matEq_trans [matMul_congr_right _ m' m' one (matEq_symm u),
    matMul_replace_left (axis d' zero) one step,matMul_replace_right _ m' u]

#print axioms prefixAction.self
#print axioms prefixAction.polynomial
#print axioms prefixAction.transfer

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
