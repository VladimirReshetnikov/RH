import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathMove
import IPRADerivations.Foundations.KeyDescentCarry

/-! # Iterate the unit update along the independent index path

The state starts with two copies of the identity. A step sees
the state and the current index before the jump. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open LeanProofs.IPRA.Foundations.KeyDescent (carry subst_carry carry_zero carry_succ
  index subst_index index_zero index_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a z t I : PTm n}

def action : PTm 3 :=
  let p := fstT (var 2 : PTm 3)
  let q := sndT (var 2 : PTm 3)
  move (fstT p) (sndT p) (fstT (fstT q)) (sndT (fstT q)) (sndT q) (var 0) (var 1)

def state (E e d D a t I : PTm n) :=
  carry labels action t (pairT e e) I (params E e d D a)

def position (E e d D a t I : PTm n) := index labels t I (params E e d D a)

ipra_subst state [subst_carry,subst_pairT,subst_params]
ipra_subst position [subst_index,subst_params]

theorem action_at (E e d D a z i : PTm n) :
    Γ ⊢[PRAAx] inst3 action z i (params E e d D a) ≐ move E e d D a z i := by
  ipra_eval [action,params,subst_move]

theorem state_zero (E e d D a I : PTm n) :
    Γ ⊢[PRAAx] state E e d D a zero I ≐ pairT e e :=
  carry_zero _ _ _ _ _

theorem position_zero (E e d D a I : PTm n) :
    Γ ⊢[PRAAx] position E e d D a zero I ≐ I :=
  index_zero _ _ _

theorem state_succ (E e d D a t I : PTm n) :
    Γ ⊢[PRAAx] state E e d D a (succ t) I ≐
      move E e d D a (state E e d D a t I) (position E e d D a t I) :=
  (carry_succ _ _ _ _ _ _).eqTrans (action_at _ _ _ _ _ _ _)

theorem position_succ (E e d D a t I : PTm n) :
    Γ ⊢[PRAAx] position E e d D a (succ t) I ≐ jump E e d D a (position E e d D a t I) :=
  index_succ _ _ _ _

#print axioms subst_state
#print axioms subst_position
#print axioms action_at
#print axioms state_zero
#print axioms position_zero
#print axioms state_succ
#print axioms position_succ

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
