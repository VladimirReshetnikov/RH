import IPRADerivations.DiophantineNumberTheory.QuadraticGeneratorProjection
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.IntegerEquality

/-! # Iterating the quadratic step modulo a positive integer

On the kernel of evaluation at 1−r the second coefficient
is multiplied by r at each step. In the reverse direction
use that 1−r is a unit when r is nilpotent. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra


open SignedEuclidean (remainder subst_remainder quotient zero_of_multiple multiple_of_zero zero_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (T r i : PTm n) (a b : ZT n) :=
  project r (left T i a b) (right T i a b)

def error (T r i : PTm n) (a b : ZT n) :=
  right T i a b - ZT.ofNat (pw r i)*b

ipra_subst value [subst_project,subst_left,subst_right]
ipra_subst error [subst_right,ZT.subst_sub,ZT.subst_ofNat,ZT.subst_mul,pw,subst_ap2]

theorem value_zero (T r : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (value T r zero a b) (project r a b) := by
  have h := initial (Γ := Γ) T a b
  ipra_zlc [value,project] h.andE₁ + (1 - 𝔞 r) * h.andE₂

theorem error_zero (T P r : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] remainder (error T r zero a b) P ≐ zero := by
  refine zero_of_multiple (ZT.ofNat zero) hp ?_
  ipra_lc [error] ZT.toZ_eq (initial (Γ := Γ) T a b).andE₂ -
    ZT.toZ Γ b * natEq (pw_zero (Γ := Γ) r)

theorem error_next (T P r i : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P)
    (he : Γ ⊢[PRAAx] remainder (value T r i a b) P ≐ zero)
    (hd : Γ ⊢[PRAAx] remainder (error T r i a b) P ≐ zero) :
    Γ ⊢[PRAAx] remainder (error T r (succ i) a b) P ≐ zero := by
  refine zero_of_multiple (quotient (value T r i a b) P +
    ZT.ofNat r * quotient (error T r i a b) P) hp ?_
  ipra_lc [error,value,project] ZT.toZ_eq (step (Γ := Γ) T i a b).andE₂ +
    ZT.toZ_eq (multiple_of_zero hp he) + 𝔞 r * ZT.toZ_eq (multiple_of_zero hp hd) -
    ZT.toZ Γ b * natEq (pw_succ (Γ := Γ) r i)

theorem forward (T P r i : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] rem (r*r+T) P ≐ rem r P)
    (h : Γ ⊢[PRAAx] remainder (project r a b) P ≐ zero) :
    Γ ⊢[PRAAx] (remainder (value T r i a b) P ≐ zero) ⋏
      (remainder (error T r i a b) P ≐ zero) := by
  ipra_induct i using [subst_remainder,subst_value,subst_error]
  · exact .andI (zero_of_equal hp (value_zero T r a b) h) (error_zero T P r a b hp)
  · ipra_step [ih] with [hp,hr] using [subst_remainder,subst_value,subst_error,rem,subst_ap2]
    exact .andI (project_forward _ _ _ _ _ _ hp hr ih.andE₁)
      (error_next _ _ _ _ _ _ hp ih.andE₁ ih.andE₂)

theorem backward (T P r k i : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] rem (r*r+T) P ≐ rem r P)
    (hd : Γ ⊢[PRAAx] dvd P (pw r k)) :
    Γ ⊢[PRAAx] ((remainder (value T r i a b) P ≐ zero) ⟶
      (remainder (project r a b) P ≐ zero)) := by
  ipra_induct i using [subst_remainder,subst_value,subst_project]
  · exact .impI (zero_of_equal hp.wk (ZT.eq_symm (value_zero T r a b)) Prf.hyp0)
  · ipra_step [ih] with [hp,hr,hd] using
      [subst_remainder,subst_value,subst_project,dvd,pw,rem,subst_ap2]
    exact .impI (ih.wk.impE (project_backward _ _ _ _ _ _ _ hp.wk hr.wk hd.wk Prf.hyp0))

#print axioms value_zero
#print axioms error_zero
#print axioms error_next
#print axioms forward
#print axioms backward

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
