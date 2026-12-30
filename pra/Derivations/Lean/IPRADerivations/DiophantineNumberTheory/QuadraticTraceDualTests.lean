import IPRADerivations.DiophantineNumberTheory.QuadraticTraceAnnihilation
import IPRADerivations.Foundations.SignedDotProbes

/-! # Duality against arbitrary integral test vectors

An input pair f,g divided by P pairs integrally with all test
vectors exactly when the corresponding matrix images vanish
modulo P. Use this universal condition together with annihilation
by the quadratic power, without referring to a lifted root. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open SignedEuclidean (remainder zero_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inDual (R f : ZB) (N P y : PTm n) :=
  ZB.allDots (ZB.action R f) N (ZB.actionArgs N P y) P

def dualSupport (R f g : ZB) (N T P k y : PTm n) :=
  powerCondition f g N T P k y ⋏ inDual R f N P y ⋏ inDual R g N P y

ipra_subst inDual [ZB.subst_allDots,ZB.subst_actionArgs]
ipra_subst dualSupport [subst_powerCondition,subst_inDual]

theorem pair_integral (R f h : ZB) (N P y u : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] ZB.symmetric R N P)
    (e : Γ ⊢[PRAAx] inDual R f N P y) :
    Γ ⊢[PRAAx] remainder (ZB.dot f (ZB.action R h) N y (ZB.actionArgs N P u)) P ≐ zero :=
  zero_of_equal hp (ZB.dot_action R f h N P y u hs)
    (ZB.allDots_apply _ h N _ u P hp e)

theorem dualSupport_of_check (R A B f g : ZB) (N T P k x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (h : Γ ⊢[PRAAx] le one (check R A B N P (root T k) x)) :
    Γ ⊢[PRAAx] dualSupport R f g N T P k y := by
  have e := conditions_of_check R A B f g N T P k x y hp hd ha hb h
  exact .andI e.andE₁ (.andI (ZB.allDots_of_testDiv _ _ _ _ hp e.andE₂.andE₁)
    (ZB.allDots_of_testDiv _ _ _ _ hp e.andE₂.andE₂))

theorem check_of_dualSupport (R A B f g : ZB) (N T P k x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (h : Γ ⊢[PRAAx] dualSupport R f g N T P k y) :
    Γ ⊢[PRAAx] le one (check R A B N P (root T k) x) :=
  check_of_conditions R A B f g N T P k x y hp hd ha hb
    (.andI h.andE₁ (.andI (ZB.testDiv_of_allDots _ _ _ _ hp h.andE₂.andE₁)
      (ZB.testDiv_of_allDots _ _ _ _ hp h.andE₂.andE₂)))

#print axioms pair_integral
#print axioms dualSupport_of_check
#print axioms check_of_dualSupport

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
