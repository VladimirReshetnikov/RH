import IPRADerivations.DiophantineNumberTheory.QuadraticTraceIntrinsic
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceRecovery
import IPRADerivations.DiophantineNumberTheory.QuadraticGeneratorAnnihilation

/-! # A quadratic power and two trace divisibilities

The test on A = 2f+g and B = g is equivalent to annihilation of
f+βg by β^k and divisibility of both matrix images by P.
Only the image of g has to be tested in the program. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root subst_root)
open QuadraticGenerator (killed subst_killed killed_of_project project_of_killed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerCondition (f g : ZB) (N T P k y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    killed (Syn.shift T) (Syn.shift P) (Syn.shift k)
      (f.val (var 0) (Syn.shift y)) (g.val (var 0) (Syn.shift y)))

def imageCondition (R f : ZB) (N P y : PTm n) :=
  le one (ZB.testDiv (ZB.action R f) N (ZB.actionArgs N P y) P)

def conditions (R f g : ZB) (N T P k y : PTm n) :=
  powerCondition f g N T P k y ⋏ imageCondition R f N P y ⋏ imageCondition R g N P y

ipra_subst powerCondition [subst_killed,ZB.subst_val]
ipra_subst imageCondition [ZB.subst_testDiv,ZB.subst_actionArgs]
ipra_subst conditions [subst_powerCondition,subst_imageCondition]

theorem left_image (R A B f g : ZB) (N P r x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (h : Γ ⊢[PRAAx] le one (check R A B N P r x)) :
    Γ ⊢[PRAAx] imageCondition R f N P y := by
  have e := recover_pair R A B A B f g N P r x x y hp h
    (.allImpI (ZT.eq_refl _)) (.allImpI (ZT.eq_refl _)) ha hb
  exact ZB.testDiv_congr _ _ _ _ _ _ hp (ZB.action_congr R _ _ N P _ _ e.andE₁)
    (ZB.testDiv_of_multiple hp (dual_left R A B N P r x hp h))

theorem conditions_of_check (R A B f g : ZB) (N T P k x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (h : Γ ⊢[PRAAx] le one (check R A B N P (root T k) x)) :
    Γ ⊢[PRAAx] conditions R f g N T P k y := by
  have e := intrinsic_of_check R A B f g N P _ x y hp ha hb h
  refine .andI ?_ (.andI (left_image R A B f g N P _ x y hp ha hb h) e.andE₂)
  unfold powerCondition
  ipra_enter [_hi] with [hp,hd] using [dvd,pw,rem,subst_ap2]
  refine killed_of_project _ _ _ _ _ hp hd ?_
  simpa only [Syn.shift,subst_root] using! e.andE₁.allImpOpen

theorem check_of_conditions (R A B f g : ZB) (N T P k x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (h : Γ ⊢[PRAAx] conditions R f g N T P k y) :
    Γ ⊢[PRAAx] le one (check R A B N P (root T k) x) := by
  refine check_of_intrinsic R A B f g N P _ x y hp ha hb (.andI ?_ h.andE₂.andE₂)
  ipra_enter [_hi] with [hp,hd] using [dvd,pw,rem,subst_ap2,subst_root]
  exact project_of_killed _ _ _ _ _ hp hd h.andE₁.allImpOpen

#print axioms left_image
#print axioms conditions_of_check
#print axioms check_of_conditions

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
