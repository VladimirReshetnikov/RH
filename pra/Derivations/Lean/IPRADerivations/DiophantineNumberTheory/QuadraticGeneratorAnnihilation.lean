import IPRADerivations.DiophantineNumberTheory.QuadraticGeneratorIteration

/-! # Kernel of a power of a quadratic generator

When P divides T^k, multiplication by β^k kills a+bβ modulo P
precisely when a+(1−r)b vanishes, with r the k-th iterate
of x ↦ T+x² starting at zero. No primality or parity assumption
on P is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root lift)
open SignedEuclidean (decode remainder subst_remainder quotient zero_of_multiple multiple_of_zero zero_of_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def killed (T P k : PTm n) (a b : ZT n) :=
  (remainder (left T k a b) P ≐ zero) ⋏ (remainder (right T k a b) P ≐ zero)

ipra_subst killed [subst_left,subst_right,subst_remainder]

private theorem project_of_pair (P r : PTm n) (x y : ZT n)
    (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] (remainder x P ≐ zero) ⋏ (remainder y P ≐ zero)) :
    Γ ⊢[PRAAx] remainder (project r x y) P ≐ zero := by
  refine zero_of_multiple (project r (quotient x P) (quotient y P)) hp ?_
  ipra_zlc [project] multiple_of_zero hp h.andE₁ + (1 - 𝔞 r) * multiple_of_zero hp h.andE₂

private theorem pair_of_project (P r : PTm n) (x y : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] remainder (project r x y) P ≐ zero)
    (h : Γ ⊢[PRAAx] remainder y P ≐ zero) :
    Γ ⊢[PRAAx] (remainder x P ≐ zero) ⋏ (remainder y P ≐ zero) := by
  refine .andI (zero_of_multiple (quotient (project r x y) P +
    (ZT.ofNat r - ZT.ofNat one)*quotient y P) hp ?_) h
  ipra_zlc [project] multiple_of_zero hp e + (𝔞 r - 1) * multiple_of_zero hp h

theorem killed_of_project (T P k : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw T k))
    (e : Γ ⊢[PRAAx] remainder (project (root T k) a b) P ≐ zero) :
    Γ ⊢[PRAAx] killed T P k a b := by
  have c := lift T k P h
  have s := forward T P _ k a b hp c.andE₁ e
  refine pair_of_project P (root T k) _ _ hp s.andE₁ (zero_of_sub hp s.andE₂ ?_)
  refine zero_of_multiple (ZT.ofNat (quo (pw (root T k) k) P) * b) hp ?_
  ipra_lc ZT.toZ Γ b * natEq (factor_of_dvd c.andE₂)

theorem project_of_killed (T P k : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw T k))
    (e : Γ ⊢[PRAAx] killed T P k a b) :
    Γ ⊢[PRAAx] remainder (project (root T k) a b) P ≐ zero := by
  have c := lift T k P h
  exact (backward T P _ k k a b hp c.andE₁ c.andE₂).impE
    (project_of_pair P _ _ _ hp e)

def criterion (T P k : PTm n) (a b : ZT n) :=
  let h := remainder (project (root T k) a b) P ≐ zero
  (killed T P k a b ⟶ h) ⋏ (h ⟶ killed T P k a b)

theorem kernel_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (le one (var 1) ⋏ dvd (var 1) (pw (var 0) (var 2)) ⟶
        criterion (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4))) := by
  refine closeUniv 5 (.impI (.andI (.impI ?_) (.impI ?_)))
  · exact project_of_killed _ _ _ _ _ Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0
  · exact killed_of_project _ _ _ _ _ Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0

#print axioms killed_of_project
#print axioms project_of_killed
#print axioms kernel_closed

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
