import IPRADerivations.DiophantineNumberTheory.QuadraticPowerSaturation
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceAnnihilation

/-! # A uniform exponent for the conductor test

If P divides T^k, every column annihilated modulo P by some power
of β is annihilated by β^k. Evaluation at the complementary root
allows us to cancel the original power, regardless of its exponent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (integralBit principalBit column_test test_mul test_congr liftZ)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (lift)
open QuadraticTracePairing.Columns (powerCondition)
open private project_of_pair from IPRADerivations.DiophantineNumberTheory.QuadraticGeneratorAnnihilation

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem killed_at_conductor (T P k l : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (h : Γ ⊢[PRAAx] killed T P l a b) :
    Γ ⊢[PRAAx] killed T P k a b := by
  have c := lift T k P hd
  exact killed_of_project T P k a b hp hd
    ((backward T P _ k l a b hp c.andE₁ c.andE₂).impE (project_of_pair P _ _ _ hp h))

theorem integral_condition (f g : ZB) (N T P k x : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff (le one (integralBit (leftRow f g) (rightRow f g) P N (args T k x)))
      (powerCondition f g N T P k x) :=
  integral_power f g N T k P x hp

theorem power_conductor (f g : ZB) (N T P k l x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (h : Γ ⊢[PRAAx] le one (integralBit (leftRow f g) (rightRow f g) P N (args T l x))) :
    Γ ⊢[PRAAx] powerCondition f g N T P k x := by
  have u := (integral_condition f g N T P l x hp).iffMp h
  unfold powerCondition
  ipra_enter [_hi] with [hp,hd] using [dvd,pw,rem,subst_ap2]
  exact killed_at_conductor _ _ _ _ _ _ hp hd u.allImpOpen

/-- Multiplication by β^k preserves the principal test independently of P. -/
theorem principal_power (f g : ZB) (N T D k x : PTm n) (η : QT n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le one (principalBit f g (-ZT.ofNat T) (ZT.ofNat one) η D N x)) :
    Γ ⊢[PRAAx] passes f g T D N x η.re η.im k := by
  have r := (column_test f g _ _ η D N x hd).iffMp h
  refine (column_test (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one) η
    D N (args T k x) hd).iffMpr (.allImpI ?_)
  have y := r.allImpOpen
  have pos := (Order.shift_one_le hd).wk (ψ := lt (var 0) (Syn.shift N))
  simp only [Syn.shift,subst_args,liftZ,ZT.subst_neg,ZT.subst_ofNat,
    one,PTm.subst_succ,PTm.subst_zero] at pos y ⊢
  refine (test_congr _ _ _ _ _ _ pos (power_entry f g _ _ _ _)).iffMpr ?_
  exact test_mul _ _ _ _ _ _ pos y

#print axioms killed_at_conductor
#print axioms integral_condition
#print axioms power_conductor
#print axioms principal_power

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
