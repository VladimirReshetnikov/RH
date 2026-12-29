import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.Core.LinearCombination
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # One Newton step for a negative square root

For p = 2dt + 1 the correction uses the progression parameter
and the quotient of x² + d by p. The modulus may be composite. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.QuadraticNewton

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
variable {d t E : PTm n}

def error (p d x : PTm n) := quo (x*x+d) p
def step (p d t x : PTm n) := error p d x*x*t*pred p
def lift (p d t x : PTm n) := x+p*step p d t x

ipra_subst error
ipra_subst step [subst_error]
ipra_subst lift [subst_step]

theorem newton_factor (u : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (a : Γ ⊢[PRAAx] p ≐ two*d*t+one) (e : Γ ⊢[PRAAx] x*x+d ≐ p*E) :
    Γ ⊢[PRAAx] dvd p (one+two*x*x*t*pred p) := by
  have h : Γ ⊢[PRAAx] (one+two*x*x*t*pred p)+p*p ≐ p*(two*E*t*pred p+two) := by
    ipra_lc 𝔞 two * 𝔞 t * 𝔞 (pred p) * natEq e + 𝔞 (pred p) * natEq a + (𝔞 p - 1) * natEq u
  exact dvd_sub' u (dvd_of_eq' u h) (dvd_of_eq' u (.eqRefl _))

theorem lifted_square (u : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (a : Γ ⊢[PRAAx] p ≐ two*d*t+one) (h : Γ ⊢[PRAAx] dvd p (x*x+d)) :
    Γ ⊢[PRAAx] dvd (p*p) (lift p d t x*lift p d t x + d) := by
  have e := eq_of_dvd' u h
  have r := eq_of_dvd' u (newton_factor u a e)
  refine dvd_of_eq' (Common.pos_mul u u)
    (w := error p d x*quo (one+two*x*x*t*pred p) p + step p d t x*step p d t x) ?_
  unfold lift step error
  ipra_lc natEq e + 𝔞 p * 𝔞 (quo (x*x+d) p) * natEq r

#print axioms newton_factor
#print axioms lifted_square

end LeanProofs.IPRA.AnalyticNumberTheory.QuadraticNewton
