import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.Core.BinderTactics

/-! # Lifting a unit after adjoining one prime power

Use s unchanged unless p divides it. In that case p cannot divide N,
so adding N gives a unit modulo p while retaining the class modulo N.
The same representative works at every power of p. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_right coprime_pow_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N s p : PTm n}

def primeLift (s N p : PTm n) := s + N * eqb (rem s p) zero
ipra_subst primeLift [subst_eqb,rem,subst_ap2]

theorem prime_lift (k : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hp : Γ ⊢[PRAAx] prime p) (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    let t := primeLift s N p
    Γ ⊢[PRAAx] (rem t N ≐ rem s N) ⋏ (gcd t p ≐ one) ⋏ (gcd t (N*pw p k) ≐ one) := by
  intro t
  have level : Γ ⊢[PRAAx] rem t N ≐ rem s N := Division.rem_add_mul s N _
  have base : Γ ⊢[PRAAx] gcd t N ≐ one :=
    Euler.cop_of_rem hn ((Gcd.congrGcd level (.eqRefl N)).eqTrans (Euler.cop_rem hn us))
  have unit : Γ ⊢[PRAAx] gcd t p ≐ one := by
    refine Gcd.coprime_symm (gcd_prime hp ?_)
    ipra_cases (eq_or_ne (rem s p) zero) as [hit,miss] with [hp,us]
    · have move := (congrAdd (.eqRefl s)
        ((congrMul (.eqRefl N) (eqb_of_eq hit)).eqTrans (Common.mul_one_right N))).eqTrans
          (add_comm s N)
      refine .impI ((Common.not_dvd_one hp.andE₁.wk).impE (dvd_congr us.wk ?_))
      exact gcd_greatest_of_dvd hit.wk (dvd_sub_all (dvd_congr move.wk .hyp0) hit.wk)
    · have stay := (congrAdd (.eqRefl s)
        (mul_eq_zero_of_right (a := N) (eqb_of_ne miss))).eqTrans (add_zero s)
      exact .impI (miss.wk.impE (dvd_congr stay.wk .hyp0))
  exact .andI level (.andI unit (coprime_mul_right base (coprime_pow_right unit k)))

/-- Reduction modulo Nm preserves the test for divisibility by p when p divides m.
A multiplier coprime to p also preserves the test, even for composite p. -/
theorem keep_under_mul (N u : PTm n) {t m : PTm n}
    (ut : Γ ⊢[PRAAx] gcd t p ≐ one) (hm : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] eqb (rem (rem (t*u) (N*m)) p) zero ≐ eqb (rem u p) zero := by
  have reduced : Γ ⊢[PRAAx] rem (rem (t*u) (N*m)) p ≐ rem (t*u) p :=
    rem_rem_of_dvd (dvd_congr (mul_comm m N) (dvd_mul_all N hm))
  refine (Common.congrEqb reduced (.eqRefl zero)).eqTrans (GcdFiber.eqb_iff (.impI ?_) (.impI ?_))
  · exact Gcd.gauss (Gcd.coprime_symm ut.wk) .hyp0
  · exact dvd_congr (mul_comm u t) (dvd_mul_all t .hyp0)

#print axioms subst_primeLift
#print axioms prime_lift
#print axioms keep_under_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
