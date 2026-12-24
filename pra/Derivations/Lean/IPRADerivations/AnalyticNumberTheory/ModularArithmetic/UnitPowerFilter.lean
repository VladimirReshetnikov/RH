import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitPrimePowerLift

/-! # Filtering units after adjoining a prime power

A unit at any level divisible by p survives deletion of multiples of p.
Over a unit residue modulo N, every failure of coprimality at level
Npᵏ comes from the prime p. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_right coprime_pow_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p u : PTm n}

theorem keep_of_unit {m : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (level : Γ ⊢[PRAAx] dvd p m) (unit : Γ ⊢[PRAAx] gcd u (N*m) ≐ one) :
    Γ ⊢[PRAAx] monus one (eqb (rem u p) zero) ≐ one := by
  have full := dvd_congr (mul_comm m N) (dvd_mul_all N level)
  have miss : Γ ⊢[PRAAx] neg (dvd p u) :=
    .impI ((Common.not_dvd_one hp.wk).impE
      (dvd_congr unit.wk (gcd_greatest_of_dvd .hyp0 full.wk)))
  exact (congrMonus (.eqRefl one) (eqb_of_ne miss)).eqTrans (monus_zero one)

theorem drop_of_nonunit {k : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (off : Γ ⊢[PRAAx] neg (gcd u (N*pw p k) ≐ one))
    (base : Γ ⊢[PRAAx] gcd (rem u N) N ≐ one) :
    Γ ⊢[PRAAx] monus one (eqb (rem u p) zero) ≐ zero := by
  have unit := (Gcd.gcd_rem u N).eqSymm.eqTrans base
  have hit : Γ ⊢[PRAAx] dvd p u := by
    refine .orE (eq_or_ne (rem u p) zero) .hyp0 (.botE _ (off.wk.impE ?_))
    exact coprime_mul_right unit.wk (coprime_pow_right (Gcd.coprime_symm (gcd_prime hp.wk .hyp0)) k)
  exact (congrMonus (.eqRefl one) (eqb_of_eq hit)).eqTrans (monus_self one)

#print axioms keep_of_unit
#print axioms drop_of_nonunit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
