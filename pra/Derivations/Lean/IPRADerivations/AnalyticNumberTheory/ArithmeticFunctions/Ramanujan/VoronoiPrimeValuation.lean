import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimeRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiValuation
import IPRADerivations.Core.IntegerEquality

/-! # Prime rows read the valuation of a lifted Jacobi sum

At a unit translate, every lift of precision at least two is positive
and has the valuation recorded by the same prime row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open Primes (prime)
open ModularArithmetic (jacobiBit jacobi_bit)
open ModularArithmetic.Jacobi (value)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k h M j t u : PTm n}

theorem prime_bit_valuation (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le two k)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (ut : Γ ⊢[PRAAx] gcd t M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (uu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] (value q k j (h*rem (t*u) M) ≐ succ (pred (value q k j (h*rem (t*u) M)))) ⋏
      (val q (value q k j (h*rem (t*u) M)) ≐ jacobiBit q h M (rem (t*u) M) j) := by
  have small := Euler.rem_lt hm (t*u)
  have unit := Euler.cop_rem hm (Euler.cop_mul hm ut uu)
  have v := ModularArithmetic.Jacobi.valuation hq hk hh level hm small unit hj
  exact .andI v.andE₁ (v.andE₂.eqTrans (jacobi_bit hq hh level hm small unit hj).eqSymm)

theorem prime_valuation_at (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le two k)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (ut : Γ ⊢[PRAAx] gcd t M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (uu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] (value q k j (h*rem (t*u) M) ≐ succ (pred (value q k j (h*rem (t*u) M)))) ⋏
      ZT.eq (primeRows.val u (primeData q h M j t))
        (ZT.ofNat (val q (value q k j (h*rem (t*u) M)))) := by
  have v := prime_bit_valuation hq hk hh level hm ut hj uu
  exact .andI v.andE₁ (ZT.eq_trans (prime_at q h M j t u) (ZT.ofNat_congr v.andE₂.eqSymm))

#print axioms prime_bit_valuation
#print axioms prime_valuation_at

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
