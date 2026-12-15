import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # A common prime divisor computed from a nontrivial gcd -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime lpf lpf_prime lpf_dvd)
open Valuation (lpf_congr prime_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans' dvd_le')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem common_prime (h m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (bad : Γ ⊢[PRAAx] neg (gcd h m ≐ one)) :
    let p := lpf (gcd h m)
    Γ ⊢[PRAAx] prime p ⋏ dvd p h ⋏ dvd p m ⋏ le p m := by
  intro p
  let g := gcd h m
  have pos := Common.pos_of_one_le hm
  have hg := Euler.gcd_positive_of_right (a := h) pos
  have both := gcd_dvd_at hg
  have large := CoprimeModulus.two_le_of_ne (Common.one_le_of_pos hg) bad
  have eq : Γ ⊢[PRAAx] g ≐ succ (succ (monus g two)) := (eq_add_of_le large).eqTrans (by ipra_ring)
  have primeP : Γ ⊢[PRAAx] prime p := prime_congr (lpf_congr eq).eqSymm (lpf_prime _)
  have dp : Γ ⊢[PRAAx] dvd p g :=
    dvd_congr eq.eqSymm (dvd_congr_left (lpf_congr eq).eqSymm (lpf_dvd _).andE₁)
  have pp := prime_eq_succ_pred primeP
  have left := dvd_trans' pp hg dp both.andE₁
  have right := dvd_trans' pp hg dp both.andE₂
  exact .andI primeP (.andI left (.andI right (dvd_le' pp right pos)))

#print axioms common_prime

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
