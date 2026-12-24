import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimeRows
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiCompatibleSums

/-! # Annihilation from prime-field Jacobi tests

The input asks for divisibility of the weighted Jacobi rows at one
split prime and every unit translate. Only steps whose two endpoints
are nonzero modulo the level are tested. The arithmetic carry identity
transfers these hypotheses to the translated order sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr)
open ModularArithmetic (twistCompatible)
open VoronoiFactors (multiplier)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M m N j c p e : PTm n} {u : ZT n}

def primeRowZeros (x : ZB) (q h M m j w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    dvd (Syn.shift m) (zabs (primeSum x (Syn.shift q) (Syn.shift h) (var 0)
      (Syn.shift M) (Syn.shift j) (Syn.shift w))))
ipra_subst primeRowZeros [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_primeSum]

def primeZeros (x : ZB) (q h M m c w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶ neg (dvd (Syn.shift M) (var 0)) ⟶
    neg (dvd (Syn.shift M) (succ (var 0))) ⟶
    primeRowZeros x (Syn.shift q) (Syn.shift h) (Syn.shift M) (Syn.shift m) (var 0) (Syn.shift w))
ipra_subst primeZeros [dvd,rem,subst_ap2,subst_primeRowZeros]

theorem low_of_prime (x : ZB) (w : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (hj : Γ ⊢[PRAAx] neg (dvd M j))
    (row : Γ ⊢[PRAAx] primeRowZeros x q h M m j w) :
    Γ ⊢[PRAAx] lowZeros x M m j w := by
  unfold lowZeros
  ipra_enter [ht,ut] with [hq,hh,level,hm,hj] using
    [Fermat.subst_prime,↓Gcd.subst_gcd,dvd,rem,subst_ap2]
  exact dvd_congr (zabs_congr (ZT.toZ_eq (prime_eq_low x _ hq hh level hm ut hj)))
    ((row.allOpen.wk2.impE ht).impE ut)

theorem jacobi_of_prime (x : ZB) (w : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (tests : Γ ⊢[PRAAx] primeZeros x q h M m c w) :
    Γ ⊢[PRAAx] jacobiZeros x M m c w := by
  unfold jacobiZeros
  ipra_enter [hj,a,b] with [hq,hh,level,hm] using [Fermat.subst_prime,dvd,rem,subst_ap2]
  exact low_of_prime x _ hq hh level hm a (((tests.allOpen.wk.wk.wk.impE hj).impE a).impE b)

theorem units_of_prime (x : ZB) (w : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*(N*m))
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N*m) m c w) :
    Γ ⊢[PRAAx] unitZeros x N m c w := by
  have bound := le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul hn hm)
  exact units_of_jacobi x w hn hm (jacobi_of_prime x w hq hh level bound tests)

theorem prime_annihilation (x : ZB) (w k : PTm n)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*(N*pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (scale : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val one w -
      ZT.ofNat (two * monus (pw (multiplier N p) e) one) * u)))
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N*pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N*pw p k) (pw p k) (multiplier N p) w) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (annihilator N e) * u)) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact compatible_annihilation x w k large he hp compat scale odd
    (units_of_prime x w hq hh level hn hm tests)

#print axioms subst_primeRowZeros
#print axioms subst_primeZeros
#print axioms low_of_prime
#print axioms jacobi_of_prime
#print axioms units_of_prime
#print axioms prime_annihilation

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
