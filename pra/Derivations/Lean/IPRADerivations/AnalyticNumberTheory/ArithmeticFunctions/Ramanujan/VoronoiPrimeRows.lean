import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiJacobiOrders
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiCarry

/-! # Jacobi order rows from vanishing in a prime field

At level M dividing q−1, the Jacobi vanishing bit agrees with the
low bit on every unit translate when j is nonzero modulo M. Thus
the two rows give the same sum against any signed weight on units. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open Primes (prime)
open ModularArithmetic (jacobiBit subst_jacobiBit jacobi_bit)
open SignedUnitPermutation (params subst_params unitDot subst_unitDot unit_dot_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M j t u : PTm n}

def primeData (q h M j t : PTm n) := pairT q (pairT h (params M j t))
ipra_subst primeData [subst_pairT,subst_params]

def primeRows : ZB := ZB.bundle (k := 4)
  (ZT.ofNat (jacobiBit (var 1) (var 2) (var 3) (rem (var 5 * var 0) (var 3)) (var 4)))

theorem prime_at (q h M j t u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (primeRows.val u (primeData q h M j t))
      (ZT.ofNat (jacobiBit q h M (rem (t*u) M) j)) := by
  have eq := ZB.bundle_at (Γ := Γ) (k := 4)
    (ZT.ofNat (jacobiBit (var 1) (var 2) (var 3) (rem (var 5 * var 0) (var 3)) (var 4)))
    u ![q,h,M,j,t]
  simp only [ZT.subst_ofNat,subst_jacobiBit,rem,subst_ap2,PTm.subst_mul,Syn.subst_var,Matrix.cons_val] at eq
  exact eq

def primeSum (x : ZB) (q h t M j w : PTm n) := unitDot primeRows x M (primeData q h M j t) w
ipra_subst primeSum [subst_unitDot,subst_primeData]

private theorem prime_row (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one) (hj : Γ ⊢[PRAAx] neg (dvd M j))
    (uu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (primeRows.val u (primeData q h M j t))
      (ZT.ofNat one * lowRows.val u (params M j t) + ZT.ofNat zero * lowRows.val u (params M j t)) := by
  have bit := jacobi_bit hq hh level hm (Euler.rem_lt hm (t*u))
    (Euler.cop_rem hm (Euler.cop_mul hm ut uu)) hj
  ipra_lc ZT.toZ_eq (prime_at (Γ := Γ) q h M j t u) + natEq bit -
    ZT.toZ_eq (low_at (Γ := Γ) M j t u)

theorem prime_eq_low (x : ZB) (w : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (ut : Γ ⊢[PRAAx] gcd t M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) :
    Γ ⊢[PRAAx] ZT.eq (primeSum x q h t M j w) (jacobiSum x t M j w) := by
  have eq := unit_dot_linear (Γ := Γ) primeRows lowRows lowRows x M (primeData q h M j t)
    (params M j t) (params M j t) w (ZT.ofNat one) (ZT.ofNat zero) (by
      ipra_enter [_hu,uu] with [hq,hh,level,hm,ut,hj] using
        [Fermat.subst_prime,subst_primeData,subst_params,↓Gcd.subst_gcd,dvd,rem,subst_ap2,ZT.subst_ofNat]
      exact prime_row hq hh level hm ut hj uu)
  ipra_zlc [primeSum,jacobiSum,unitDot] eq

#print axioms subst_primeData
#print axioms prime_at
#print axioms subst_primeSum
#print axioms prime_eq_low

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
