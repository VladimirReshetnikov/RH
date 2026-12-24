import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiNormalizedMoments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitRestriction
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # The parity test from normalization modulo p

The test is congruent to two modulo p. Thus the large-prime
obstruction only needs the endpoint conditions at the first level. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign sign_sq)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
  (dvd_signed_mul dvd_zabs_add dvd_zabs_iff_of_dvd_sub)
open SignedUnitPermutation (unitPart unmask_one unmask_minus_one)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p : PTm n}

theorem modular_test (y : ZB) (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (norm : Γ ⊢[PRAAx] dvd p (zabs (y.val one z - ZT.ofNat one)))
    (parity : Γ ⊢[PRAAx] dvd p (zabs (y.val (monus N one) z + sign e * y.val one z))) :
    Γ ⊢[PRAAx] dvd p (zabs (ZT.ofNat two - test y N e z)) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have a := dvd_signed_mul p _ (-(ZT.ofNat two)) pos norm
  have b := dvd_signed_mul p _ (sign e) pos parity
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_two_le hp.andE₁) a b)
  ipra_lc [test] ZT.toZ Γ (y.val one z) * ZT.toZ_eq (sign_sq (Γ := Γ) e)

theorem modular_test_unit (y : ZB) (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (big : Γ ⊢[PRAAx] lt (N+e+num 3) p)
    (norm : Γ ⊢[PRAAx] dvd p (zabs (y.val one z - ZT.ofNat one)))
    (parity : Γ ⊢[PRAAx] dvd p (zabs (y.val (monus N one) z + sign e * y.val one z))) :
    Γ ⊢[PRAAx] gcd (zabs (test y N e z)) p ≐ one := by
  have eq := dvd_zabs_iff_of_dvd_sub (Common.pos_of_two_le hp.andE₁) (modular_test y z hp norm parity)
  have small := Common.not_dvd_of_lt Common.one_le_two
    (lt_of_le_of_lt (by ipra_le 𝔞 N + 𝔞 e + 1) big)
  exact Gcd.coprime_symm (gcd_prime hp (.impI (small.wk.impE (eq.andE₂.wk.impE .hyp0))))

theorem modular_unit_part (y : ZB) (z : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p)
    (norm : Γ ⊢[PRAAx] dvd p (zabs (y.val one z - ZT.ofNat one)))
    (parity : Γ ⊢[PRAAx] dvd p (zabs (y.val (monus N one) z + sign e * y.val one z))) :
    Γ ⊢[PRAAx] gcd (zabs (test (unitPart y) N e (pairT N z))) p ≐ one := by
  have hi := ZT.toZ_eq (unmask_one y z hn)
  refine modular_test_unit (unitPart y) (pairT N z) hp big
    (dvd_congr (zabs_congr ?_) norm) (dvd_congr (zabs_congr ?_) parity)
  · ipra_lc -hi
  · ipra_lc -ZT.toZ_eq (unmask_minus_one y z hn) - ZT.toZ Γ (sign e) * hi

#print axioms modular_test
#print axioms modular_test_unit
#print axioms modular_unit_part

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
