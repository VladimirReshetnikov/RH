import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMomentObstruction

/-! # The translated moment test at the two normalized values

Only y(1) = 1 and y(−1) = −(−1)^e are needed in addition to support on
the units. In particular no multiplicativity is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign sign_sq)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_ofNat)
open SignedUnitPermutation (supported params moments)
open NewtonUnitMatrix (twistFactor)
open Primes (prime)
open ValuationCongruence (cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p : PTm n}

theorem normalized_test (y : ZB) (z : PTm n)
    (norm : Γ ⊢[PRAAx] ZT.eq (y.val one z) (ZT.ofNat one))
    (parity : Γ ⊢[PRAAx] ZT.eq (y.val (monus N one) z) (-(sign e))) :
    Γ ⊢[PRAAx] ZT.eq (test y N e z) (ZT.ofNat two) := by
  ipra_zlc [test] norm - ZT.toZ Γ (sign e) * parity + sign_sq (Γ := Γ) e

theorem normalized_unit (y : ZB) (z : PTm n)
    (norm : Γ ⊢[PRAAx] ZT.eq (y.val one z) (ZT.ofNat one))
    (parity : Γ ⊢[PRAAx] ZT.eq (y.val (monus N one) z) (-(sign e)))
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    Γ ⊢[PRAAx] gcd (zabs (test y N e z)) p ≐ one := by
  have u := (zabs_congr (ZT.toZ_eq (normalized_test y z norm parity))).eqTrans (zabs_ofNat two)
  refine (Gcd.congrGcd u (.eqRefl p)).eqTrans (Gcd.coprime_symm (gcd_prime hp ?_))
  exact Common.not_dvd_of_lt Common.one_le_two (lt_of_le_of_lt (by ipra_le 𝔞 N + 𝔞 e + 1) big)

theorem normalized_moment (y : ZB) (z : PTm n) (support : Γ ⊢[PRAAx] supported y N z)
    (norm : Γ ⊢[PRAAx] ZT.eq (y.val one z) (ZT.ofNat one))
    (parity : Γ ⊢[PRAAx] ZT.eq (y.val (monus N one) z) (-(sign e)))
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let c := primitiveMultiplier N p
    let m := cutoff p (twistFactor N e)
    let a := params N (unitData N m c e p) z
    Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift N) ≐ one) ⋏
      neg (dvd (Syn.shift m) (zabs ((moments diffRows y).val (var 0) (Syn.shift a))))) :=
  unit_moment y z support (normalized_unit y z norm parity hp big) large he hp big

#print axioms normalized_test
#print axioms normalized_unit
#print axioms normalized_moment

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
