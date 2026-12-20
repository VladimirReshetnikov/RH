import IPRADerivations.Algebra.DividedPowers.RootlessHalfPower

/-! # A fourth root of 63 modulo `p^K` at an inert prime `p ≡ 3 (mod 4)`

When `p ∤ 3` and `x² + 7` has no root, the factorization `63 = 7·3²`
gives `63^((p−1)/2) ≡ 1` modulo `p`. Lift this relation to the odd
exponent `H = ((p−1)/2)·p^(K−1)` and take two successive square roots
by raising to `⌊H/2⌋+1`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `63^((p−1)/2) ≡ 1` modulo an odd prime `p` with `(p−1)/2` odd, `p ∤ 3` and `x² + 7`
rootless. -/
theorem sixty_three_half_power (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero)) (miss : Γ ⊢[PRAAx] noRoot p (num 7)) :
    Γ ⊢[PRAAx] rem (pw (num 63) (half p)) p ≐ rem one p :=
  rootless_square_half_power p (num 7) (num 3) (num 63) hp hodd m4 miss
    (gcd_prime hp three) (by ipra_ring)

/-- An explicit fourth root of 63 modulo `p^K`. -/
theorem septic_fourth_root (p K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero)) (miss : Γ ⊢[PRAAx] noRoot p (num 7))
    (hK : Γ ⊢[PRAAx] le one K) :
    let H := half p * pw p (pred K)
    let c := pw (num 63) ((half H + one) * (half H + one))
    Γ ⊢[PRAAx] rem (c * c * (c * c)) (pw p K) ≐ rem (num 63) (pw p K) :=
  fourth_root_at_prime_power p K (num 63) hp hodd m4 hK
    (sixty_three_half_power p hp hodd m4 three miss)

#print axioms sixty_three_half_power
#print axioms septic_fourth_root

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
