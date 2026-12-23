import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FrameNormalization
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue

/-! # Frame normalization at prime-power precision

The bounded inverse at full precision reduces to the scalar used by
the Fourier frame at the residue prime. This includes p = 2. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d b k a t : PTm n}

theorem prime_power_inverse_reduces (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (ha : Γ ⊢[PRAAx] neg (dvd p a))
    (ht : Γ ⊢[PRAAx] rem (a*t) p ≐ one) :
    Γ ⊢[PRAAx] rem (primePowerInverse p d a) p ≐ rem t p := by
  have inv := prime_power_inverse p d a hp hd ha
  have low := (rem_rem_of_dvd (x := primePowerInverse p d a * a) (Common.dvd_pw p hd)).eqSymm
  refine Gcd.rem_mul_cancel_of_coprime (Gcd.coprime_symm (gcd_prime hp ha)) ?_
  exact (rem_of_eq (mul_comm _ _)).eqTrans (low.eqTrans ((rem_of_eq inv).eqTrans
    ((Euler.rem_small hp.andE₁ hp.andE₁).eqTrans ht.eqSymm)))

theorem frame_inverse_reduces (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] neg (dvd p b))
    (hk : Γ ⊢[PRAAx] neg (dvd p k)) :
    Γ ⊢[PRAAx] rem (primePowerInverse p d (b*k)) p ≐ rem (frameInverse p b k) p :=
  prime_power_inverse_reduces hp hd (prime_not_dvd_mul hp hb hk) (frame_inverse p b k hp hb hk)

theorem prime_power_frame_normalization (m r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] m*r ≐ b*b)
    (hb : Γ ⊢[PRAAx] neg (dvd p b)) (hk : Γ ⊢[PRAAx] neg (dvd p k)) :
    let t := primePowerInverse p d (b*k)
    Γ ⊢[PRAAx] rem (m*(r*(k*k))*(t*t)) (pw p d) ≐ one := by
  have inv := prime_power_inverse p d (b*k) hp hd (prime_not_dvd_mul hp hb hk)
  exact frame_normalization_of_inverse _ _ _ _ _ _ (le_trans hp.andE₁ (le_base_pw hd)) hs
    ((rem_of_eq (mul_comm _ _)).eqTrans inv)

#print axioms prime_power_inverse_reduces
#print axioms frame_inverse_reduces
#print axioms prime_power_frame_normalization

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
