import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Coprimality of lifts from q to p q

If p divides q, every lift of a unit is a unit. If p is prime to q,
the lifts of p v with v a unit are units except at index zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.LiftedGcd

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left coprime_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q u v j : PTm n}

theorem shift (u j q : PTm n) : Γ ⊢[PRAAx] gcd (u + j*q) q ≐ gcd u q := by
  have e : Γ ⊢[PRAAx] rem (u + j*q) q ≐ rem u q :=
    (rem_of_eq (congrAdd (.eqRefl u) (mul_comm j q))).eqTrans (Division.rem_add_mul u q j)
  exact (Gcd.gcd_rem _ q).eqSymm.eqTrans
    ((Gcd.congrGcd e (.eqRefl q)).eqTrans (Gcd.gcd_rem u q))

theorem of_dvd (j : PTm n) (h : Γ ⊢[PRAAx] dvd p q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] gcd (u + j*q) (p*q) ≐ one := by
  have cop := (shift u j q).eqTrans hu
  exact coprime_mul_right (Gcd.coprime_divisors cop (dvd_refl _) h) cop

theorem off_zero (hp : Γ ⊢[PRAAx] Primes.prime p) (hpq : Γ ⊢[PRAAx] gcd p q ≐ one)
    (hv : Γ ⊢[PRAAx] gcd v q ≐ one) (hj : Γ ⊢[PRAAx] le one j) (hlt : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] gcd (p*v + j*q) (p*q) ≐ one := by
  have cp := Gcd.coprime_symm (coprime_mul_right (gcd_prime hp (Common.not_dvd_of_lt hj hlt)) hpq)
  have e : Γ ⊢[PRAAx] p*v + j*q ≐ j*q + v*p := by ipra_ring
  exact coprime_mul_right
    ((Gcd.congrGcd e (.eqRefl p)).eqTrans ((shift (j*q) v p).eqTrans cp))
    ((shift (p*v) j q).eqTrans (coprime_mul_left hpq hv))

theorem scale (r : PTm n) (h : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] gcd (r*u) (r*q) ≐ r :=
  (Gcd.gcd_mul_left r u q).eqTrans
    ((congrMul (.eqRefl r) h).eqTrans (Common.mul_one_right r))

#print axioms shift
#print axioms of_dvd
#print axioms off_zero
#print axioms scale

end LeanProofs.IPRA.AnalyticNumberTheory.LiftedGcd
