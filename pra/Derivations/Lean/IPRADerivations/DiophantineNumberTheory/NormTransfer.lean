import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Transferring a small factor across a norm identity

In t u b = uᵐ a with t and u coprime, t divides a. The computed quotient
s = a / t is also the factor of b left after removing u^(m−1). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.NormTransfer

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (factorial_quotient)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right pos_of_eq_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t u C m D a b s : PTm n}

/-- Both factorizations use the same computed quotient. -/
theorem factors (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (hm : Γ ⊢[PRAAx] le one m) (cop : Γ ⊢[PRAAx] gcd t u ≐ one)
    (eq : Γ ⊢[PRAAx] t*u*b ≐ pw u m*a) :
    Γ ⊢[PRAAx] (a ≐ t*quo a t) ⋏ (b ≐ quo a t*pw u (pred m)) := by
  have ha := factor_of_dvd (Gcd.gauss (coprime_pow_right cop m)
    (dvd_of_multiple (eq.eqSymm.eqTrans (mul_assoc t u b))))
  have power := (congrAp2 powF (Common.pos_of_one_le hm) (.eqRefl u)).eqTrans (pw_succ u (pred m))
  refine .andI ha (Common.mul_cancel_eq (Common.pos_of_one_le (Common.one_le_mul t u ht hu)) ?_)
  exact eq.eqTrans ((congrMul power ha).eqTrans (by ipra_ring))

/-- The box bound and the choice of scale put the quotient in [1, C]. -/
theorem transfer (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] le one a)
    (box : Γ ⊢[PRAAx] le a (C*pw D m)) (scale : Γ ⊢[PRAAx] le (pw D m) t)
    (cop : Γ ⊢[PRAAx] gcd t u ≐ one) (eq : Γ ⊢[PRAAx] t*u*b ≐ pw u m*a) :
    Γ ⊢[PRAAx] le one (quo a t) ⋏ (le (quo a t) C ⋏
      ((a ≐ t*quo a t) ⋏ (b ≐ quo a t*pw u (pred m)))) := by
  have h := factors ht hu hm cop eq
  refine .andI (Common.one_le_of_pos (pos_of_eq_mul (Common.pos_of_one_le ha) h.andE₁)) (.andI ?_ h)
  exact Common.mul_cancel_le ht
    (le_congr h.andE₁ (mul_comm C t) (le_trans box (mul_le_mul_left C scale)))

/-- Avoiding the factors of C! makes every power coprime to any s in [1, C]. -/
theorem coprime_power (e : PTm n) (hs : Γ ⊢[PRAAx] le one s) (bound : Γ ⊢[PRAAx] le s C)
    (clean : Γ ⊢[PRAAx] gcd u (fact C) ≐ one) :
    Γ ⊢[PRAAx] gcd s (pw u e) ≐ one :=
  coprime_pow_right (Gcd.coprime_divisors (Gcd.coprime_symm clean)
    (dvd_of_multiple (factorial_quotient s C hs bound).eqSymm) (dvd_refl u)) e

#print axioms factors
#print axioms transfer
#print axioms coprime_power

end LeanProofs.IPRA.DiophantineNumberTheory.NormTransfer
