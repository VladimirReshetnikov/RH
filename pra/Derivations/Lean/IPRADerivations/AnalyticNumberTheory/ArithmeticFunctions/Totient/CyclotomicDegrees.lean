import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # Cyclotomic degrees at prime powers and coprime products

At conductor p^(e+1) the degree is (p−1)p^e. The same formula gives
the dimension of the signed shift at a power of two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.CyclotomicDegrees

open_ipra
open Primes (prime)
open Totient (phi totBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m s e D E h k : PTm n}

theorem odd_degree (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (stride : Γ ⊢[PRAAx] s ≐ pw p e) :
    Γ ⊢[PRAAx] m*s ≐ phi (s*succ m) := by
  have lower : Γ ⊢[PRAAx] monus p one ≐ m :=
    (monus_succ p zero).eqTrans ((congrPred ((monus_zero p).eqTrans size)).eqTrans (pred_succ m))
  have conductor := (pw_succ p e).eqTrans (congrMul stride.eqSymm size)
  exact (mul_comm m s).eqTrans ((congrMul stride lower.eqSymm).eqTrans
    ((PhiLower.phi_ppow hp e).eqSymm.eqTrans (congrAp2 (sumF totBody) conductor conductor)))

theorem binary_degree (a : PTm n) (hp : Γ ⊢[PRAAx] prime two) :
    Γ ⊢[PRAAx] pw two (succ a) ≐ phi (pw two (succ a)*two) :=
  (one_mul (pw two (succ a))).eqSymm.eqTrans
    (odd_degree (m := one) (e := succ a) hp (.eqRefl two) (.eqRefl _))

theorem product_degree (hd : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] gcd D E ≐ one) (a : Γ ⊢[PRAAx] h ≐ phi D)
    (b : Γ ⊢[PRAAx] k ≐ phi E) :
    Γ ⊢[PRAAx] h*k ≐ phi (D*E) :=
  (congrMul a b).eqTrans
    (Multiplicative.phi_mul_at (Common.pos_of_one_le hd) (Common.pos_of_one_le he) hc).eqSymm

#print axioms odd_degree
#print axioms binary_degree
#print axioms product_degree

end LeanProofs.IPRA.AnalyticNumberTheory.CyclotomicDegrees
