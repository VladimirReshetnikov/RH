import IPRADerivations.Core.EuclidLemma

/-! # Recovering a divisor from a paired factorization

If q and r divide a and b respectively, and their product P is coprime
to the remaining factor of a b, then q is exactly the gcd of P and a. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.Coprime

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r P a b c : PTm n}

theorem paired_divisors (hqr : Γ ⊢[PRAAx] q*r ≐ P) (hp : Γ ⊢[PRAAx] le one P)
    (hqa : Γ ⊢[PRAAx] dvd q a) (hrb : Γ ⊢[PRAAx] dvd r b)
    (hab : Γ ⊢[PRAAx] a*b ≐ P*c) (hc : Γ ⊢[PRAAx] gcd P c ≐ one) :
    Γ ⊢[PRAAx] q ≐ gcd P a := by
  have ha := factor_of_dvd hqa
  have split : Γ ⊢[PRAAx] c ≐ quo a q * quo b r := by
    apply Common.mul_cancel_eq (Common.pos_of_one_le hp)
    refine (hab.eqSymm.eqTrans (congrMul ha (factor_of_dvd hrb))).eqTrans ?_
    refine .eqTrans ?_ (congrMul hqr (.eqRefl _))
    ipra_ring
  have cop := Gcd.coprime_divisors hc
    (dvd_of_multiple (hqr.eqSymm.eqTrans (mul_comm q r))) (dvd_of_multiple split)
  exact ((Gcd.congrGcd hqr.eqSymm ha).eqTrans ((Gcd.gcd_mul_left q r (quo a q)).eqTrans
    ((congrMul (.eqRefl q) cop).eqTrans (Common.mul_one_right q)))).eqSymm

#print axioms paired_divisors

end LeanProofs.IPRA.DiophantineNumberTheory.Coprime
