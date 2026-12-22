import IPRADerivations.Core.EuclidLemma

/-! # Scaling the right inputs of a gcd

The right-factor versions below follow by commutativity from
`Gcd.dvd_mul_gcd`, `dvd_mul_pair` and `Gcd.gcd_mul_left`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ScaledGcd

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b d k : PTm n}

theorem dvd_scaled_gcd (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ha : Γ ⊢[PRAAx] dvd d (a*k)) (hb : Γ ⊢[PRAAx] dvd d (b*k)) :
    Γ ⊢[PRAAx] dvd d (gcd a b*k) :=
  dvd_congr (mul_comm k _) (Gcd.dvd_mul_gcd
    (dvd_congr (mul_comm a k) ha) (dvd_congr (mul_comm b k) hb))

theorem scale_dvd (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (_hk : Γ ⊢[PRAAx] k ≐ succ (pred k))
    (ha : Γ ⊢[PRAAx] dvd d a) : Γ ⊢[PRAAx] dvd (d*k) (a*k) :=
  dvd_mul_pair ha (dvd_refl k)

theorem cancel_dvd (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hk : Γ ⊢[PRAAx] k ≐ succ (pred k))
    (ha : Γ ⊢[PRAAx] dvd (d*k) (a*k)) : Γ ⊢[PRAAx] dvd d a := by
  refine dvd_of_multiple (k := quo (a*k) (d*k)) (mul_eq_cancel_at hk ?_)
  exact (mul_comm _ _).eqTrans ((factor_of_dvd ha).eqTrans (by ipra_ring))

theorem gcd_scale (b : PTm n) (_ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (_hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) :
    Γ ⊢[PRAAx] gcd (a*k) (b*k) ≐ gcd a b*k :=
  (Gcd.congrGcd (mul_comm a k) (mul_comm b k)).eqTrans
    ((Gcd.gcd_mul_left k a b).eqTrans (mul_comm _ _))

#print axioms gcd_scale
#print axioms cancel_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.ScaledGcd
