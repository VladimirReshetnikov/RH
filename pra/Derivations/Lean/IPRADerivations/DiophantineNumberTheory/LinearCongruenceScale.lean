import IPRADerivations.Core.Gcd

/-! # Recover a congruence from a scaled comparison

A congruence of multiples by positive t determines each residue modulo g
when g t divides the comparison modulus. This includes the case
where multiplying by t loses precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Descend to `g*t` before cancelling `t`. Both moduli can be zero. -/
theorem rem_of_scaled_all {q g t x y : PTm n}
    (ht : Γ ⊢[PRAAx] le one t) (reserve : Γ ⊢[PRAAx] dvd (g*t) q)
    (eq : Γ ⊢[PRAAx] rem (t*x) q ≐ rem (t*y) q) :
    Γ ⊢[PRAAx] rem x g ≐ rem y g := by
  have e := Division.add_mul_eq_of_rem_eq (rem_congr_of_dvd reserve eq)
  refine Division.rem_eq_of_add_mul_eq (i := quo (t*y) (g*t)) (j := quo (t*x) (g*t)) ?_
  apply mul_eq_cancel_at ((eq_add_of_le ht).eqTrans (succ_add _ _))
  ipra_lc natEq e

theorem rem_of_scaled {q g t x y : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (ht : Γ ⊢[PRAAx] le one t) (reserve : Γ ⊢[PRAAx] dvd (g*t) q)
    (eq : Γ ⊢[PRAAx] rem (t*x) q ≐ rem (t*y) q) :
    Γ ⊢[PRAAx] rem x g ≐ rem y g :=
  let _ := hq
  let _ := hg
  rem_of_scaled_all ht reserve eq

theorem dvd_of_scaled {q g t x y : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (ht : Γ ⊢[PRAAx] le one t) (reserve : Γ ⊢[PRAAx] dvd (g*t) q)
    (eq : Γ ⊢[PRAAx] rem (t*x) q ≐ rem (t*y) q)
    (div : Γ ⊢[PRAAx] dvd g x) : Γ ⊢[PRAAx] dvd g y :=
  (rem_of_scaled hq hg ht reserve eq).eqSymm.eqTrans div

/-- The divisibility reserve for a multiple suffices for each factor. -/
theorem reserve_factor_all {q c a t : PTm n}
    (reserve : Γ ⊢[PRAAx] dvd (gcd (c*a) q*t) q) :
    Γ ⊢[PRAAx] dvd (gcd c q*t) q :=
  dvd_trans_all (dvd_mul_pair
    (Gcd.gcd_dvd_gcd (dvd_of_multiple (.eqRefl (c*a))) (dvd_refl q)) (dvd_refl t)) reserve

theorem reserve_factor {q c a t : PTm n}
    (hc : Γ ⊢[PRAAx] le one c) (ha : Γ ⊢[PRAAx] le one a)
    (ht : Γ ⊢[PRAAx] le one t) (reserve : Γ ⊢[PRAAx] dvd (gcd (c*a) q*t) q) :
    Γ ⊢[PRAAx] dvd (gcd c q*t) q :=
  let _ := hc
  let _ := ha
  let _ := ht
  reserve_factor_all reserve

#print axioms reserve_factor
#print axioms rem_of_scaled
#print axioms dvd_of_scaled

end LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
