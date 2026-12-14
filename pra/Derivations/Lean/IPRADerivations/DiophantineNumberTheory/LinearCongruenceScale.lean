import IPRADerivations.DiophantineNumberTheory.LinearCongruenceCriteria

/-! # Recover a congruence from a scaled comparison

A congruence of multiples by t determines each residue modulo g
when g t divides the comparison modulus. This includes the case
where multiplying by t loses precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_of_scaled {q g t x y : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (ht : Γ ⊢[PRAAx] le one t) (reserve : Γ ⊢[PRAAx] dvd (g*t) q)
    (eq : Γ ⊢[PRAAx] rem (t*x) q ≐ rem (t*y) q) :
    Γ ⊢[PRAAx] rem x g ≐ rem y g := by
  let z := quo q (g*t)
  have pos := Common.pos_of_one_le hq
  have pg := Common.pos_of_one_le hg
  have e := eq_of_dvd' (Common.pos_of_one_le (Common.one_le_mul _ _ hg ht)) reserve
  have lift (a b : PTm n) :
      Γ ⊢[PRAAx] t*a + q*b ≐ t*(g*(z*b) + a) := by
    refine (congrAdd (.eqRefl _) (congrMul e (.eqRefl b))).eqTrans ?_
    unfold z
    ipra_ring
  have cross := cross_alg (dm pos (t*x)).andE₁ (dm pos (t*y)).andE₁ eq
  have down := Common.mul_cancel_eq (Common.pos_of_one_le ht)
    ((lift x _).eqSymm.eqTrans (cross.eqTrans (lift y _)))
  exact (rem_add_mul pg (z*quo (t*y) q) x).eqSymm.eqTrans
    ((congrAp2 remF down (.eqRefl g)).eqTrans (rem_add_mul pg _ _))

theorem dvd_of_scaled {q g t x y : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (ht : Γ ⊢[PRAAx] le one t) (reserve : Γ ⊢[PRAAx] dvd (g*t) q)
    (eq : Γ ⊢[PRAAx] rem (t*x) q ≐ rem (t*y) q)
    (div : Γ ⊢[PRAAx] dvd g x) : Γ ⊢[PRAAx] dvd g y :=
  (rem_of_scaled hq hg ht reserve eq).eqSymm.eqTrans div

theorem reserve_factor {q c a t : PTm n}
    (hc : Γ ⊢[PRAAx] le one c) (ha : Γ ⊢[PRAAx] le one a)
    (ht : Γ ⊢[PRAAx] le one t) (reserve : Γ ⊢[PRAAx] dvd (gcd (c*a) q*t) q) :
    Γ ⊢[PRAAx] dvd (gcd c q*t) q := by
  have pc := Common.pos_of_one_le hc
  have pg := gcd_pos (B := q) pc
  have div := gcd_dvd' (b := q) pc
  have sub := gcd_greatest' pg (dvd_mul' pg a div.andE₁) div.andE₂
  have big := gcd_pos (B := q) (Common.pos_of_one_le (Common.one_le_mul _ _ hc ha))
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_of_pos pg) ht)
  have pos' := Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_of_pos big) ht)
  refine dvd_trans' pos pos' (dvd_of_eq' pos (w := quo (gcd (c*a) q) (gcd c q)) ?_) reserve
  refine (congrMul (eq_of_dvd' pg sub) (.eqRefl t)).eqTrans ?_
  ipra_ring

#print axioms reserve_factor
#print axioms rem_of_scaled
#print axioms dvd_of_scaled

end LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
