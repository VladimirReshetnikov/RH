import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueReflection
import IPRADerivations.Combinatorics.BinomialLinear
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # The negative unit at a multiple modulus

The representative Nm−1 reduces to N−1 modulo N. Its powers act
modulo m by the alternating sign, which is its own inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign sign_zero sign_succ sign_sq)
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_ofNat zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul dvd_zabs_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m d e : PTm n}

theorem negative_unit (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m) :
    let d := monus (N*m) one
    Γ ⊢[PRAAx] lt d (N*m) ⋏ (gcd d (N*m) ≐ one) ⋏ (rem d N ≐ monus N one) := by
  intro d
  have pos := le_trans Common.one_le_two hn
  have product := Common.one_le_mul N m pos hm
  have reduce := minus_one_remainder_factor N m (Common.pos_of_two_le hn) (Common.pos_of_one_le hm)
  exact .andI (Common.monus_succ_lt _ zero product)
    (.andI (minus_one_unit _ (Common.pos_of_one_le product))
      (reduce.eqTrans (Euler.rem_small hn (Common.monus_succ_lt N zero pos))))

private theorem sign_step (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd m (one+d))
    (ih : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw d e) - sign e))) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw d (succ e)) - sign (succ e))) := by
  have correction := dvd_congr (zabs_scale (one+d) (sign e)).eqSymm (dvd_mul_all _ hd)
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_one_le hm)
    (dvd_signed_mul m _ (ZT.ofNat d) hm ih) correction)
  ipra_lc -natEq (pw_succ (Γ := Γ) d e) + ZT.toZ_eq (sign_succ (Γ := Γ) e)

/-- Any representative of −1 has the expected signed powers, including exponent zero. -/
theorem power_sign_of_dvd (e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] dvd m (one+d)) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw d e) - sign e)) := by
  ipra_induct e (by trivial) using [dvd,subst_zabs,ZT.subst_sub,ZT.subst_ofNat,pw,subst_ap2,subst_sign]
  · have init : ZT.toZ Γ (ZT.ofNat (pw d zero) - sign zero) = ZT.toZ Γ (ZT.ofNat zero) := by
      ipra_lc natEq (pw_zero (Γ := Γ) d) - ZT.toZ_eq (sign_zero (Γ := Γ))
    exact dvd_congr ((zabs_congr init).eqTrans (zabs_ofNat _)).eqSymm (rem_zero _)
  · ipra_step [ih] with [hm,hd] using [dvd,subst_zabs,ZT.subst_sub,ZT.subst_ofNat,pw,subst_ap2,subst_sign]
    exact sign_step hm hd ih

theorem negative_unit_power (e : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw (monus (N*m) one) e) - sign e)) := by
  have pos := Common.one_le_mul N m (le_trans Common.one_le_two hn) hm
  exact power_sign_of_dvd e hm (dvd_of_multiple ((eq_add_of_le pos).eqSymm.eqTrans (mul_comm N m)))

theorem negative_unit_cancel {u v : ZT n} (hn : Γ ⊢[PRAAx] le two N)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw (monus (N*m) one) e) * u - v))) :
    Γ ⊢[PRAAx] dvd m (zabs (u - sign e * v)) := by
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_one_le hm)
    (dvd_signed_mul m _ (sign e) hm h)
    (dvd_signed_mul m _ (-(sign e * u)) hm (negative_unit_power e hn hm)))
  ipra_lc ZT.toZ Γ u * ZT.toZ_eq (sign_sq (Γ := Γ) e)

#print axioms negative_unit
#print axioms power_sign_of_dvd
#print axioms negative_unit_power
#print axioms negative_unit_cancel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
