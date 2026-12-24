import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.IntOrder

/-! # Reducing a product before taking a power

Reducing modulo Nm preserves the result modulo m. The difference of
the two computed quotients gives a signed witness after multiplication
by any signed weight. Both statements include modulus zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_reduction (N m t u e : PTm n) :
    Γ ⊢[PRAAx] rem (pw (rem (t*u) (N*m)) e) m ≐ rem (pw t e * pw u e) m := by
  refine Prf.eqTrans ?_ (rem_of_eq (pw_mul_bases t u e))
  refine .orE (zero_or_succ m) ?_ (rem_pow_congr .hyp0
    (rem_rem_of_dvd (dvd_of_multiple (mul_comm N m))) e)
  exact rem_of_eq (congrAp2 powF (.eqRefl e)
    ((congrAp2 remF (.eqRefl _) (mul_eq_zero_of_right .hyp0)).eqTrans (Division.rem_by_zero _)))

theorem weighted_congruence {a b m : PTm n} (z : ZT n)
    (h : Γ ⊢[PRAAx] rem a m ≐ rem b m) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat a * z - ZT.ofNat b * z)) := by
  have eq : ZT.toZ Γ (ZT.ofNat a * z - ZT.ofNat b * z) =
      ZT.toZ Γ (ZT.ofNat m * ((ZT.ofNat (quo a m) - ZT.ofNat (quo b m)) * z)) := by
    ipra_lc ZT.toZ Γ z * natEq (Division.add_mul_eq_of_rem_eq h)
  exact dvd_of_multiple ((zabs_congr eq).eqTrans (zabs_scale _ _))

theorem weighted_power_reduction (N m t u e : PTm n) (z : ZT n) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw (rem (t*u) (N*m)) e) * z -
      ZT.ofNat (pw t e * pw u e) * z)) :=
  weighted_congruence z (power_reduction N m t u e)

#print axioms power_reduction
#print axioms weighted_congruence
#print axioms weighted_power_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
