import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicOrder
import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.PredecessorBounds

/-! # Separation of small exponents giving a prescribed odd residue

If two powers of the same base give the unit r, the exponent difference
is a return time for r itself. A small odd r distinct from 1 forces a
large dyadic divisor of that difference. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.DyadicOrder

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem residue_return {ℓ a b r D : PTm n} (pos : Γ ⊢[PRAAx] D ≐ succ (pred D))
    (unit : Γ ⊢[PRAAx] gcd r D ≐ one) (hab : Γ ⊢[PRAAx] le a b)
    (ha : Γ ⊢[PRAAx] rem (pw ℓ a) D ≐ r) (hb : Γ ⊢[PRAAx] rem (pw ℓ b) D ≐ r) :
    Γ ⊢[PRAAx] rem (pw r (monus b a)) D ≐ rem one D := by
  let e := monus b a
  have cop := (Gcd.gcd_rem (pw ℓ a) D).eqSymm.eqTrans ((Gcd.congrGcd ha (.eqRefl _)).eqTrans unit)
  have split := (pw_add ℓ a e).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le hab).eqSymm (.eqRefl _))
  have hit : Γ ⊢[PRAAx] rem (pw ℓ e) D ≐ rem one D :=
    Gcd.rem_mul_cancel_of_coprime cop ((rem_of_eq split).eqTrans
      (hb.eqTrans (ha.eqSymm.eqTrans (rem_of_eq (Common.mul_one_right _).eqSymm))))
  have start := (rem_of_eq (M := D) ha.eqSymm).eqTrans (Division.rem_idempotent pos)
  have swap : Γ ⊢[PRAAx] pw (pw ℓ a) e ≐ pw (pw ℓ e) a :=
    (pw_pow _ _ _).eqTrans ((congrAp2 powF (mul_comm _ _) (.eqRefl _)).eqTrans (pw_pow _ _ _).eqSymm)
  exact (Order.pw_rem_congr pos start e).eqTrans ((rem_of_eq swap).eqTrans
    ((Order.pw_rem_congr pos hit a).eqTrans (rem_of_eq (Order.pw_one_base a))))

theorem power_separation (r s ℓ a b : PTm n) (hr : Γ ⊢[PRAAx] le two r)
    (odd : Γ ⊢[PRAAx] rem r two ≐ one) (small : Γ ⊢[PRAAx] lt (succ r) (pw two s))
    (hab : Γ ⊢[PRAAx] lt a b) (hb : Γ ⊢[PRAAx] lt b (pw two s))
    (ha₀ : Γ ⊢[PRAAx] rem (pw ℓ a) (pw two (two*s+s)) ≐ r)
    (hb₀ : Γ ⊢[PRAAx] rem (pw ℓ b) (pw two (two*s+s)) ≐ r) :
    Γ ⊢[PRAAx] Fm.bot := by
  let D := pw two (two*s+s)
  have pos := Common.pos_pw (Γ := Γ) Common.two_pos (two*s+s)
  have unit := coprime_pow_right (Gcd.coprime_of_rem_one odd) (two*s+s)
  have h := residue_return pos unit (le_of_lt hab) ha₀ hb₀
  have minus := Common.not_dvd_of_lt (Common.one_le_pred hr)
    (lt_of_le_of_lt (le_trans (Common.predecessor_le r) (le_succ_self r)) small)
  have plus := Common.not_dvd_of_lt (Common.one_le_succ r) small
  refine (Common.not_dvd_of_lt (Common.one_le_monus_of_lt a b hab)
    (lt_of_le_of_lt (Common.monus_le_self b a) hb)).impE ?_
  refine dvd_square_return r D s s _ odd minus plus (dvd_refl D) ?_
  exact (rem_of_eq (pw_mul_bases _ _ _)).eqTrans
    ((Division.rem_mul_congr_all h h).eqTrans (rem_of_eq (one_mul one)))

#print axioms power_separation

end LeanProofs.IPRA.AnalyticNumberTheory.DyadicOrder
