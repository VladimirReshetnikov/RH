import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportExchange

/-! # Opposite labels preserve the even-power support

Under an odd hit, the action by −p commutes pointwise with restricting
a table to the even powers. No invariance of the payload is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ModularArithmetic (negativePower negative_product negative_action)
open ReducedResidues (label oppositeCodes opposite_codes_at unitAction unit_action_label)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem opposite_at {p q D i s : PTm n} (M : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd q D)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one)) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let e := succ (two*i)
    Γ ⊢[PRAAx] entry (oppositeCodes p D (supportTable p q e D M)) s ≐
      entry (supportTable p q e D (oppositeCodes p D M)) s := by
  intro e
  let t := entry (unitAction D (negativePower p D one)) s
  have act := unit_action_label D _ _ s hD (negative_product p D one hD cop) hs
  have route : Γ ⊢[PRAAx] dvd q (label D s*pw p (succ (two*zero))+label D t) := by
    have step := congrAp2 (Γ := Γ) powF (congrSucc (mul_zero two)) (.eqRefl p)
    exact dvd_trans_all div (dvd_congr (congrAdd (congrMul (.eqRefl _) step) act.andE₂).eqSymm
      (negative_action p D one (label D s) hD))
  have same := action p q i _ _ zero hq hit route
  exact (opposite_codes_at _ _ _ _ hs).eqTrans ((table_at _ _ _ _ _ t act.andE₁).eqTrans
    ((congrMul same.eqSymm (opposite_codes_at p D M s hs).eqSymm).eqTrans
      (table_at _ _ _ _ _ s hs).eqSymm))

#print axioms opposite_at

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
