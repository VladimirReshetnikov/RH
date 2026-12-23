import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderCertificates

/-! # A period for even and odd powers

If p is odd and U divides p+1, its square is one modulo 2U.
Every odd power then has the same residue as p even at this
doubled modulus. No primality hypothesis is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.OddPowerPeriod

open_ipra
open LeanProofs.IPRA.Division (rem_add_congr_all rem_mul_congr_all)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square (p U : PTm n) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hit : Γ ⊢[PRAAx] dvd U (p+one)) :
    Γ ⊢[PRAAx] rem (p*p) (two*U) ≐ rem one (two*U) := by
  have split := (div_mod_eq (Γ := Γ) p two).eqTrans (congrAdd (.eqRefl _) odd)
  refine (rem_of_eq ?_).eqTrans (Division.rem_add_mul one (two*U) (quo p two*quo (p+one) U))
  ipra_lc (𝔞 p+1)*natEq split + 𝔞 (two*quo p two)*natEq (factor_of_dvd hit)

theorem even_power (p D i : PTm n) (sq : Γ ⊢[PRAAx] rem (p*p) D ≐ rem one D) :
    Γ ⊢[PRAAx] rem (pw p (two*i)) D ≐ rem one D := by
  ipra_induct i using [rem,pw]
  · exact rem_of_eq ((congrAp2 powF (mul_zero _) (.eqRefl _)).eqTrans (pw_zero _))
  · ipra_step [ih] with [sq] using [rem,pw]
    ipra_scope j sh Δ shifting [p,D]
    have e : Δ ⊢[PRAAx] two*succ j ≐ succ (succ (two*j)) := by ipra_ring
    have step : Δ ⊢[PRAAx] pw p' (two*succ j) ≐ pw p' (two*j)*(p'*p') := by
      ipra_rw [e,pw_succ,pw_succ,mul_assoc] using [pw]
    exact (rem_of_eq step).eqTrans ((rem_mul_congr_all ih sq).eqTrans (rem_of_eq (one_mul _)))

theorem odd_power (p D i : PTm n) (sq : Γ ⊢[PRAAx] rem (p*p) D ≐ rem one D) :
    Γ ⊢[PRAAx] rem (pw p (succ (two*i))) D ≐ rem p D :=
  (rem_of_eq (pw_succ _ _)).eqTrans
    ((rem_mul_congr_all (even_power p D i sq) (.eqRefl _)).eqTrans (rem_of_eq (one_mul _)))

theorem exact_divisor (p U i : PTm n) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hit : Γ ⊢[PRAAx] dvd U (p+one)) (miss : Γ ⊢[PRAAx] neg (dvd (two*U) (p+one))) :
    Γ ⊢[PRAAx] dvd U (pw p (succ (two*i))+one) ⋏
      neg (dvd (two*U) (pw p (succ (two*i))+one)) := by
  have e := rem_add_congr_all (odd_power p (two*U) i (square p U odd hit))
    (.eqRefl (rem one (two*U)))
  have div : Γ ⊢[PRAAx] dvd U (two*U) := dvd_of_multiple (mul_comm _ _)
  exact .andI ((rem_congr_of_dvd div e).eqTrans hit)
    (.impI (miss.wk.impE (e.eqSymm.wk.eqTrans .hyp0)))

#print axioms square
#print axioms even_power
#print axioms odd_power
#print axioms exact_divisor

end LeanProofs.IPRA.AnalyticNumberTheory.OddPowerPeriod
