import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.Rec2Tactic

/-! # A nilpotent root of X² − X + t

Starting at zero, iterate x ↦ t + x². Every iterate is a multiple
of t, so the sum of two consecutive iterates supplies one extra
factor of t in their difference of squares. The construction works
for every divisor of t^k, including composite moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def step : PTm 3 := var 2 + var 1 * var 1

def root (t k : PTm n) := ap2 (rec2 zero step) k t

ipra_subst root [subst_ap2]

theorem root_zero (t : PTm n) : Γ ⊢[PRAAx] root t zero ≐ zero := by
  ipra_rec2

theorem root_succ (t k : PTm n) :
    Γ ⊢[PRAAx] root t (succ k) ≐ t + root t k * root t k := by
  ipra_rec2 [step]

theorem multiple (t k : PTm n) : Γ ⊢[PRAAx] dvd t (root t k) := by
  ipra_induct k using [subst_root,dvd,rem]
  · exact dvd_congr (root_zero t).eqSymm (rem_zero t)
  · ipra_step [ih] using [subst_root,dvd,rem]
    exact dvd_congr (root_succ _ _).eqSymm (dvd_add_all (dvd_refl _) (dvd_mul_all _ ih))

theorem square_gain {x y t m : PTm n} (eq : Γ ⊢[PRAAx] rem x m ≐ rem y m)
    (div : Γ ⊢[PRAAx] dvd t (x+y)) :
    Γ ⊢[PRAAx] rem (x*x) (m*t) ≐ rem (y*y) (m*t) := by
  refine Division.rem_eq_of_add_mul_eq
    (i := quo y m * quo (x+y) t) (j := quo x m * quo (x+y) t) ?_
  ipra_lc 𝔞 (x+y) * natEq (Division.add_mul_eq_of_rem_eq eq) +
    𝔞 m * (𝔞 (quo x m) - 𝔞 (quo y m)) * natEq (factor_of_dvd div)

theorem consecutive (t k : PTm n) :
    Γ ⊢[PRAAx] rem (root t (succ k)) (pw t (succ k)) ≐ rem (root t k) (pw t (succ k)) := by
  ipra_induct k using [subst_root,pw,rem]
  · exact (congrAp2 remF (.eqRefl _) (pw_one t)).eqTrans ((multiple t (succ zero)).eqTrans
      ((congrAp2 remF (root_zero t) (pw_one t)).eqTrans (rem_zero t)).eqSymm)
  · ipra_step [ih] using [subst_root,pw,rem]
    ipra_scope i sh Δ shifting [t]
    have squares := square_gain ih (dvd_add_all (multiple t' (succ i)) (multiple t' i))
    have modulus := pw_succ (Γ := Δ) t' (succ i)
    exact (congrAp2 remF (root_succ t' (succ i)) modulus).eqTrans
      ((Division.rem_add_congr_all (.eqRefl _) squares).eqTrans
        (congrAp2 remF (root_succ t' i) modulus).eqSymm)

theorem lift (t k P : PTm n) (h : Γ ⊢[PRAAx] dvd P (pw t k)) :
    Γ ⊢[PRAAx] (rem (root t k * root t k + t) P ≐ rem (root t k) P) ⋏
      dvd P (pw (root t k) k) := by
  have eq := (add_comm (Γ := Γ) (root t k * root t k) t).eqTrans (root_succ t k).eqSymm
  have hd := dvd_trans_all h (dvd_of_multiple (pw_succ t k))
  exact .andI ((rem_of_eq eq).eqTrans (rem_congr_of_dvd hd (consecutive t k)))
    (dvd_trans_all h (Common.pw_dvd_of_dvd k (multiple t k)))

theorem lift_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (dvd (var 2) (pw (var 0) (var 1)) ⟶
      (rem (root (var 0) (var 1) * root (var 0) (var 1) + var 0) (var 2) ≐
        rem (root (var 0) (var 1)) (var 2)) ⋏
      dvd (var 2) (pw (root (var 0) (var 1)) (var 1))) :=
  closeUniv 3 (.impI (lift _ _ _ Prf.hyp0))

#print axioms subst_root
#print axioms root_zero
#print axioms root_succ
#print axioms multiple
#print axioms square_gain
#print axioms consecutive
#print axioms lift
#print axioms lift_closed

end LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift
