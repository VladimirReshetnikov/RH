import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimePowerProjections
import IPRADerivations.Core.BinderTactics

/-! # Exact periods of powers and their coprime projections

The period condition includes divisibility for every returning exponent.
It therefore passes to a factor without a new search for the order. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open CoprimePowerProjections (project subst_project project_period project_detect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q W M N D E s : PTm n}

def primitivePeriod (q W M : PTm n) :=
  (rem (pw W M) q ≐ one) ⋏
    Fm.all (rem (pw (Syn.shift W) (var 0)) (Syn.shift q) ≐ one ⟶ dvd (Syn.shift M) (var 0))
ipra_subst primitivePeriod [dvd,rem,pw,subst_ap2]

theorem primitive_period_at (s : PTm n) (h : Γ ⊢[PRAAx] primitivePeriod q W M) :
    Γ ⊢[PRAAx] rem (pw W s) q ≐ one ⟶ dvd M s := by
  ipra_elim h.andE₂ at s using [dvd,rem,pw,subst_ap2]

theorem primitive_period_dvd (h : Γ ⊢[PRAAx] primitivePeriod q W M)
    (hit : Γ ⊢[PRAAx] rem (pw W s) q ≐ one) :
    Γ ⊢[PRAAx] dvd M s :=
  (primitive_period_at s h).impE hit

theorem primitive_period_nontrivial (h : Γ ⊢[PRAAx] primitivePeriod q W M)
    (hs : Γ ⊢[PRAAx] le one s) (small : Γ ⊢[PRAAx] lt s M) :
    Γ ⊢[PRAAx] neg (rem (pw W s) q ≐ one) :=
  .impI ((Common.not_dvd_of_lt hs small).wk.impE (primitive_period_dvd h.wk .hyp0))

theorem primitive_period_congr (eq : Γ ⊢[PRAAx] M ≐ N)
    (h : Γ ⊢[PRAAx] primitivePeriod q W M) : Γ ⊢[PRAAx] primitivePeriod q W N := by
  refine .andI ((rem_of_eq (congrAp2 powF eq.eqSymm (.eqRefl W))).eqTrans h.andE₁) ?_
  ipra_enter [hit] with [eq] using [dvd,rem,pw,subst_ap2]
  exact (congrAp2 remF (.eqRefl _) eq.eqSymm).eqTrans (h.andE₂.allOpen.wk.impE hit)

theorem primitive_period_project (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] gcd D E ≐ one) (h : Γ ⊢[PRAAx] primitivePeriod q W (D*E)) :
    Γ ⊢[PRAAx] primitivePeriod q (project W D E) D := by
  refine .andI (project_period hq h.andE₁) ?_
  ipra_enter with [hd,hc,h] using [subst_primitivePeriod,subst_project,↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2]
  exact project_detect hd hc (primitive_period_at _ h)

theorem primitive_period_projections (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] gcd D E ≐ one) (h : Γ ⊢[PRAAx] primitivePeriod q W (D*E)) :
    Γ ⊢[PRAAx] primitivePeriod q (project W D E) D ⋏ primitivePeriod q (project W E D) E :=
  .andI (primitive_period_project hq hd hc h)
    (primitive_period_project hq he (Gcd.coprime_symm hc) (primitive_period_congr (mul_comm D E) h))

#print axioms subst_primitivePeriod
#print axioms primitive_period_at
#print axioms primitive_period_dvd
#print axioms primitive_period_nontrivial
#print axioms primitive_period_congr
#print axioms primitive_period_project
#print axioms primitive_period_projections

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
