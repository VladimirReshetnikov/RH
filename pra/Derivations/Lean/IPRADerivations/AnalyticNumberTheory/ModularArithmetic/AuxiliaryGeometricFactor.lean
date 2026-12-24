import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerPrecision
import IPRADerivations.Core.PredecessorBounds

/-! # Divisors of a geometric sum

Every divisor r ≥ 2 of 1+x+⋯+x^(p−1) misses x and makes x^p
congruent to one. If r also misses p, then x itself cannot be
congruent to one. These statements require no primality assumptions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd gdF gd_succ geom_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x p r : PTm n}

private theorem geometric_expand (x : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] gd x one p ≐ one + x * gd x one (pred p) :=
  (congrAp2 gdF (Common.pos_of_one_le hp) (.eqRefl (pairT x one))).eqTrans
    ((gd_succ _ _ _).eqTrans ((congrAdd (.eqRefl _) (pw_base_one _)).eqTrans (add_comm _ _)))

theorem geometric_factor_large (hx : Γ ⊢[PRAAx] le one x) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le two (gd x one p) := by
  have inner := geometric_expand x (Common.one_le_pred hp)
  have hi := le_congr (.eqRefl one) inner.eqSymm (le_add_right _ _)
  refine le_congr ?_ (geometric_expand x (le_trans Common.one_le_two hp)).eqSymm
    (add_le_add₂ (le_refl one) (Common.one_le_mul _ _ hx hi))
  ipra_ring

theorem geometric_factor_avoids (hp : Γ ⊢[PRAAx] le one p) (hr : Γ ⊢[PRAAx] le two r)
    (dr : Γ ⊢[PRAAx] dvd r (gd x one p)) : Γ ⊢[PRAAx] neg (dvd r x) := by
  have div := dvd_congr (geometric_expand x hp) dr
  ipra_enter [hit] with [hr,div]
  exact (Common.not_dvd_one hr).impE (dvd_sub_all div (dvd_mul_all _ hit))

theorem geometric_factor_period (dr : Γ ⊢[PRAAx] dvd r (gd x one p)) :
    Γ ⊢[PRAAx] rem (pw x p) r ≐ rem one r :=
  (rem_add_of_dvd _ dr).eqSymm.eqTrans ((rem_of_eq (geom_sum x p)).eqTrans
    (rem_add_of_dvd one (dvd_congr (mul_comm _ _) (dvd_mul_all x dr))))

theorem geometric_factor_nontrivial (hp : Γ ⊢[PRAAx] le one p) (hr : Γ ⊢[PRAAx] le two r)
    (dr : Γ ⊢[PRAAx] dvd r (gd x one p)) (miss : Γ ⊢[PRAAx] neg (dvd r p)) :
    Γ ⊢[PRAAx] neg (rem x r ≐ rem one r) := by
  have ep := Common.pos_of_one_le hp
  have ds := dvd_congr (congrAp2 gdF ep (.eqRefl (pairT x one))) dr
  have eq : Γ ⊢[PRAAx] succ (pred p) * pw one (pred p) ≐ p :=
    (congrMul ep.eqSymm (pw_base_one _)).eqTrans (Common.mul_one_right _)
  ipra_enter [hit] with [hr,ds,eq,miss]
  have residue := geometric_factor_residue r x one (pred p) hr hit
  exact miss.impE (dvd_congr eq (residue.eqSymm.eqTrans ds))

#print axioms geometric_factor_large
#print axioms geometric_factor_avoids
#print axioms geometric_factor_period
#print axioms geometric_factor_nontrivial

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
