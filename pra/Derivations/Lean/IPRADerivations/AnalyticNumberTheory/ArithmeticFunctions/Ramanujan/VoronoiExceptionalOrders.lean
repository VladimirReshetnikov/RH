import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderIncrements

/-! # Exceptional indices of the order difference

When either endpoint is a multiple of the modulus, the two carry
indicators agree at every unit. No restriction on the weights is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open SignedUnitPermutation (unit_dot_zero params subst_params)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M t u j : PTm n}

private theorem at_exception (hm : Γ ⊢[PRAAx] le two M)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one) (uu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (hit : Γ ⊢[PRAAx] dvd M j ⋎ dvd M (succ j)) :
    Γ ⊢[PRAAx] ZT.eq (stepRows.val u (params M j t)) (ZT.ofNat zero) := by
  have r := unit_argument hm ut uu
  apply ZT.derive
  rw [ZT.toZ_eq (step_at _ _ _ _)]
  exact ZT.toZ_eq (.orE hit (skip_initial r.andE₁.wk r.andE₂.wk .hyp0)
    (skip_final r.andE₁.wk r.andE₂.wk .hyp0))

theorem increment_zero (x : ZB) (w : PTm n) (hm : Γ ⊢[PRAAx] le two M)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one) (hit : Γ ⊢[PRAAx] dvd M j ⋎ dvd M (succ j)) :
    Γ ⊢[PRAAx] ZT.eq (increment x t M j w) (ZT.ofNat zero) := by
  refine unit_dot_zero stepRows x M (params M j t) w ?_
  ipra_enter [_hu,uu] with [hm,ut,hit] using [↓Gcd.subst_gcd,subst_params,dvd,rem,subst_ap2]
  exact at_exception hm ut uu hit

#print axioms increment_zero

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
