import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitLinear

/-! Reducing a word of degree at most d at a monic relation
of degree d preserves its value. The quotient in the division
is a single digit, so only linearity over constants is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x u v w k L : PTm n}

theorem limit (d : PTm n) : Γ ⊢[PRAAx] le (succ d) (width d) := by ipra_le! using [width]

theorem reduce (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hw : Γ ⊢[PRAAx] lt w (pw p d)) (root : Γ ⊢[PRAAx] horner p d H w x d ≐ zero)
    (hu : Γ ⊢[PRAAx] lt u (pw p (succ d))) :
    Γ ⊢[PRAAx] read p d H x (rmod p (width d) d w u) ≐ scan p d H x u (succ d) (succ d) := by
  have hp := pos h
  have low := lt_of_lt_of_le hu (pw_le_pw_exp hp (limit d))
  have a := rmod_lt (base h) hw (fits d) _ low
  have b := qmod_small (base h) hw (fits d) (v := one) (by ipra_le! using [width])
    (lt_congr (.eqRefl _) (congrAp2 powF (succ_eq_add_one d) (.eqRefl _)) hu)
  have c := lt_congr (.eqRefl _) (pw_one_eq p) b
  have s := scale h hx c (fullWord p d w) (limit d) (le_refl _)
  ipra_rw [monic h x hw (le_refl d),root,right_zero h] at s using [subst_scan,subst_mul]
  have t := add h x (rmod p (width d) d w u)
    (scaled p d (qmod p (width d) d w u) (fullWord p d w)) (limit d) (le_refl _)
  have split : Γ ⊢[PRAAx] plus p d (rmod p (width d) d w u)
      (scaled p d (qmod p (width d) d w u) (fullWord p d w)) ≐ u :=
    msplit (base h) hw (fits d) u low
  ipra_rw [split,s,pad h x a,plus_zero h (scan_lt h _ _ _ _)] at t using [subst_scan,subst_plus]
  exact t.eqSymm

#print axioms reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
