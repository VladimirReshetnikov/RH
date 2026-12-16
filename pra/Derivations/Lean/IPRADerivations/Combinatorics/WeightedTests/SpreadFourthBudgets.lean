import IPRADerivations.Combinatorics.WeightedTests.SpreadPowerComparison

/-! # Fourth-power budgets for bounded and growing labels

Small labels use a constant gain. At positive rank, use the
stronger estimate for one factor and the ordinary growth estimate
for each remaining factor. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {t j v D C : PTm n}

def budget (t j A D B e : PTm n) :=
  le (pw t (j + num 7) * pw (A * D) (num 4)) (pw (B * e) (num 4))

ipra_subst budget

theorem budget_same (e : PTm n) (ht : Γ ⊢[PRAAx] le one t) (hj : Γ ⊢[PRAAx] le j one)
    (h : Γ ⊢[PRAAx] le (v * D) C) :
    Γ ⊢[PRAAx] budget t j (e * v) D (t * t * C) e := by
  have exp : Γ ⊢[PRAAx] le (j + num 7) (num 8) := by ipra_le! with [hj]
  have base := le_congr (mul_assoc e v D).eqSymm (.eqRefl _) (mul_le_mul_left e h)
  exact le_congr (.eqRefl _) (by ipra_pow_eq)
    (Common.mul_le_mul (pw_le_pw_exp ht exp) (pw_le_pw (num 4) base))

theorem budget_low (ht : Γ ⊢[PRAAx] le one t) (hj : Γ ⊢[PRAAx] j ≐ zero)
    (h : Γ ⊢[PRAAx] le (pw t (num 4) * D) C) :
    Γ ⊢[PRAAx] budget t j t D C one := by
  have exp : Γ ⊢[PRAAx] le (j + num 7) (num 12) := by ipra_le! with [hj]
  refine le_trans (mul_le_mul_right (pw (t * D) (num 4)) (pw_le_pw_exp ht exp)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (num 4) h)

#print axioms budget_same
#print axioms budget_low

variable {i R L b M m : PTm n}

/-- Spend one growth factor to compare the two moment bounds. -/
theorem budget_growing (ht : Γ ⊢[PRAAx] le one t) (hi : Γ ⊢[PRAAx] le one i)
    (hj : Γ ⊢[PRAAx] le j (i + one)) (hr : Γ ⊢[PRAAx] le (t * R) L)
    (h : Γ ⊢[PRAAx] le (pw t (num 4) * R * D) (L * C)) :
    Γ ⊢[PRAAx] budget t j t (pw R i * D) C (pw L i) := by
  have step := Common.pos_of_one_le hi
  have exp : Γ ⊢[PRAAx] le (j + num 7) (num 4 * pred i + num 12) := by
    ipra_le! with [hj,step]
  have base := Common.mul_le_mul (pw_le_pw (pred i) hr) h
  refine le_trans (mul_le_mul_right (pw (t * (pw R i * D)) (num 4)) (pw_le_pw_exp ht exp)) ?_
  exact le_congr (by ipra_pow_eq with [step]) (by ipra_pow_eq with [step]) (pw_le_pw (num 4) base)

#print axioms budget_growing

/-- The sixth-power ratio pays for both the scale and the factor two. -/
theorem budget_ratio (hb : Γ ⊢[PRAAx] le two b) (hM : Γ ⊢[PRAAx] le (b * b) M)
    (hr : Γ ⊢[PRAAx] le (pw (pw b (num 6)) m * D) (pw M m * C))
    (hi : Γ ⊢[PRAAx] le one i) (hj : Γ ⊢[PRAAx] le j (i + one)) :
    Γ ⊢[PRAAx] budget (pw b m) j (pw b m) (pw (pw two m) i * D) C (pw (pw M m) i) := by
  have pos := le_trans Common.one_le_two hb
  refine budget_growing (pw_one_le pos m) hi hj ?_ ?_
  · have step := le_trans (mul_le_mul_left b hb) hM
    exact le_congr (pw_mul_bases _ _ _) (.eqRefl _) (pw_le_pw m step)
  · have step : Γ ⊢[PRAAx] le two (b * b) := by ipra_le! with [hb,pos]
    refine le_trans (mul_le_mul_right D ?_) hr
    exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
      (pw_le_pw m (mul_le_mul_left (pw b (num 4)) step))

#print axioms budget_ratio

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
