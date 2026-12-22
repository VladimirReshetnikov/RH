import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowBudget
import IPRADerivations.Foundations.PowerTactics

/-! # Replacing an extra power of the upper cutoff by a power of two

Compare two positive integer products that differ by at most a factor
`Y^(4φmY)`. If `Y ≤ 9^(a⁴)` and `φ ≤ a⁶` then increasing the exponent
of two from `mY a^105` to `mY a^106` covers that factor for `a ≥ 4`. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def classAllowance (m Y a : PTm n) := m*Y*pw a (num 105)

theorem extra_exponent (Y a m φ : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 4) a) (hφ : Γ ⊢[PRAAx] le φ (pw a (num 6))) :
    Γ ⊢[PRAAx] le (num 4*pw a (num 4)*(num 4*φ*m*Y) + classAllowance m Y a)
      (allowance m Y a) := by
  have h1 : Γ ⊢[PRAAx] le one a := by ipra_le sl ha+3
  have h16 : Γ ⊢[PRAAx] le (num 16) (pw a two) :=
    le_congr (pw_numeral 4 2) (.eqRefl _) (pw_le_pw two ha)
  have low : Γ ⊢[PRAAx] le (pw a (num 4)*(num 16*φ)) (pw a (num 12)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq)
      (mul_le_mul_left _ (Common.mul_le_mul h16 hφ))
  have room := le_trans low (pw_le_pw_exp h1
    (by ipra_le 93 : Γ ⊢[PRAAx] le (num 12) (num 105)))
  refine le_congr (.eqRefl _) (congrMul (.eqRefl (m*Y)) (pw_succ a (num 105)).eqSymm) ?_
  ipra_le [classAllowance] 𝔞 (m*Y)*sl room + 𝔞 (m*Y*pw a (num 105))*(sl ha+2)

theorem extra_power (Y a m φ : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 4) a) (hφ : Γ ⊢[PRAAx] le φ (pw a (num 6)))
    (hy : Γ ⊢[PRAAx] le Y (pw (num 9) (pw a (num 4)))) :
    Γ ⊢[PRAAx] le (pw Y (num 4*φ*m*Y)*pw two (classAllowance m Y a))
      (pw two (allowance m Y a)) := by
  have nine : Γ ⊢[PRAAx] le (num 9) (pw two (num 4)) :=
    le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm (by ipra_le 7)
  have dyadic := le_trans hy (le_congr (.eqRefl _) (pw_pow two (num 4) (pw a (num 4)))
    (pw_le_pw _ nine))
  have cost := le_congr (.eqRefl _) (pw_pow two _ _) (pw_le_pw (num 4*φ*m*Y) dyadic)
  exact le_trans (le_congr (.eqRefl _) (pw_add _ _ _).eqSymm
    (mul_le_mul_right (pw two (classAllowance m Y a)) cost))
    (pw_le_pw_exp Common.one_le_two (extra_exponent Y a m φ ha hφ))

/-- This implication only needs the upper comparison between the products. -/
theorem remove_extra (Y a m φ P Q A B : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 4) a) (hφ : Γ ⊢[PRAAx] le φ (pw a (num 6)))
    (hy : Γ ⊢[PRAAx] le Y (pw (num 9) (pw a (num 4))))
    (cost : Γ ⊢[PRAAx] le Q (P*pw Y (num 4*φ*m*Y)))
    (bound : Γ ⊢[PRAAx] le B (Q*A*pw two (classAllowance m Y a))) :
    Γ ⊢[PRAAx] le B (P*A*pw two (allowance m Y a)) := by
  have saved := extra_power Y a m φ ha hφ hy
  ipra_le sl bound + 𝔞 (A*pw two (classAllowance m Y a))*sl cost + 𝔞 (P*A)*sl saved

#print axioms extra_exponent
#print axioms extra_power
#print axioms remove_extra

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
