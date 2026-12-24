import IPRADerivations.Core.CommonLemmas

/-! # Carries between consecutive multiples

The quotient increases by the carry from adding A to the previous
remainder. For A below the modulus this carry is zero or one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {M A j : PTm n}

def stepBit (M A j : PTm n) := quo (rem (A*j) M + A) M
ipra_subst stepBit [quo,rem,subst_ap2]

private theorem next_multiple (M A j : PTm n) :
    Γ ⊢[PRAAx] A * succ j ≐ rem (A*j) M + A + M * quo (A*j) M := by
  ipra_lc natEq (div_mod_eq (Γ := Γ) (A*j) M)

theorem quotient_step (A j : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] quo (A * succ j) M ≐ quo (A*j) M + stepBit M A j :=
  (congrAp2 quoF (next_multiple M A j) (.eqRefl M)).eqTrans
    ((Division.div_mod_add_mul (x := rem (A*j) M + A) (k := quo (A*j) M)
      (Common.pos_of_one_le hm)).andE₁.eqTrans (add_comm _ _))

theorem remainder_step (M A j : PTm n) :
    Γ ⊢[PRAAx] rem (A * succ j) M ≐ rem (rem (A*j) M + A) M :=
  (rem_of_eq (next_multiple M A j)).eqTrans (Division.rem_add_mul _ _ _)

theorem step_bit_zero (small : Γ ⊢[PRAAx] lt (rem (A*j) M + A) M) :
    Γ ⊢[PRAAx] stepBit M A j ≐ zero :=
  (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (Common.one_le_succ _) small)) small).andE₁

theorem step_bit_one (ha : Γ ⊢[PRAAx] lt A M) (large : Γ ⊢[PRAAx] le M (rem (A*j) M + A)) :
    Γ ⊢[PRAAx] stepBit M A j ≐ one := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ A) ha)
  have bound := (div_mod_at (x := A*j) pos).andE₂
  have small : Γ ⊢[PRAAx] lt (rem (A*j) M + A) (M * succ one) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add bound (le_of_lt ha))
  exact le_antisymm (Common.le_of_lt_succ (Division.quo_lt_of_lt_mul pos small))
    (Division.le_quo_of_mul_le pos (le_congr (Common.mul_one_right M).eqSymm (.eqRefl _) large))

theorem step_bit_of_exact (ha : Γ ⊢[PRAAx] lt A M) (pos : Γ ⊢[PRAAx] le one A)
    (hit : Γ ⊢[PRAAx] rem (A * succ j) M ≐ zero) :
    Γ ⊢[PRAAx] stepBit M A j ≐ one :=
  step_bit_one ha (dvd_le_of_pos ((remainder_step M A j).eqSymm.eqTrans hit)
    (Common.pos_of_one_le (le_trans pos (le_add_left A _))))

#print axioms subst_stepBit
#print axioms quotient_step
#print axioms remainder_step
#print axioms step_bit_zero
#print axioms step_bit_one
#print axioms step_bit_of_exact

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
