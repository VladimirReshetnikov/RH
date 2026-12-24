import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueCarryStep

/-! # The indicator of a quotient step without a carry

For A below M the two indicators sum to one. A multiple of M starts
a step without a carry. If A is positive, a step ending at a multiple
of M always has a carry. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {M A j : PTm n}

def lowBit (M A j : PTm n) := monus one (stepBit M A j)
ipra_subst lowBit [subst_stepBit]

theorem low_bit_of_lt (small : Γ ⊢[PRAAx] lt (rem (A*j) M + A) M) :
    Γ ⊢[PRAAx] lowBit M A j ≐ one :=
  (congrMonus (.eqRefl one) (step_bit_zero small)).eqTrans (monus_zero one)

theorem low_bit_of_le (ha : Γ ⊢[PRAAx] lt A M) (large : Γ ⊢[PRAAx] le M (rem (A*j) M + A)) :
    Γ ⊢[PRAAx] lowBit M A j ≐ zero :=
  (congrMonus (.eqRefl one) (step_bit_one ha large)).eqTrans (monus_self one)

theorem low_bit_complement (j : PTm n) (ha : Γ ⊢[PRAAx] lt A M) :
    Γ ⊢[PRAAx] stepBit M A j + lowBit M A j ≐ one := by
  refine .orE (lt_or_le (rem (A*j) M + A) M) ?_ ?_
  · exact (congrAdd (step_bit_zero .hyp0) (low_bit_of_lt .hyp0)).eqTrans (zero_add one)
  · exact (congrAdd (step_bit_one ha.wk .hyp0) (low_bit_of_le ha.wk .hyp0)).eqTrans (add_zero one)

theorem low_bit_of_dvd (ha : Γ ⊢[PRAAx] lt A M) (hit : Γ ⊢[PRAAx] dvd M j) :
    Γ ⊢[PRAAx] lowBit M A j ≐ one := by
  have reset := dvd_congr (mul_comm j A) (dvd_mul_all A hit)
  have sum := (congrAdd reset (.eqRefl A)).eqTrans (zero_add A)
  exact low_bit_of_lt (lt_congr sum.eqSymm (.eqRefl M) ha)

theorem low_bit_of_dvd_succ (ha : Γ ⊢[PRAAx] lt A M) (pos : Γ ⊢[PRAAx] le one A)
    (hit : Γ ⊢[PRAAx] dvd M (succ j)) :
    Γ ⊢[PRAAx] lowBit M A j ≐ zero := by
  have carry := step_bit_of_exact ha pos (dvd_congr (mul_comm (succ j) A) (dvd_mul_all A hit))
  exact (congrMonus (.eqRefl one) carry).eqTrans (monus_self one)

#print axioms subst_lowBit
#print axioms low_bit_of_lt
#print axioms low_bit_of_le
#print axioms low_bit_complement
#print axioms low_bit_of_dvd
#print axioms low_bit_of_dvd_succ

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
