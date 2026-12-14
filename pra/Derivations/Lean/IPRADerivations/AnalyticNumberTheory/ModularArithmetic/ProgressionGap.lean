import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Header
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The first two terms of a residue class

A number congruent to `a < I` below `I + (I + a)` has quotient zero or one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem first_two_residues (I a j : PTm n) (ha : Γ ⊢[PRAAx] lt a I)
    (same : Γ ⊢[PRAAx] rem j I ≐ rem a I) (low : Γ ⊢[PRAAx] lt j (I + (I + a))) :
    Γ ⊢[PRAAx] (j ≐ a) ⋎ (j ≐ I + a) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ a) ha)
  have r := same.eqTrans (Division.div_mod_of_lt pos ha).andE₂
  have row := (div_mod_at (x := j) pos).andE₁.eqTrans (congrAdd (.eqRefl _) r)
  have cmp : Γ ⊢[PRAAx] lt (I * quo j I + a) (I * two + a) :=
    lt_congr row (by ipra_ring) low
  have bound : Γ ⊢[PRAAx] lt (quo j I) two :=
    Order.lt_of_mul_lt_mul_left (le_of_add_le_add_right
      (le_congr (succ_add _ _).eqSymm (.eqRefl _) cmp))
  ipra_cases (Order.lt_succ_cases bound) as [small, unit] with [row]
  · have z := le_antisymm (Common.le_of_lt_succ small) (zero_le _)
    apply Prf.orI₁
    ipra_rw [row, z, mul_zero, zero_add]
  · apply Prf.orI₂
    ipra_rw [row, unit, Common.mul_one_right]

theorem first_two_in_class (I j : PTm n) (hi : Γ ⊢[PRAAx] le two I)
    (same : Γ ⊢[PRAAx] rem j I ≐ rem one I) (low : Γ ⊢[PRAAx] lt j (I + succ I)) :
    Γ ⊢[PRAAx] (j ≐ one) ⋎ (j ≐ succ I) := by
  have h := first_two_residues I one j hi same
    (lt_congr (.eqRefl _) (congrAdd (.eqRefl _) (succ_eq_add_one I)) low)
  ipra_cases h as [first, second]
  · exact .orI₁ first
  · exact .orI₂ (second.eqTrans (succ_eq_add_one _).eqSymm)

theorem succ_same_class (I : PTm n) (hi : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] rem (succ I) I ≐ rem one I := by
  have row : Γ ⊢[PRAAx] succ I ≐ one + I * one := by ipra_ring
  exact (congrAp2 remF row (.eqRefl _)).eqTrans
    (Division.div_mod_add_mul (Common.pos_of_one_le hi)).andE₂

#print axioms first_two_residues
#print axioms first_two_in_class
#print axioms succ_same_class

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
