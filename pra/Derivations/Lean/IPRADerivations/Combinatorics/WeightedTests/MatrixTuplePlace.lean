import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleEnumeration
import IPRADerivations.Core.BlockSum

/-! # Reading one matrix from the one-place tuple enumeration -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {q d a i : PTm n}

theorem get_single (h : Γ ⊢[PRAAx] lt a (size q d)) :
    Γ ⊢[PRAAx] get q d a zero ≐ a := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ a) h)
  have e := (BlockSum.qr_block (Γ := Γ) (i := a) (Common.pos_of_one_le (le_refl one))
    (le_refl one)).andE₁
  have b := (BlockSum.qr_block (i := zero) pos h).andE₂
  ipra_rw [add_zero,Common.mul_one_right] at e
  ipra_rw [zero_mul,zero_add] at b
  unfold get digit
  ipra_rw [pw_zero,e,b]

theorem single_valid (h : Γ ⊢[PRAAx] isUnit q d a) :
    Γ ⊢[PRAAx] valid q d one a := by
  refine .andI (lt_congr (.eqRefl _) (Common.pw_one _).eqSymm h.andE₁) ?_
  ipra_enter [hi] with [h] using [subst_isUnit,subst_get]
  ipra_scope j sh Δ shifting [a]
  have eq : Δ ⊢[PRAAx] j ≐ zero := le_antisymm (by ipra_le! with [hi]) (zero_le _)
  ipra_rw [eq,get_single h.andE₁] using [subst_isUnit,subst_get]
  exact h

theorem single_unit (h : Γ ⊢[PRAAx] lt i (total q d one)) :
    Γ ⊢[PRAAx] isUnit q d (code q d one i) := by
  have ok := code_valid h
  have bound := lt_congr (.eqRefl _) (Common.pw_one _) ok.andE₁
  have unit := get_unit ok (show Γ ⊢[PRAAx] lt zero one from le_refl one)
  ipra_rw [get_single bound] at unit using [subst_isUnit]
  exact unit

#print axioms single_valid
#print axioms single_unit

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
