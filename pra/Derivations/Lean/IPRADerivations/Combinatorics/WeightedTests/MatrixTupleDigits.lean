import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTuple
import IPRADerivations.Foundations.BlockDigit

/-! # Flat coordinates and cancellation in a tuple of residue matrices

Reading an entry in row order gives the same digit as unpacking the
matrix and its row separately. A certified inverse acts as a left
inverse on all bounded vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_block)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d a j x y : PTm n}

theorem inverse_act (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p d a) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] act p d (inv p d a) (act p d a x) ≐ x := by
  refine (mul_act _ _ _ _ (le_trans Common.one_le_two hp)).eqSymm.eqTrans ?_
  ipra_rw [ha.andE₂.andE₂.andE₂] using [subst_act]
  exact identity_act hp hx

theorem act_injective (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] isUnit p d a)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (e : Γ ⊢[PRAAx] act p d a x ≐ act p d a y) : Γ ⊢[PRAAx] x ≐ y :=
  (inverse_act hp ha hx).eqSymm.eqTrans ((act_congr _ _ _ e).eqTrans (inverse_act hp ha hy))

namespace Tuple

theorem get_lt (d w l : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (get p d w l) (size p d) :=
  (div_mod_at (Common.pos_of_one_le (size_pos d hp))).andE₂

theorem limit_flat (p d s : PTm n) :
    Γ ⊢[PRAAx] limit p d s ≐ pw (pw p (d*d)) s :=
  congrAp2 powF (.eqRefl _) (pw_pow p d d)

theorem flat_entry (w l i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit p (digit (pw p d) (get p d w l) i) j ≐
      digit p (digit (pw p (d*d)) w l) (d*i+j) := by
  refine (digit_block _ _ hp hj).eqTrans ?_
  unfold get size
  ipra_rw [pw_pow p d d] using [subst_digit]

#print axioms inverse_act
#print axioms act_injective
#print axioms get_lt
#print axioms limit_flat
#print axioms flat_entry

end Tuple

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
