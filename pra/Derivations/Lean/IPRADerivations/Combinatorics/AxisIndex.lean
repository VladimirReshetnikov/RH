import IPRADerivations.Core.Division
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.SubstCommand

/-! # Varying the middle coordinate of a flattened array

An array of shape A × N × b consists of length-N lines indexed by
the outer coordinates a and j. The bound on a flat index suffices to
justify both divisions, even when the dimensions may be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.AxisIndex

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flat (N b a i j : PTm n) := (a*N+i)*b+j
def outer (N b k : PTm n) := quo (quo k b) N
def middle (N b k : PTm n) := rem (quo k b) N

ipra_subst flat
ipra_subst outer [quo,subst_ap2]
ipra_subst middle [quo,rem,subst_ap2]

theorem flat_lt (A N b a i j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a A) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] lt (flat N b a i j) (A*N*b) :=
  Order.mul_add_lt_mul (Order.mul_add_lt_mul ha hi) hj

theorem split_pair (L m k : PTm n) (hk : Γ ⊢[PRAAx] lt k (L*m)) :
    Γ ⊢[PRAAx] lt (quo k m) L ⋏ lt (rem k m) m ⋏ (quo k m*m + rem k m ≐ k) := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ k) hk))
  have hq := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl k) (mul_comm L m) hk)
  ipra_rcases div_mod_at (x := k) pos as ⟨eqn,hr⟩
  exact .andI hq (.andI hr ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans eqn.eqSymm))

theorem split (A N b k : PTm n) (hk : Γ ⊢[PRAAx] lt k (A*N*b)) :
    Γ ⊢[PRAAx] lt (outer N b k) A ⋏ lt (middle N b k) N ⋏ lt (rem k b) b ⋏
      (flat N b (outer N b k) (middle N b k) (rem k b) ≐ k) := by
  ipra_rcases split_pair (A*N) b k hk as ⟨hq,hj,eqn⟩
  ipra_rcases split_pair A N (quo k b) hq as ⟨ha,hi,inner⟩
  exact .andI ha (.andI hi (.andI hj
    ((congrAdd (congrMul inner (.eqRefl b)) (.eqRefl _)).eqTrans eqn)))

theorem read (N b a i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] (outer N b (flat N b a i j) ≐ a) ⋏ (middle N b (flat N b a i j) ≐ i) ⋏
      (rem (flat N b a i j) b ≐ j) := by
  have first := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj))
    (congrAdd (mul_comm (a*N+i) b) (.eqRefl j)) hj
  have second := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi))
    (first.andE₁.eqTrans (congrAdd (mul_comm a N) (.eqRefl i))) hi
  exact .andI second.andE₁ (.andI second.andE₂ first.andE₂)

#print axioms flat_lt
#print axioms split_pair
#print axioms split
#print axioms read

end LeanProofs.IPRA.Combinatorics.AxisIndex
