import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.LiftedResidue
import IPRADerivations.Core.Chain

/-! # Multiplication along a fixed residue class

When c is one modulo N, multiplication by c preserves the lower
digit a. Its effect on the index i of a + i N is affine modulo m.
The quotient by N m accounts for the entire carry. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.LiftedResidue

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m a c : PTm n}

def position (N m c a i : PTm n) := rem (quo (a*c) N + c*i) m
ipra_subst position [rem,quo,subst_ap2]

def carry (N m c a i : PTm n) := quo ((a+i*N)*c) (N*m)
ipra_subst carry [quo,subst_ap2]

theorem lower_digit (ha : Γ ⊢[PRAAx] lt a N) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N) :
    Γ ⊢[PRAAx] rem (a*c) N ≐ a := by
  have hn := Common.pos_of_one_le (le_trans (Common.one_le_succ a) ha)
  exact ipra_chain [Division.rem_mul_congr_all (.eqRefl (rem a N)) hc,
    rem_of_eq (Common.mul_one_right a), (Division.div_mod_of_lt hn ha).andE₂]

theorem position_eq (i : PTm n) (ha : Γ ⊢[PRAAx] lt a N) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N) :
    Γ ⊢[PRAAx] rem ((a+i*N)*c) (N*m) ≐ a + position N m c a i * N :=
  ipra_chain [congrAp2 remF (.eqRefl ((a+i*N)*c)) (mul_comm N m),
    lifted a c i hm (le_trans (Common.one_le_succ a) ha),
    congrAdd (lower_digit ha hc) (.eqRefl _)]

theorem carry_eq (i : PTm n) (ha : Γ ⊢[PRAAx] lt a N) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N) :
    Γ ⊢[PRAAx] (a+i*N)*c ≐ (a + position N m c a i * N) + m*(N*carry N m c a i) := by
  have hp := Common.one_le_mul N m (le_trans (Common.one_le_succ a) ha) hm
  refine (div_mod_at (Common.pos_of_one_le hp)).andE₁.eqTrans ?_
  exact ipra_chain [add_comm _ _,congrAdd (position_eq i ha hm hc)
    ((congrMul (mul_comm N m) (.eqRefl _)).eqTrans (mul_assoc m N _))]

#print axioms lower_digit
#print axioms position_eq
#print axioms carry_eq

end LeanProofs.IPRA.AnalyticNumberTheory.LiftedResidue
