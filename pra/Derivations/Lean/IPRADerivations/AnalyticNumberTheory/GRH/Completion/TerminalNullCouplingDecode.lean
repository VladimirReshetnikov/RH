import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDenseSeries

/-! Decode a flattened site, row and coefficient label. An in-range index already forces both divisors to be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def indexSite (b W u : PTm n) := quo (quo u W) b
def indexRow (b W u : PTm n) := rem (quo u W) b
def indexLabel (W u : PTm n) := rem u W

ipra_subst indexSite [quo,subst_ap2]
ipra_subst indexRow [quo,rem,subst_ap2]
ipra_subst indexLabel [rem,subst_ap2]

private theorem split_pair (N W u : PTm n) (h : Γ ⊢[PRAAx] lt u (N*W)) :
    Γ ⊢[PRAAx] lt (quo u W) N ⋏ lt (rem u W) W ⋏ quo u W*W + rem u W ≐ u := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right
    (le_trans (Common.one_le_succ _) h))
  have a := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) h)
  have d := div_mod_at (x := u) pos
  exact .andI a (.andI d.andE₂ ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans d.andE₁.eqSymm))

theorem address_split (Q b W u : PTm n) (h : Γ ⊢[PRAAx] lt u ((Q*b)*W)) :
    Γ ⊢[PRAAx] lt (indexSite b W u) Q ⋏ lt (indexRow b W u) b ⋏ lt (indexLabel W u) W ⋏
      (indexSite b W u*b + indexRow b W u)*W + indexLabel W u ≐ u := by
  have a := split_pair _ _ _ h
  have c := split_pair _ _ _ a.andE₁
  refine .andI c.andE₁ (.andI c.andE₂.andE₁ (.andI a.andE₂.andE₁ ?_))
  exact (congrAdd (congrMul c.andE₂.andE₂ (.eqRefl _)) (.eqRefl _)).eqTrans a.andE₂.andE₂

theorem address_at (b W s r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j W) :
    let u := (s*b+r)*W+j
    Γ ⊢[PRAAx] indexSite b W u ≐ s ⋏ indexRow b W u ≐ r ⋏ indexLabel W u ≐ j := by
  have a := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj))
    (congrAdd (mul_comm (s*b+r) W) (.eqRefl j)) hj
  have c := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hr))
    (a.andE₁.eqTrans (congrAdd (mul_comm s b) (.eqRefl r))) hr
  exact .andI c.andE₁ (.andI c.andE₂ a.andE₂)

#print axioms address_split
#print axioms address_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
