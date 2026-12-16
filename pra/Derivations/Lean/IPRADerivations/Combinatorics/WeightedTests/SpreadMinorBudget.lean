import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Division
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Core.Powers

/-! Integer scale for the leading-minor estimate. The residue field
has order q between b¹⁰ and b¹¹. Reserve b^(11l) for the test space
of l-tuples and use the remaining factor of b^(6k) for the ambient
square-root bound. This avoids rounding a square root. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorBudget

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (b k : PTm n) := pw b (num 6*k)

def reserve (b k l : PTm n) := pw b (monus (num 6*k) (num 11*l))

def allowance (b k T : PTm n) := quo T (scale b k)

def admissible (b q k m r : PTm n) :=
  le (num 3) b ⋏ le m b ⋏ le (num 44*m) k ⋏ le r (k+two*m) ⋏
    le (pw b (num 10)) q ⋏ le q (pw b (num 11))

ipra_subst scale
ipra_subst reserve
ipra_subst allowance
ipra_subst admissible

theorem field (b q k m r : PTm n) (a : Γ ⊢[PRAAx] admissible b q k m r) :
    Γ ⊢[PRAAx] le one b ⋏ le two q := by
  have hb := a.andE₁
  have e : Γ ⊢[PRAAx] le b (pw b (num 10)) := le_base_pw (by ipra_le!)
  exact .andI (by ipra_le! with [hb]) (le_trans (le_trans (by ipra_le! with [hb]) e)
    a.andE₂.andE₂.andE₂.andE₂.andE₁)

theorem dimensions (b q k m r l : PTm n)
    (a : Γ ⊢[PRAAx] admissible b q k m r) (hl : Γ ⊢[PRAAx] lt l m) :
    let B := reserve b k l
    Γ ⊢[PRAAx] le one B ⋏ le (pw q r) (B*B) ⋏ le (pw q l*B) (scale b k) := by
  have hb := (field _ _ _ _ _ a).andE₁
  have hk := a.andE₂.andE₂.andE₁
  have hr := a.andE₂.andE₂.andE₂.andE₁
  have hq := a.andE₂.andE₂.andE₂.andE₂.andE₂
  let E := monus (num 6*k) (num 11*l)
  have h : Γ ⊢[PRAAx] le (num 11*l) (num 6*k) := by ipra_le! with [hk,hl]
  have fit : Γ ⊢[PRAAx] le (num 11*r) (E+E) := by
    unfold E
    ipra_le 2*sl (Common.le_add_monus (num 6*k) (num 11*l)) +
      sl hk + 22*sl (le_of_lt hl) + 11*sl hr
  refine .andI (pw_one_le hb E) (.andI ?_ ?_)
  · exact le_trans (pw_le_pw r hq)
      (le_congr (pw_pow _ _ _).eqSymm (pw_add _ _ _) (pw_le_pw_exp hb fit))
  · refine le_congr (.eqRefl _) ?_ (mul_le_mul_right (reserve b k l) (pw_le_pw l hq))
    exact (congrMul (pw_pow _ _ _) (.eqRefl _)).eqTrans
      ((pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le h).eqSymm (.eqRefl _)))

theorem charge (b q k m r l T W : PTm n)
    (a : Γ ⊢[PRAAx] admissible b q k m r) (hl : Γ ⊢[PRAAx] lt l m)
    (h : Γ ⊢[PRAAx] le (q*W) (two*T+pw q l*(reserve b k l*allowance b k T))) :
    Γ ⊢[PRAAx] le (pw b (num 10)*W) (num 3*T) := by
  have hb := (field _ _ _ _ _ a).andE₁
  have e := (dimensions _ _ _ _ _ _ a hl).andE₂.andE₂
  have hs : Γ ⊢[PRAAx] le one (scale b k) := pw_one_le hb _
  have paid := le_trans (mul_le_mul_right (allowance b k T) e)
    (Division.mul_quo_le (x := T) (Common.pos_of_one_le hs))
  refine le_trans (mul_le_mul_right W a.andE₂.andE₂.andE₂.andE₂.andE₁) (le_trans h ?_)
  ipra_le sl paid

theorem union_cost (b q k m r : PTm n) (a : Γ ⊢[PRAAx] admissible b q k m r) :
    Γ ⊢[PRAAx] le (m*num 3) (pw b (num 6)) := by
  have h : Γ ⊢[PRAAx] le (num 3) (pw b (num 5)) := le_trans a.andE₁ (le_base_pw (by ipra_le!))
  exact le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm)
    (Common.mul_le_mul a.andE₂.andE₁ h)

#print axioms charge
#print axioms union_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorBudget
