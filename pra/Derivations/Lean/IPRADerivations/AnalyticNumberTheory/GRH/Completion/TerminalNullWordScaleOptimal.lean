import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleBalanceChoice

/-! The ceiling and floor shifts minimize the net exponent among all pairs that cover the same degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDescentClockArithmetic (ceiling ceiling_least)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shift_bound (D a d u v : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (a + D*v) (d + D*u)) :
    Γ ⊢[PRAAx] le (ceiling (monus a d) D + v) (quo (monus d a) D + u) := by
  have pos := Common.pos_of_one_le hD
  ipra_cases (le_total a d) as [below,above] with [room,hD,pos]
  · have low := ceiling_least (monus a d) D zero hD
      (le_congr below.eqSymm (mul_zero D).eqSymm (le_refl _))
    refine le_trans (le_congr (.eqRefl _) (zero_add v) (add_le_add_right v low)) ?_
    refine le_congr (.eqRefl _) (Division.div_mod_add_mul pos).andE₁
      (Division.le_quo_of_mul_le pos ?_)
    ipra_le sl room with -natEq (eq_add_of_le below)
  · have high := ceiling_least (monus a d + D*v) D u hD
      (by ipra_le sl room with natEq (eq_add_of_le above))
    refine le_trans ?_ (le_add_left u _)
    refine le_congr ?_ (.eqRefl _) high
    unfold ceiling
    exact (congrAp2 quoF (by ipra_ring) (.eqRefl _)).eqTrans
      (Division.div_mod_add_mul pos).andE₁

theorem scale_optimal (p W D d m u v : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] scaleRoom p W D d m u v) :
    Γ ⊢[PRAAx] le (scaleDebit p D d m + v) (scaleCredit p D d m + u) := by
  refine shift_bound D ((p+one)*m) d u v hD (Common.mul_cancel_le hW ?_)
  unfold scaleRoom at room
  exact le_congr (by ipra_ring) (by ipra_ring) room

#print axioms scale_optimal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
