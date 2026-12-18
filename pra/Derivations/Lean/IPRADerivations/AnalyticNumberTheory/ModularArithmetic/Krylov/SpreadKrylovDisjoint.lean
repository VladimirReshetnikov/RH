import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovLower

/-! The indicated entry of U X vanishes by disjoint support:
each term has zero left factor at low levels and zero right
factor at high levels. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_product (p a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rem a p ≐ zero) : Γ ⊢[PRAAx] rem (a*b) p ≐ rem zero p :=
  (rem_mul_congr (Common.pos_of_two_le hp) (h.eqTrans (rem_zero p).eqSymm) (.eqRefl (rem b p))).eqTrans
    (congrAp2 remF (zero_mul _) (.eqRefl _))

theorem disjoint (U X : PTm 3) (h : PTm 2) (p N L z x t j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t L)
    (b : Γ ⊢[PRAAx] lowerBlock U h p N L z x (succ t))
    (level : Γ ⊢[PRAAx] inst2 h (succ t) z ≐ succ t)
    (c : Γ ⊢[PRAAx] supported (colB X) h p N z t (pairT j z)) :
    Γ ⊢[PRAAx] rem (dot (rowB U) (colB X) N (pairT (succ t) x) (pairT j z)) p ≐ zero := by
  refine Prf.eqTrans ?_ ((congrAp2 remF (sum_zeroB N z) (.eqRefl p)).eqTrans (rem_zero p))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hi] with [hp,ht,b,level,c] using [subst_lowerBlock,subst_supported]
  ipra_rw [mixed_at,row_at] using [subst_inst2,subst_inst3]
  rw [SumTactics.inst2_zero]
  ipra_scope i sh Δ shifting [t,z]
  ipra_cases (lt_or_le t' (inst2 h i z')) as [high,low] with [hp,ht,hi,b,level,c]
  · exact (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
      (zero_product _ _ _ hp (beyond _ _ _ _ _ _ _ _ c hi high))
  · exact zero_product _ _ _ hp (lower_row _ _ _ _ _ _ _ _ _ b level ht hi low)

theorem fitted_top (Y : PTm 3) (b h d : PTm 2) (p N L r x : PTm n)
    (a : Γ ⊢[PRAAx] fitted Y b h d p N L r x) :
    Γ ⊢[PRAAx] topLevels h N L r x := by
  unfold topLevels
  ipra_enter [hi,high] with [a] using [subst_fitted]
  ipra_scope i sh Δ shifting [r,L]
  ipra_cases (lt_or_le L' i) as [extra,chain] with [hi,high,a]
  · have e := extra_level _ _ _ _ _ _ a.andE₂ hi extra
    exact lt_irrefl r' _ (lt_congr (.eqRefl _) e high)
  · exact .andI (fitted_level _ _ _ _ _ _ _ _ _ _ a chain) chain

#print axioms disjoint
#print axioms fitted_top

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
