import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Translation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.FrobeniusProduct

/-! The inverse of 1 − a witnesses separation from the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def separationInverse (p d H a : PTm n) := back p d H (minus p d one a)
ipra_subst separationInverse [subst_back,subst_minus]

theorem separation_inverse {p d H a : PTm n}
    (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (ne : Γ ⊢[PRAAx] neg (a ≐ one)) :
    Γ ⊢[PRAAx] member p d (separationInverse p d H a) ⋏
      separationInverse p d H a ≐ plus p d one (mul p d H a (separationInverse p d H a)) := by
  have lo := (identity h).andE₁
  have diff := minus_mem h lo ha.andE₁ (.impI (ne.wk.impE (.eqSymm .hyp0)))
  have inv := back_mem h diff
  have step := distribute h (separationInverse p d H a) (minus p d one a) a
  ipra_rw [restore h lo a] at step using [subst_mul]
  refine .andI inv ((right_one h inv.andE₁).eqSymm.eqTrans (step.eqTrans ?_))
  exact congr_plus _ _ (back_mul h diff) (comm h _ _)

#print axioms subst_separationInverse
#print axioms separation_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
