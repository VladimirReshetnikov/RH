import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenWeight

/-! Compute a degree by upward division. This agrees with
any exact degree formula, and the lower bound on the
returned number does not require divisibility. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rounded (G D : PTm n) := quo (G+pred D) D
ipra_subst rounded

theorem rounded_mul (G D : PTm n) (h : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le G (D*rounded G D) := by
  have e := Common.pos_of_one_le h
  have u := Division.lt_mul_succ_quo (x := G+pred D) e
  ipra_rw [mul_succ] at u
  unfold rounded
  ipra_le! with [u,e]

theorem rounded_exact (G D t : PTm n) (h : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] G ≐ D*t) : Γ ⊢[PRAAx] rounded G D ≐ t := by
  have a := Common.pos_of_one_le h
  apply le_antisymm
  · refine Order.le_of_lt_succ (Division.quo_lt_of_lt_mul a ?_)
    ipra_rw [mul_succ,e]
    ipra_le! with [a]
  · exact Common.mul_cancel_le h (le_congr e (.eqRefl _) (rounded_mul G D h))

theorem rounded_bound (G U F C : PTm n) (hu : Γ ⊢[PRAAx] le one U)
    (hc : Γ ⊢[PRAAx] le one C ⋏ le C F) :
    Γ ⊢[PRAAx] le G (rounded G (U*C)*U*F) := by
  have h := rounded_mul G (U*C) (Common.one_le_mul _ _ hu hc.andE₁)
  ipra_le sl h + 𝔞 (rounded G (U*C))*𝔞 U*sl hc.andE₂

#print axioms rounded_mul
#print axioms rounded_exact
#print axioms rounded_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
