import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexBasis

/-! Verify the auxiliary rows of a computed block change for each
leading size at once, including the empty auxiliary range. -/

set_option autoImplicit false
set_option maxHeartbeats 225000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients)
open TerminalIndexSplit (borders pivot corner zerosBefore subst_tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem corner_at (A k d X l i z : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (low : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] corner (basis A k d X l) i d (coefficients X (succ d)) z := by
  unfold corner
  apply Prf.andI
  · unfold zerosBefore
    ipra_enter [hj] with [hi,low] using [subst_basis,subst_tableAt]
    have b := lt_of_lt_of_le hj (le_succ_self _)
    exact (read_basis _ _ _ _ _ _ (le_refl _) b).eqTrans
      ((TerminalCrossPolynomial.congr (below _ _ _ _ _ _ _ hi low hj)).eqTrans
        (TerminalCrossPolynomial.empty _ _))
  · exact (read_basis _ _ _ _ _ _ (le_refl _) (le_refl _)).eqTrans
      (TerminalCrossPolynomial.congr (diagonal A k d X l i hi low))

private theorem pivot_at (A k d X l i : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (low : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] pivot (basis A k d X l) i d (coefficients X (succ d)) := by
  unfold pivot
  ipra_enter with [hi,low] using [subst_basis,subst_coefficients]
  exact corner_at _ _ _ _ _ _ _ hi low

theorem auxiliary_rows (A k d X l : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] borders (basis A k d X l) k d (coefficients X (succ d)) (monus l k) := by
  unfold borders
  ipra_enter [hj] with [hk] using [subst_basis,subst_coefficients]
  ipra_scope j sh Δ shifting [k,l]
  have hi : Δ ⊢[PRAAx] lt (k'+j) l' :=
    le_congr (add_succ k' j) (eq_add_of_le hk).eqSymm (add_le_add_left k' hj)
  exact pivot_at _ _ _ _ _ _ hi (le_add_right _ _)

#print axioms auxiliary_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
