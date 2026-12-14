import IPRADerivations.Algebra.FiniteSeries.MonomialShift

/-! # A finite coefficient sum supported at a single position -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Retain the initial addition of zero, so the surviving coefficient
does not need to be in reduced form. -/
theorem fold_single_slot (f : PTm 2) (q F t x i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i t)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (Syn.shift i ≐ var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] coeffSum f q F t x ≐ coeffAdd q F (coeffZero q F) (inst2 f i x) := by
  refine (fold_extend _ _ _ (succ i) _ _ hq hi ?_).eqTrans ?_
  · ipra_enter [hj,late]
    exact (h.allOpen.wk2.impE hj).impE (Common.ne_of_lt late)
  refine (coeff_sum_succ _ _ _ _ _).eqTrans (sum_congr _ _ (fold_zero _ _ _ _ _ ?_) (.eqRefl _))
  ipra_enter [hj] with [hi]
  have neq := Common.ne_of_lt hj
  exact (h.allOpen.wk.impE (lt_of_le_of_lt (le_trans (le_succ_self _) hj) hi)).impE (.impI (neq.wk.impE (.eqSymm .hyp0)))

#print axioms fold_single_slot

end LeanProofs.IPRA.Algebra.FiniteSeries
