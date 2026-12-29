import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitNewton
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticConjugates

/-! # Quadratic conjugates for discriminant −9239 -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra
export LeanProofs.IPRA.AnalyticNumberTheory.QuadraticNewton
  (positive negative subst_positive subst_negative conjugate_sum conjugate_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M H z : PTm n}

theorem conjugate_product (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] two*H ≐ M+one)
    (r : Γ ⊢[PRAAx] dvd M (z*z+num 9239)) :
    Γ ⊢[PRAAx] rem (positive H z * negative M H z) M ≐ rem (num 2310) M :=
  QuadraticNewton.conjugate_product (by ipra_ring) u h r

#print axioms conjugate_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
