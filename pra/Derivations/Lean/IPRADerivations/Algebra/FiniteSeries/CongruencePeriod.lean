import IPRADerivations.Algebra.FiniteSeries.CongruenceSupport
import IPRADerivations.Algebra.FiniteSeries.CongruencePart

/-! # Transport degree filters along provable equality of periods -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_part_period (q F N a A : PTm n) {I J : PTm n} (e : Γ ⊢[PRAAx] I ≐ J) :
    Γ ⊢[PRAAx] congruencePart q F N I a A ≐ congruencePart q F N J a A := by
  ipra_rw [e] using [subst_congruencePart]

theorem congruence_support_period (q F N a A : PTm n) {I J : PTm n} (e : Γ ⊢[PRAAx] I ≐ J)
    (h : Γ ⊢[PRAAx] congruenceSupport q F N I a A) :
    Γ ⊢[PRAAx] congruenceSupport q F N J a A := by
  ipra_rw [e] at h using [subst_congruenceSupport]
  exact h

#print axioms congruence_part_period
#print axioms congruence_support_period

end LeanProofs.IPRA.Algebra.FiniteSeries
