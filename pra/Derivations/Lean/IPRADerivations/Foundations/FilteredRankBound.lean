import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.BinderTactics

/-! # Filtering a finite interval cannot increase its size

Every retained input contributes one and every discarded input
contributes zero. This estimate is independent of the test program. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open BoundedReflection (inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rank_cap (A : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le (rank A N x) N := by
  refine le_congr (.eqRefl _) (Common.mul_one_right N) (sum_le_uniform_bound _ ?_)
  ipra_enter [_hi]
  rw [inst2_sgB]
  exact Common.sg_le_one _

#print axioms rank_cap

end LeanProofs.IPRA.Foundations.FilteredEnumeration
