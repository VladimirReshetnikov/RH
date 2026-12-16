import IPRADerivations.Combinatorics.WeightedTests.SpreadPortionComparison

/-! # Sum pointwise bounds with a separate denominator for errors -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem portion_error {X Y Z f h : PTm 2} {N v u x y z F Q E I T : PTm n}
    (pos : Γ ⊢[PRAAx] le one E)
    (rows : Γ ⊢[PRAAx] comparison X Y Z N x y z F Q E one one one)
    (err : Γ ⊢[PRAAx] le (T*portion Z f h N z v u) (E*I)) :
    Γ ⊢[PRAAx] le (T*(Q*portion X f h N x v u))
      (T*(F*portion Y f h N y v u)+Q*(F*I)) := by
  have bound := compare_portions f h v u rows
  apply Common.mul_cancel_le pos
  ipra_le 𝔞 T*sl bound + 𝔞 F*𝔞 Q*sl err

#print axioms portion_error

end LeanProofs.IPRA.Combinatorics.WeightedTests
