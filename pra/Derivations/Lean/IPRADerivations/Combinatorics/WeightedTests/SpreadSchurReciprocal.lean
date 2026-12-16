import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurCutPair

/-! # Exact reciprocal weights by clearing a ratio in both directions

Use u/v on the first side and v/u on the other. Clear both by
u v, so the three integral weights are u v, u² and v². This identity
also covers zero weights without requiring division. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {N x : PTm n}

namespace CutPair

def reciprocal (a l r u v : PTm 2) : CutPair := ⟨a,l,r,u*v,u*u,v*v⟩

theorem cancellation (a l r u v : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] (reciprocal a l r u v).ratios N x one one := by
  unfold ratios
  ipra_enter [_hi] using [subst_inst2]
  simp only [reciprocal,LeanProofs.IPRA.Probability.Expectation.inst2_mul']
  ipra_rw [Common.pw_two]
  ipra_le!

#print axioms cancellation

end CutPair
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
