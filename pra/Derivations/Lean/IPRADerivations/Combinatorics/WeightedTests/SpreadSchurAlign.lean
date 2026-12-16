import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurPullback
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurSlices
import IPRADerivations.Combinatorics.WeightedTests.SpreadFiberFamily

/-! # Compare an integral with a scaled row after reindexing its support -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B T : PTm 2} {L K x y t i c : PTm n}

theorem align
    (h : Γ ⊢[PRAAx] pullback A (scaled B) T L K x (pairT c (pairT i y)) t) :
    Γ ⊢[PRAAx] le (ap2 (sumF A) L x) (inst2 (oB (nodes B)) i (pairT K y)*c) := by
  refine le_congr (.eqRefl _) ?_ (pullback_sum h)
  ipra_rw [node_row]
  ipra_sum_lin on K [hj]
  ipra_rw [scaled_at]
  exact mul_comm _ _

#print axioms align

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
