import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinatePairing
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueDifference

/-! # Balance of distinct dual vectors over the prime field

Two readings agree exactly on the zero set of the difference.
Translate this set by the multiples of a normalized input to tile
the entire space. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open GRH.SpreadResidueKernel (coincidence coincidence_at balance)
open GRH.SpreadResidueTiling (balance_of_tiling)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q k x y : PTm n}

theorem detects_difference (k x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] detects (coincidence pairing) differenceForm (pw q k) q (columns q k x y) := by
  unfold detects
  ipra_enter [_hi] with [hq] using [subst_columns,subst_inst2]
  ipra_rw [differenceForm_at]
  unfold columns
  ipra_rw [coincidence_at,pairing_at,pairing_at] using [subst_eqb]
  exact difference_zero _ _ _ _ hq

theorem dual_ne (h : Γ ⊢[PRAAx] neg (dualCode q k y ≐ dualCode q k x)) :
    Γ ⊢[PRAAx] neg (y ≐ x) := by
  ipra_enter [e] with [h]
  apply h.impE
  ipra_rw [e] using [subst_dualCode]

theorem coordinate_balance (hp : Γ ⊢[PRAAx] prime q)
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) (hy : Γ ⊢[PRAAx] lt y (pw q k)) :
    Γ ⊢[PRAAx] balance pairing (pw q k) q (dualCode q k x) (dualCode q k y) := by
  refine balance_of_tiling pairing (translate differenceForm readQ) (undo differenceForm readQ)
    (hit differenceForm (formModulus readQ)) _ _ _ _ (columns q k x y) ?_
  ipra_enter [ne] with [hp,hx,hy]
  have hq := le_trans Common.one_le_two hp.andE₁
  refine tiling_of_shift hq (columns_modulus _ _ _ _) (detects_difference k x y hq)
    (direction_of_linear hp (columns_modulus _ _ _ _) (columns_width _ _ _ _)
      (difference_linear _ _ _ hq) (.impI ?_))
  exact (difference_ne hq hx hy (dual_ne ne)).wk.impE (difference_separates hp.andE₁.wk .hyp0)

#print axioms coordinate_balance

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
