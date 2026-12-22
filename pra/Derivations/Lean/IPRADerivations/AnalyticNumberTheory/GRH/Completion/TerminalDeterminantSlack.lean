import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DeterminantTenScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceSchedule

/-! # Extra tolerance in the determinant volume comparison

One additional loss unit per retained dimension still gives the
ten-unit price. Two give the eleven-unit price. The same finite-place
balance works throughout this interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

namespace DeterminantTenScalar

open TerminalSignedComparison (original_rank_budget)
open TerminalLongFormBudget (rankFactor heightBudget completion_budget)
open TerminalJoinRows (shortPos shortNeg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A short exponent enlarged by at most `k` loss units per retained
dimension costs at most `k+9` units in the scalar estimate.
The long row costs `7.02 v U` including the index and both level charges.
Rank and rounding therefore give `(7.02 · 1.1 + 1.1) r U = 8.822 r U`
before the extra allowance. -/
theorem scalar_at_shifted_halves
    (N level levelNumerator r v H U T W gp gm idx eu el δ : PTm n) (k : ℕ)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hN : Γ ⊢[PRAAx] le one N) (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (rank : Γ ⊢[PRAAx] le (rankFactor N level*v) ((rankFactor N level+one)*r))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*U))
    (levelPay : Γ ⊢[PRAAx] le (num 100*levelNumerator) U)
    (indexPay : Γ ⊢[PRAAx] le idx (num 3*v*U))
    (extra : Γ ⊢[PRAAx] le δ (num k*r*U))
    (height : Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H U
      (shortPos r H U W gp eu + δ) (shortNeg r T gm) gp gm idx el) :
    Γ ⊢[PRAAx] le T (W+num (k+9)*U) := by
  have complete := completion_budget N level levelNumerator r v hrv rank
  have ratio := original_rank_budget r v N level hrv hN hLevel rank
  unfold heightBudget shortPos shortNeg at height
  apply Common.mul_cancel_le (Common.one_le_mul (num 500) r (Common.one_le_succ (num 499)) hr)
  ipra_le 500 * (sl height + sl complete + 𝔞 H * sl hrv + 2 * sl indexPay + sl extra) +
    10 * 𝔞 v * sl levelPay + 50 * sl reserve + 351 * 𝔞 U * sl ratio + 89 * 𝔞 (r*U)
    using push_cast; ring

#print axioms scalar_at_shifted_halves

end DeterminantTenScalar

namespace TerminalPlaceSchedule

open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalCompletionNormHeight (completionHeightDifference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The difference between the target and the observed exponent can
only increase when the target grows by at least as much as the exponent. -/
theorem balance_of_height_le
    (T C S D M L N b ℓ r v H U vp vm gp gm idx δ : PTm n) (a z : ZT n)
    (h : Γ ⊢[PRAAx] balance T C S D M L a
      (completionHeightDifference N b ℓ r v H U vp vm gp gm idx))
    (allow : Γ ⊢[PRAAx] zle z (a + ZT.ofNat δ)) :
    Γ ⊢[PRAAx] balance T C S D M L z
      (completionHeightDifference N b ℓ r v H U (vp+δ) vm gp gm idx) := by
  unfold balance at h ⊢
  ipra_zle [completionHeightDifference] zsl h + 𝔞 (S*fact L) * zsl allow

/-- Increasing both exponents by the same amount preserves the balance. -/
theorem balance_add_height
    (T C S D M L N b ℓ r v H U vp vm gp gm idx δ : PTm n) (a : ZT n)
    (h : Γ ⊢[PRAAx] balance T C S D M L a
      (completionHeightDifference N b ℓ r v H U vp vm gp gm idx)) :
    Γ ⊢[PRAAx] balance T C S D M L (a + ZT.ofNat δ)
      (completionHeightDifference N b ℓ r v H U (vp+δ) vm gp gm idx) :=
  balance_of_height_le T C S D M L N b ℓ r v H U vp vm gp gm idx δ a _ h (IntOrder.zle_refl _)

#print axioms balance_of_height_le
#print axioms balance_add_height

end TerminalPlaceSchedule

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
