import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenClock
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameMain

/-! # The actual frame and pair counts cover the cutoff normalization -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (lifts unipotent wide)
open SpreadLinkConditions (tests)
open SpreadLinkFilling (bessel)
open SpreadNeighborRankWeights.Program (factorials numerator payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b q r k f ρ N w u H P Q B d C : PTm n}

theorem allowance (B d : PTm n)
    (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (size : Γ ⊢[PRAAx] le (k+(two*ρ+one)) b)
    (hc : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le (divisor P Q b w H u k f ρ*(bessel q r k f ρ B*d))
      (pw N (k*f)*amount B d C N P Q b k f ρ*decay b k f) := by
  have hn := le_trans Common.one_le_two arith.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have pos := Common.one_le_mul _ _ (pw_one_le hn (k*f))
    (Common.one_le_mul _ _ (pw_one_le (pw_one_le hn k) f)
      (Common.one_le_mul _ _ hc (payment k f ρ)))
  unfold bessel amount frameCost
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (B*d) (Common.mul_le_mul (clock arith size) pos))

#print axioms allowance

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
