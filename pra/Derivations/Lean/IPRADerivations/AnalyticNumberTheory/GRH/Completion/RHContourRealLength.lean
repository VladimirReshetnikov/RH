import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCover

/-! The initial real window contains 2^k times the mesh denominator
many panels. One more doubling covers the missing first
interval in the Mellin panel count. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealLength

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleFamily (baseDoublings)
open BlockCoverFloor (scheduleFloor)
open ChartRecentringGuard (constantCap)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourRealClocks (largest extra)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem double (k L : PTm n) (h : Γ ⊢[PRAAx] le (succ k) L) :
    Γ ⊢[PRAAx] le (unit k) (pred (unit L)) := by
  have hu : Γ ⊢[PRAAx] le (succ (unit k)) (unit (succ k)) := by
    have hpos : Γ ⊢[PRAAx] le one (pw two k) := unit_positive k
    unfold unit
    ipra_rw [pw_succ two k]
    ipra_le! with [hpos]
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive L))
    (le_trans hu (unit_monotone h)))

def level (h : Grid) (c : PTm 1) (T P z : PTm n) :=
  baseDoublings h (scheduleFloor (constantCap c) (extra h c) T P zero z) z

theorem contained (h g : Grid) (c : PTm 1) (T P z x L : PTm n)
    (mesh : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h z)
    (hi : Γ ⊢[PRAAx] le (succ (level h c T P z)) L) :
    Γ ⊢[PRAAx] le (largest h c T P z) (panels g (unit L) x) :=
  le_congr (congrMul (.eqRefl _) mesh) (.eqRefl _) (mul_le_mul_right _ (double _ _ hi))

#print axioms contained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealLength
