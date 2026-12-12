import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeshCorrectedChart

/-! Coarse and fine mesh lower bounds paying the original chart radii
and the principal collar uniformly at the retained physical vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshRadius

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderFineMeshCorrectedChart (radiusFloors)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderOriginalGermJet (principalThreshold retainedThreshold)
open PrimeRemainderPhysicalLocalTail (fineThreshold)
open PrimeRemainderPoleDerivativeChart (principalPairCap retainedPairCap)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A single lower bound on a³ pays the original coarse-radius tests
and half of the principal collar at every fine vertex. -/
def coarseFloor (q d J g : PTm n) : PTm n :=
  two*(g*(collarScale q J+(principalThreshold q J+(retainedThreshold q J+retainedThreshold (q*d) J))))

/-- The coarse floor alone pays the three center-radius tests. -/
theorem chart_center_floors (q d J a g : PTm n)
    (paid : Γ ⊢[PRAAx] le (coarseFloor q d J g) (pw a (num 3))) :
    Γ ⊢[PRAAx] le (two*(g*principalThreshold q J)) (pw a (num 3)) ⋏
      le (two*(g*retainedThreshold q J)) (pw a (num 3)) ⋏
      le (two*(g*retainedThreshold (q*d) J)) (pw a (num 3)) :=
  .andI (by ipra_le! with [paid] using [coarseFloor])
    (.andI (by ipra_le! with [paid] using [coarseFloor])
      (by ipra_le! with [paid] using [coarseFloor]))

private def principalFine (q J : PTm n) : PTm n :=
  fineThreshold (principalPairCap q J) (num 8*q) (num 16)

private def retainedFine (q J : PTm n) : PTm n :=
  fineThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)

/-- A single lower bound on S pays the full fine-radius tests and
the remaining principal collar at every index up to T. -/
def fineFloor (q d J T : PTm n) : PTm n :=
  T*(two*collarScale q J+(principalFine q J+(retainedFine q J+retainedFine (q*d) J)))

theorem radius_floors_at_mesh (q d J a g S T j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] le j T)
    (hA : Γ ⊢[PRAAx] le (coarseFloor q d J g) (pw a (num 3)))
    (hS : Γ ⊢[PRAAx] le (fineFloor q d J T) S) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    Γ ⊢[PRAAx] le (b+m) (num 3*b) ⋏
      le (collarScale q J*m) b ⋏ radiusFloors q d J a g S T := by
  intro b m
  let A := pw a (num 3)
  let C := collarScale q J
  have hC : Γ ⊢[PRAAx] le one C := by ipra_pos [hq] using [C, collarScale, poleDenominator]
  have gA : Γ ⊢[PRAAx] le g A := by ipra_le! with [hA, mul_le_mul_left g hC] using [coarseFloor, A]
  have tS : Γ ⊢[PRAAx] le T S := by ipra_le! with [hS, mul_le_mul_left T hC] using [fineFloor]
  have h3 : Γ ⊢[PRAAx] le (b+m) (num 3*b) := by
    ipra_le! with [mul_le_mul_right S gA, mul_le_mul_right A (le_trans hj tS)]
      using [b, m, meshBase, meshIncrement, A]
  have hNear : Γ ⊢[PRAAx] le (C*m) b := Common.mul_cancel_le Common.one_le_two
    (by ipra_le! with [mul_le_mul_right S hA, mul_le_mul_right A (mul_le_mul_right (two*C) hj),
      mul_le_mul_right A hS] using [b, m, meshBase, meshIncrement, A, C, coarseFloor, fineFloor])
  have center := chart_center_floors q d J a g hA
  dsimp only [fineFloor, principalFine, retainedFine] at hS
  exact .andI h3 (.andI hNear (.andI center.andE₁ (.andI center.andE₂.andE₁ (.andI center.andE₂.andE₂
    (.andI (by ipra_le! with [hS]) (.andI (by ipra_le! with [hS]) (by ipra_le! with [hS])))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshRadius
