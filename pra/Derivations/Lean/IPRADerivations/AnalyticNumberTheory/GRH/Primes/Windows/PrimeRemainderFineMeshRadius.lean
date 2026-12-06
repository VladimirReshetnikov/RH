import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeshCorrectedChart

/-! Coarse and fine mesh lower bounds paying the original chart radii
and the principal collar uniformly at the retained physical vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshRadius

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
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
      le (two*(g*retainedThreshold (q*d) J)) (pw a (num 3)) := by
  let C := collarScale q J
  let P := principalThreshold q J
  let B := retainedThreshold q J
  let W := retainedThreshold (q*d) J
  have coarseP : Γ ⊢[PRAAx] le P (C+(P+(B+W))) := le_trans (le_add_right P (B+W)) (le_add_left _ C)
  have coarseB : Γ ⊢[PRAAx] le B (C+(P+(B+W))) := le_trans (le_add_right B W) (le_trans (le_add_left _ P) (le_add_left _ C))
  have coarseW : Γ ⊢[PRAAx] le W (C+(P+(B+W))) := le_trans (le_add_left W B) (le_trans (le_add_left _ P) (le_add_left _ C))
  exact .andI (le_trans (mul_le_mul_left two (mul_le_mul_left g coarseP)) paid)
    (.andI (le_trans (mul_le_mul_left two (mul_le_mul_left g coarseB)) paid)
      (le_trans (mul_le_mul_left two (mul_le_mul_left g coarseW)) paid))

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
  let X := principalFine q J
  let Y := retainedFine q J
  let Z := retainedFine (q*d) J
  have hC : Γ ⊢[PRAAx] le one C :=
    positive_product (poleDenominator q) _ (positive_product _ _ (Common.one_le_succ (num 7)) hq) (Common.one_le_succ _)
  have hTwoC := positive_product (Γ := Γ) two C Common.one_le_two hC
  have aC : Γ ⊢[PRAAx] le (two*(g*C)) A :=
    le_trans (mul_le_mul_left two (mul_le_mul_left g (le_add_right C _))) hA
  have sC : Γ ⊢[PRAAx] le (T*(two*C)) S :=
    le_trans (mul_le_mul_left T (le_add_right (two*C) _)) hS
  have gA : Γ ⊢[PRAAx] le g A :=
    le_trans (le_congr (Common.mul_one_right g) (by ipra_ring)
      (mul_le_mul_left g hTwoC)) aC
  have tS : Γ ⊢[PRAAx] le T S :=
    le_trans (le_congr (Common.mul_one_right T) (.eqRefl _)
      (mul_le_mul_left T hTwoC)) sC
  have boundM : Γ ⊢[PRAAx] le m (two*b) :=
    le_congr (.eqRefl _) (by dsimp only [b,meshBase,A]; ipra_ring)
      (add_le_add₂ (mul_le_mul_right S gA) (mul_le_mul_right A (le_trans hj tS)))
  have h3 : Γ ⊢[PRAAx] le (b+m) (num 3*b) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left b boundM)
  have jC : Γ ⊢[PRAAx] le (j*(two*C)) S := le_trans (mul_le_mul_right (two*C) hj) sC
  have doubled : Γ ⊢[PRAAx] le (two*(C*m)) (two*b) :=
    le_congr (by dsimp only [m,meshIncrement,A]; ipra_ring)
      (by dsimp only [b,meshBase,A]; ipra_ring)
      (add_le_add₂ (mul_le_mul_right S aC) (mul_le_mul_right A jC))
  have hNear := Common.mul_cancel_le Common.one_le_two doubled
  have center := chart_center_floors q d J a g hA
  have fineX : Γ ⊢[PRAAx] le X (two*C+(X+(Y+Z))) := le_trans (le_add_right X (Y+Z)) (le_add_left _ (two*C))
  have fineY : Γ ⊢[PRAAx] le Y (two*C+(X+(Y+Z))) := le_trans (le_add_right Y Z) (le_trans (le_add_left _ X) (le_add_left _ (two*C)))
  have fineZ : Γ ⊢[PRAAx] le Z (two*C+(X+(Y+Z))) := le_trans (le_add_left Z Y) (le_trans (le_add_left _ X) (le_add_left _ (two*C)))
  exact .andI h3 (.andI hNear (.andI
    center.andE₁ (.andI center.andE₂.andE₁ (.andI center.andE₂.andE₂ (.andI
    (le_trans (mul_le_mul_left T fineX) hS) (.andI
    (le_trans (mul_le_mul_left T fineY) hS)
    (le_trans (mul_le_mul_left T fineZ) hS)))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshRadius
