import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityFixed

/-! Pass from the finite named Plücker rectangle to the fixed gauged Jacobi product with one common scalar and a clock-independent error numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBridge

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono
  distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast product_distance
  addF addData add_fast)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (point_at_later crossEquivalent cross_trans cross_symm cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalReciprocal (bounded_product_one)
open TerminalVacuumJacobiChartOverlap (jF jData)
open TerminalVacuumJacobiPointName (point_name)
open TerminalVacuumJacobiScheduled (tail)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaParityGauged (scalarF scalar scalar_name)
open TerminalVacuumJacobiSigmaParityQuotient (normalized rawWindow)
open TerminalVacuumJacobiSigmaParityPaidTable (native inner later finitePair reserve)
open TerminalVacuumJacobiSigmaParityRectangle (rectangleF)
open TerminalVacuumJacobiSigmaParityStability (cost)
local notation "originInv" => TerminalVacuumJacobiSigmaParityQuotient.reciprocal
open TerminalVacuumJacobiNormalizedCofinal (inverseCap)
open TerminalVacuumJacobiSigmaParityFixed (fixedF fixed fixed_name price windows square square_bound)
open TerminalVacuumJacobiSigmaParitySampling (floorIndex)
open TerminalVacuumJacobiSigmaParityRadius (margin)
open TerminalVacuumJacobiSigmaParityPayment (times)
open TerminalVacuumJacobiSigmaParityPrecision (stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def depth (B d m : PTm n) (b s : ZT n) :=
  stage (two*B) (succ m) (b+s) (b-s)+tail d (unit m)
def precision (B d T m : PTm n) (a b r s : ZT n) :=
  reserve B d T m a b r s+
    floorIndex (two*B) d T m (halfAddress B (a+r)) (b+s) (halfAddress B (a-r)) (b-s)
def errorCost (B d : PTm n) (a b r s : ZT n) :=
  price B d a b r s+(inverseCap d*inverseCap d)*(U scalarF (scalar B b s)*one+one)

theorem window_error (B d T m j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (size : Γ ⊢[PRAAx] le (depth B d m b s) T)
    (late : Γ ⊢[PRAAx] le (precision B d T m a b r s) j) :
    Γ ⊢[PRAAx] distanceBounded (windows B d T m (inner T j) a b r s)
      (native B d T (inner T j) a b r s) one (unit m) := by
  let N := two*B
  let M := margin N (b+s) (b-s)
  have big : Γ ⊢[PRAAx] le (num 20+M+succ m) T := le_trans (le_add_right _ _) size
  have base := le_trans (le_add_right (num 20+M) (succ m)) big
  have hT := le_trans (le_add_right (num 20) M) base
  have fit : Γ ⊢[PRAAx] lt M T := le_trans (by ipra_le!) base
  have rate := times (Γ := Γ) N d T m (inner T j)
  exact TerminalVacuumJacobiSigmaParitySampling.accuracy N d _ _ _ (inner T j) T m
    (halfAddress B (a+r)) (b+s) (halfAddress B (a-r)) (b-s)
    (Common.one_le_mul _ _ Common.one_le_two hB) hd rate.andE₁ rate.andE₂.andE₁ rate.andE₂.andE₂.andE₁
    hT rate.andE₂.andE₂.andE₂ fit (le_trans (le_add_left _ _) big)
    (le_trans (le_add_left _ _) (le_trans late (later _ _)))

theorem comparison (B d T m j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (size : Γ ⊢[PRAAx] le (depth B d m b s) T)
    (late : Γ ⊢[PRAAx] le (precision B d T m a b r s) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 fixedF m (fixed B d a b r s))
      (qmul (square B d T m (inner T j)) (ap2 rectangleF j (finitePair B d T a b r s)))
      (errorCost B d a b r s) (unit m) := by
  have ht : Γ ⊢[PRAAx] le (tail d (unit m)) T := le_trans (le_add_left _ _) size
  have hj : Γ ⊢[PRAAx] le (reserve B d T m a b r s) j := le_trans (le_add_right _ _) late
  have hm : Γ ⊢[PRAAx] le m (inner T j) := le_trans (le_add_left _ _) (le_trans hj (later _ _))
  have start := TerminalVacuumJacobiSigmaParityFixed.approximate B d T m (inner T j) a b r s hB hd ht hm
  have u := unit_positive (Γ := Γ) m
  have middle := distance_mul_left_one u (sample_bound scalarF _ (inner T j) (scalar_name B b s hB))
    (window_error B d T m j a b r s hB hd size late)
  have last := TerminalVacuumJacobiSigmaParityPaidTable.paid B d T m j a b r s hB hd hj
  exact distance_triangle_same _ _ _ _ _ _ u start (distance_mul_left_one u
    (square_bound B d T m (inner T j) hd ht) (distance_triangle_same _ _ _ _ _ _ u middle last))

#print axioms window_error
#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityBridge
