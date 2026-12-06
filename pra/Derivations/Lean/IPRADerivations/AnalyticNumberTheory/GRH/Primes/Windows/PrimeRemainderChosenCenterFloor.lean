import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenMeshChart

/-! The stored center used by the chosen chart lies beyond the fixed
precision-zero center floor. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChosenCenterFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedExponentTables (count)
open PrimeRemainderCenterClock (comparisonClock)
open PrimeRemainderChosenMeshChart (centerClock)
open PrimeRemainderCorrectedNamedChart (nameClock nameCost)
open PrimeRemainderPrincipalCenterCofinality (pairStage meshError)
open PrimeRemainderPrincipalLogDerivative (meshExponent valuePrecision derivativeStage quotientClock quotientCost)
open PrincipalRawWeightDefect (defectCost)
open PrincipalTaylorStageAgreement (queryStage pairCost)
open PrincipalWeightRatioError (ratioCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem length_mono {A B : PTm n} (h : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le (binaryLength A) (binaryLength B) := by
  have pay := le_trans h (binary_length_correct B).andE₁
  refine .orE (lt_or_le (binaryLength B) (binaryLength A)) ?_ .hyp0
  exact .botE _ ((binary_length_minimal A (binaryLength B) .hyp0).impE pay.wk)

private theorem pair_cost_mono (q J R B C : PTm n) (h : Γ ⊢[PRAAx] le B C) :
    Γ ⊢[PRAAx] le (pairCost q J R B) (pairCost q J R C) := by
  have ratio : Γ ⊢[PRAAx] le (ratioCost B) (ratioCost C) :=
    add_le_add_right (num 10)
      (add_le_add₂ (mul_le_mul_left (num 100) (le_mul_mono h h)) (mul_le_mul_left (num 9) h))
  have defect : Γ ⊢[PRAAx] le (defectCost B) (defectCost C) :=
    add_le_add_right one (mul_le_mul_left (num 3) ratio)
  let W := PrincipalRegularizedCofinalTail.widthFactor q (num 32)
  let H := QuarticTaylorCoefficientProgram.anchor J
  let U := monus H one+H
  have regular := add_le_add_left (U*(two*(q*two)*(num 3+W*(num 9*R+two)))) (mul_le_mul_left W defect)
  have residual := add_le_add_left (U*(q*num 6)) (mul_le_mul_left q defect)
  exact mul_le_mul_left two (add_le_add_right _ (add_le_add₂ (mul_le_mul_left (num 3) regular) residual))

private theorem query_mono (q J s t a b : PTm n)
    (hs : Γ ⊢[PRAAx] le s t) (ha : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (queryStage q J s a zero zero) (queryStage q J t b zero zero) := by
  let R : PTm n := zero+zero
  let A := a+R
  let B := b+R
  have hB : Γ ⊢[PRAAx] le A B := add_le_add_right R ha
  have stage := add_le_add₂ hs (length_mono (pair_cost_mono q J R A B hB))
  have coordinate := add_le_add_left R (mul_le_mul_left (num 10) hB)
  exact Order.succ_le_succ
    (unit_monotone (add_le_add_left _ (add_le_add_right (num 1024) (add_le_add₂ stage coordinate))))

private theorem comparison_mono (q J s t : PTm n) (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (comparisonClock s q J) (comparisonClock t q J) := by
  let u := s+binaryLength (quotientCost q J)
  let v := t+binaryLength (quotientCost q J)
  have huv : Γ ⊢[PRAAx] le u v := add_le_add_right _ hst
  have hMesh : Γ ⊢[PRAAx] le (meshExponent u q J) (meshExponent v q J) :=
    add_le_add_right (binaryLength (meshError q J+meshError q J)) (Order.succ_le_succ huv)
  have hVal : Γ ⊢[PRAAx] le (valuePrecision u q J) (valuePrecision v q J) :=
    add_le_add_right (num 3) (add_le_add₂ hMesh huv)
  have hUnit := unit_monotone hMesh
  have deriv : Γ ⊢[PRAAx] le (derivativeStage u q J) (derivativeStage v q J) :=
    add_le_add₂ (query_mono q J _ _ _ _ hVal hUnit)
      (query_mono q J _ _ _ _ hVal (Order.succ_le_succ hUnit))
  exact add_le_add₂ hst
    (add_le_add₂ deriv (query_mono q J u v one one huv (le_refl one)))

/-- The chosen center is already late enough for the stage-independent
cap obtained from the original reference observation. -/
theorem center_floor_le_chosen (q J a Q K : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock zero q J) (centerClock q J a Q K) := by
  let A := pw a (num 3)
  let C := succ (count q)
  let E := A*(one+one)
  have hA := pw_one_le ha (num 3)
  have hOneTwo : Γ ⊢[PRAAx] le two (one+one) :=
    le_congr (.eqRefl _) (succ_eq_add_one one) (le_refl two)
  have hE : Γ ⊢[PRAAx] le two E :=
    le_trans hOneTwo (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (one+one) hA))
  have nameLower : Γ ⊢[PRAAx] le (two*C) (nameCost q a) :=
    le_congr (mul_comm C two) (.eqRefl _)
      (mul_le_mul_left C (le_trans hE (le_add_right E E)))
  have clockLower : Γ ⊢[PRAAx] le (two*C) (nameCost q a*pw Q (succ K)) :=
    le_trans nameLower
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (pw_one_le hQ (succ K))))
  exact comparison_mono q J (zero+binaryLength (two*C)) (nameClock q a Q K)
    (le_congr (zero_add _).eqSymm (.eqRefl _) (length_mono clockLower))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChosenCenterFloor
