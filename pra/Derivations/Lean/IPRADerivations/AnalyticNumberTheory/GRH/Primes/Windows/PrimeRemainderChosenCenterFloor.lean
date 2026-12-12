import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenMeshChart

/-! The stored center used by the chosen chart lies beyond the fixed
precision-zero center floor. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChosenCenterFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedExponentTables (count)
open PrimeRemainderCenterClock (comparisonClock)
open PrimeRemainderChosenMeshChart (centerClock)
open PrimeRemainderCorrectedNamedChart (nameClock nameCost)
open PrimeRemainderPrincipalLogDerivative (meshExponent valuePrecision quotientCost)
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
  have defect : Γ ⊢[PRAAx] le (defectCost B) (defectCost C) := by
    ipra_le! with [h, le_mul_mono h h] using [defectCost, ratioCost]
  let W := PrincipalRegularizedCofinalTail.widthFactor q (num 32)
  let U := monus (QuarticTaylorCoefficientProgram.anchor J) one+QuarticTaylorCoefficientProgram.anchor J
  have regular := add_le_add_left (U*(two*(q*two)*(num 3+W*(num 9*R+two)))) (mul_le_mul_left W defect)
  have residual := add_le_add_left (U*(q*num 6)) (mul_le_mul_left q defect)
  exact mul_le_mul_left two (add_le_add_right _ (add_le_add₂ (mul_le_mul_left (num 3) regular) residual))

private theorem query_mono (q J s t a b : PTm n)
    (hs : Γ ⊢[PRAAx] le s t) (ha : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (queryStage q J s a zero zero) (queryStage q J t b zero zero) :=
  Order.succ_le_succ (unit_monotone (by
    have hp := length_mono (pair_cost_mono q J (zero+zero) (a+(zero+zero)) (b+(zero+zero)) (by ipra_le! with [ha]))
    ipra_le! with [hs, ha, hp] using [RetainedLocalComparisonSchedule.scale]))

private theorem comparison_mono (q J s t : PTm n) (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (comparisonClock s q J) (comparisonClock t q J) := by
  let u := s+binaryLength (quotientCost q J)
  let v := t+binaryLength (quotientCost q J)
  have huv : Γ ⊢[PRAAx] le u v := by ipra_le! with [hst] using [u, v]
  have hMesh : Γ ⊢[PRAAx] le (meshExponent u q J) (meshExponent v q J) := by
    ipra_le! with [huv] using [meshExponent]
  have hVal : Γ ⊢[PRAAx] le (valuePrecision u q J) (valuePrecision v q J) := by
    ipra_le! with [hMesh, huv] using [valuePrecision]
  have hUnit := unit_monotone hMesh
  exact add_le_add₂ hst (add_le_add₂ (add_le_add₂ (query_mono q J _ _ _ _ hVal hUnit)
    (query_mono q J _ _ _ _ hVal (Order.succ_le_succ hUnit))) (query_mono q J u v one one huv (le_refl one)))

/-- The chosen center is already late enough for the stage-independent
cap obtained from the original reference observation. -/
theorem center_floor_le_chosen (q J a Q K : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock zero q J) (centerClock q J a Q K) := by
  have clockLower : Γ ⊢[PRAAx] le (two*succ (count q)) (nameCost q a*pw Q (succ K)) := by
    have hA : Γ ⊢[PRAAx] le one (pw a (num 3)) := by ipra_pos with [ha]
    have hP : Γ ⊢[PRAAx] le one (pw Q (succ K)) := by ipra_pos with [hQ]
    have h1 : Γ ⊢[PRAAx] le (two*succ (count q)) (nameCost q a) := by ipra_le! with [hA] using [nameCost]
    ipra_le! with [h1, hP]
  exact comparison_mono q J (zero+binaryLength (two*succ (count q))) (nameClock q a Q K)
    (by ipra_le! with [length_mono clockLower] using [nameClock])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChosenCenterFloor
