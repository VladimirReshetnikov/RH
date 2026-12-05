import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportMobiusFloor

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRightStripScan

open RetainedReportMobiusFloor (right_minimum)

open_ipra
open LeanProofs.IPRA.Analysis
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open PrincipalTaylorPrescribedBudget (prescribedStage majorantBits)
open GeneratedExponentTables (count)
open GaussianRationalLowerBounds (lower norm_positive lower_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianEuclideanDistanceName (fraction)
open CountedDiskMercatorLogStep (normNum normDen norm_den_positive)
open RetainedReportVertexLogFloor (selectedValue observation)
open RetainedReportVertexMinimum (minimumAt)
open GeneratedVertexNormSamples (samples)
open GaussianRationalMetric (squaredTolerance)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open RightGridVertexMargin (activeVertexContext liftGrid)
open OneSidedReportScaleTerms (reportJT reportLT)
open RationalArgmin (rationalLE)
open CountedDiskDyadicLog (scaled logTwo)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Remaining portion of the original verifier after removing the strip
whose stored values are independently close to one. -/
def leftMinimum (q J L : PTm n) : Fm PTm n :=
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  .all (.all (lt (var 1) (liftGrid (succ (num 4*S))) ⟶
    lt (var 0) (liftGrid (succ (two*H*S))) ⟶ le (liftGrid (firstT q L H D)) (var 1) ⟶
    lt (two*var 1) (num 3*liftGrid S) ⟶
      minimumAt (liftGrid q) (liftGrid J) (liftGrid D) (liftGrid S) (liftGrid H) (var 1) (var 0)))


theorem gridMinimum_of_left (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hl : Γ ⊢[PRAAx] leftMinimum q J L) :
    let H := J+num 8
    Γ ⊢[PRAAx] RetainedReportVertexMinimum.gridMinimum q J L H (resolutionT q L H) := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let Δ := activeVertexContext q L H D Γ
  let up := @RightGridVertexMargin.liftGrid n
  have hS : Γ ⊢[PRAAx] le one S :=
    PrincipalRightGridFormula.denominator_positive _ _ _ _ hq hL (unit_positive _)
  refine .allI (.allI (.impI (.impI (.impI ?_))))
  unfold leftMinimum at hl
  have first : Δ ⊢[PRAAx] le (up (firstT q L H D)) (var 1) := Prf.hyp0
  have left : Δ ⊢[PRAAx] lt (two*var 1) (num 3*up S) ⟶ minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0) := (((hl.allOpen.allOpen.wk.wk.wk.impE hyp2).impE Prf.hyp1).impE first)
  refine .orE (lt_or_le (two*var 1) (num 3*up S)) (left.wk.impE Prf.hyp0) ?_
  let Θ := le (num 3*up S) (two*var 1) :: Δ
  have hcol : up (succ (num 4*S)) = succ (num 4*up S) := by
    simp only [up,Syn.shift,PTm.subst_mul,PTm.subst_num,PTm.subst_succ]
  have hrow : up (succ (two*H*S)) = succ (two*up H*up S) := by
    simp only [up,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
  have columnGuard : Θ ⊢[PRAAx] lt (var 1) (up (succ (num 4*S))) := hyp2.wk
  have rowGuard : Θ ⊢[PRAAx] lt (var 0) (up (succ (two*H*S))) := Prf.hyp1.wk
  rw [hcol] at columnGuard
  rw [hrow] at rowGuard
  have col := Order.le_of_lt_succ columnGuard
  have exchange : Θ ⊢[PRAAx] two*up H*up S ≐ two*(up S*up H) := by ipra_ring
  have row := le_congr (.eqRefl _) exchange (Order.le_of_lt_succ rowGuard)
  have hH : up H = up J+num 8 := by simp only [up,H,Syn.shift,PTm.subst_add,PTm.subst_num]
  have hD : up D = resolutionT (up q) (up L) (up J+num 8) := by
    simp only [up,D,H,Syn.shift,PTm.subst_add,PTm.subst_num,PrincipalTaylorPrescribedAcceptance.subst_resolutionT]
  change Θ ⊢[PRAAx] minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)
  rw [hD,hH]
  rw [hH] at row
  exact right_minimum _ _ _ _ _ _ (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk
    (Order.shift_one_le (Order.shift_one_le hL)).wk.wk.wk.wk
    (Order.shift_one_le (Order.shift_one_le hS)).wk.wk.wk.wk Prf.hyp0 col row


/-- At every positive original modulus the nonprincipal scan only requires
the remaining active vertices at real coordinate strictly below 3/2. -/
theorem reportOrdinalsAccepted_of_left (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] leftMinimum q (reportJT q y) (reportLT N)) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  RetainedReportVertexMinimum.reportOrdinalsAccepted_of_minimum _ _ _
    (gridMinimum_of_left _ _ _ hq (QuarticTaylorBudgets.strictBinaryLength_positive _) h)

theorem reportOrdinalsAccepted_of_left_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (let N := var 0
       let y := var 1
       let q := var 2
       le one q ⟶ leftMinimum q (reportJT q y) (reportLT N) ⟶
         RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q) :=
  closeUniv 3 (.impI (.impI (reportOrdinalsAccepted_of_left _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRightStripScan
