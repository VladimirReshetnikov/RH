import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportLinearRateFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalPoleOrdinateFloor

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRightStripScan

open RetainedReportLinearRateFloor (rate subst_rate right_minimum)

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
open PrincipalPoleOrdinateFloor (height)
open RationalArgmin (rationalLE)
open CountedDiskDyadicLog (scaled logTwo)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The remaining columns to the right of real coordinate one, in
the original integer coordinates of the verifier. -/
def excess (q J L : PTm n) := denominatorT q L (J+num 8) (unit (num 550))

private theorem mesh_product (q L H X Y : PTm n) :
    Γ ⊢[PRAAx] denominatorT q L H (X*Y) ≐ X*denominatorT q L H Y := by
  let A := num 262144*q*pw (H+num 14) two
  let B := num 16*L
  change Γ ⊢[PRAAx] num 8*(X*Y)*A*B ≐ X*(num 8*Y*A*B)
  ipra_ring

/-- The original integer denominator is exactly R times the width
of the residual grid collar; no rounding of grid columns occurs. -/
theorem denominator_factor (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) :
    let H := J+num 8
    Γ ⊢[PRAAx] denominatorT q L H (resolutionT q L H) ≐ rate q J L*excess q J L := by
  let H := J+num 8
  let E := precisionExponentT q L H
  let e := RetainedReportRateFloor.rate q J L
  have budget := (RetainedReportRateFloor.rate_paid q J L hq hL).andE₂
  have exponent : Γ ⊢[PRAAx] succ E ≐ e+num 550 :=
    (congrSucc budget.eqSymm).eqTrans (by ipra_ring)
  have scale : Γ ⊢[PRAAx] resolutionT q L H ≐ rate q J L*unit (num 550) :=
    (congrAp2 powF exponent (.eqRefl _)).eqTrans (pw_add two e (num 550))
  have replace : Γ ⊢[PRAAx] denominatorT q L H (resolutionT q L H) ≐
      denominatorT q L H (rate q J L*unit (num 550)) := by
    ipra_congr (denominatorT (var 0) (var 1) (var 2) (var 3) : PTm 4) with
      [.eqRefl q,.eqRefl L,.eqRefl H,scale] using [PrincipalRightGridFormula.subst_denominatorT]
  exact replace.eqTrans (mesh_product q L H (rate q J L) (unit (num 550)))

/-- The gap between one and the original Möbius strip fits in any
horizontal collar whose inverse width is at most the original rate. -/
theorem right_collar_width (q J L i W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (width : Γ ⊢[PRAAx] le W (rate q J L)) :
    let H := J+num 8
    let S := denominatorT q L H (resolutionT q L H)
    (Γ ⊢[PRAAx] le S i) → (Γ ⊢[PRAAx] lt i (S+excess q J L)) →
    (Γ ⊢[PRAAx] le (W*height i S) S) := by
  intro H S hi ht
  have read : Γ ⊢[PRAAx] height i S ≐ monus i S :=
    (congrAdd (.eqRefl _) hi).eqTrans (add_zero _)
  have gap : Γ ⊢[PRAAx] le (height i S) (excess q J L) :=
    le_congr read.eqSymm (.eqRefl _) (Order.monus_le_of_le_add (le_of_lt ht))
  exact le_congr (.eqRefl _) (denominator_factor q J L hq hL).eqSymm
    (Common.mul_le_mul width gap)

private theorem right_guard (i S R P : PTm n) (h : Γ ⊢[PRAAx] S ≐ R*P) (hi : Γ ⊢[PRAAx] le (S+P) i) :
    Γ ⊢[PRAAx] le (succ R*S) (R*i) :=
  le_congr (((mul_add R S P).eqTrans (congrAdd (.eqRefl _) h.eqSymm)).eqTrans (succ_mul R S).eqSymm)
    (.eqRefl _) (mul_le_mul_left R hi)

/-- Remaining portion of the original verifier after removing the strip
where the independently sampled Möbius inverse bounds the stored norm. -/
def leftMinimum (q J L : PTm n) : Fm PTm n :=
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let P := excess q J L
  .all (.all (lt (var 1) (liftGrid (succ (num 4*S))) ⟶
    lt (var 0) (liftGrid (succ (two*H*S))) ⟶ le (liftGrid (firstT q L H D)) (var 1) ⟶
    lt (var 1) (liftGrid S+liftGrid P) ⟶
      minimumAt (liftGrid q) (liftGrid J) (liftGrid D) (liftGrid S) (liftGrid H) (var 1) (var 0)))


/-- The original active vertices strictly left of real part one. -/
def strictLeftMinimum (q J L : PTm n) : Fm PTm n :=
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  .all (.all (lt (var 1) (liftGrid (succ (num 4*S))) ⟶
    lt (var 0) (liftGrid (succ (two*H*S))) ⟶ le (liftGrid (firstT q L H D)) (var 1) ⟶
    lt (var 1) (liftGrid S) ⟶
      minimumAt (liftGrid q) (liftGrid J) (liftGrid D) (liftGrid S) (liftGrid H) (var 1) (var 0)))

/-- A proof on the remaining right-hand columns and the strict-left scan
suffice for the original residual up to the existing Möbius strip. -/
theorem leftMinimum_of_strict_left (q J L : PTm n)
    (h : Γ ⊢[PRAAx] strictLeftMinimum q J L)
    (right :
      let H := J+num 8
      let D := resolutionT q L H
      let S := denominatorT q L H D
      let up := @liftGrid n
      let Δ := lt (var 1) (up S+up (excess q J L)) :: activeVertexContext q L H D Γ
      Δ ⊢[PRAAx] le (up S) (var 1) ⟶
        minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)) :
    Γ ⊢[PRAAx] leftMinimum q J L := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  let Δ := lt (var 1) (up S+up (excess q J L)) :: activeVertexContext q L H D Γ
  refine .allI (.allI (.impI (.impI (.impI (.impI ?_)))))
  unfold strictLeftMinimum at h
  have col : Δ ⊢[PRAAx] lt (var 1) (up (succ (num 4*S))) := hyp2.wk
  have row : Δ ⊢[PRAAx] lt (var 0) (up (succ (two*H*S))) := Prf.hyp1.wk
  have first : Δ ⊢[PRAAx] le (up (firstT q L H D)) (var 1) := Prf.hyp0.wk
  have left := ((h.allOpen.allOpen.wk.wk.wk.wk.impE col).impE row).impE first
  exact (lt_or_le (var 1) (up S)).orE (left.wk.impE Prf.hyp0) (right.wk.impE Prf.hyp0)

theorem gridMinimum_of_left (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hl : Γ ⊢[PRAAx] leftMinimum q J L) :
    let H := J+num 8
    Γ ⊢[PRAAx] RetainedReportVertexMinimum.gridMinimum q J L H (resolutionT q L H) := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let R := rate q J L
  let P := excess q J L
  let Δ := activeVertexContext q L H D Γ
  let up := @RightGridVertexMargin.liftGrid n
  have hS : Γ ⊢[PRAAx] le one S :=
    PrincipalRightGridFormula.denominator_positive _ _ _ _ hq hL (unit_positive _)
  refine .allI (.allI (.impI (.impI (.impI ?_))))
  unfold leftMinimum at hl
  have first : Δ ⊢[PRAAx] le (up (firstT q L H D)) (var 1) := Prf.hyp0
  have left : Δ ⊢[PRAAx] lt (var 1) (up S+up P) ⟶ minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0) := (((hl.allOpen.allOpen.wk.wk.wk.impE hyp2).impE Prf.hyp1).impE first)
  refine .orE (lt_or_le (var 1) (up S+up P)) (left.wk.impE Prf.hyp0) ?_
  let Θ := le (up S+up P) (var 1) :: Δ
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
  have hR : up R = rate (up q) (up J) (up L) := by
    simp only [up,R,Syn.shift,subst_rate]
  have right : Θ ⊢[PRAAx] le (succ (rate (up q) (up J) (up L))*up S) (rate (up q) (up J) (up L)*var 1) := by
    rw [← hR]
    have eq := Order.shift_eq (Order.shift_eq (denominator_factor q J L hq hL))
    have lifted : Θ ⊢[PRAAx] up S ≐ up R*up P := by
      simpa only [up,S,R,P,H,D,Syn.shift,PTm.subst_mul] using eq.wk.wk.wk.wk
    exact right_guard _ _ _ _ lifted Prf.hyp0
  exact right_minimum _ _ _ _ _ _ (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk
    (Order.shift_one_le (Order.shift_one_le hL)).wk.wk.wk.wk
    (Order.shift_one_le (Order.shift_one_le hS)).wk.wk.wk.wk right col row


/-- At every positive original modulus the nonprincipal scan only requires
the active vertices whose real coordinate is strictly below 1+1/R,
where R is the report-dependent power of two. -/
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
