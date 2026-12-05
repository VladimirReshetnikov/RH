import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRightStripScan
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRadiusBudget

/-! Transfer the actual axis margin to the original minimizing
slot at the counted report precision. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisReportCollar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedAxisCenter (centerDenominator centerClock center_lower)
open RetainedEulerCenterReadback (lipschitz)
open RetainedAxisGridDistance (withinAxis distance_to_axis)
open RetainedCenterVertexCollar (stored_collar vertex_source)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (samples values)
open CountedGridResolutionTerm (resolutionT precisionExponentT majorantT)
open PrincipalRightGridFormula (samplingPrecisionT)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RetainedReportVertexMinimum (minimumAt slotScore)
open RetainedReportVertexLogFloor (selectedValue)
open RetainedReportRateFloor (counted_budget_at_radius minimum_of_selected_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The raw denominator used for the original logarithmic comparison. -/
def axisDenominator (q J : PTm n) := two*centerDenominator q J

/-- This comparison concerns the original counted precision and the
size of the center margin. The cofinal Euler clock is independent. -/
def precisionPays (q J L : PTm n) : Fm PTm n :=
  RetainedReportRadiusBudget.precisionPays q J L (axisDenominator q J)

/-- The ordinal in the actual minimizing slot, with the original
degree stage and original rational vertex. -/
def axisSelected (q J L S i j : PTm n) : PTm n :=
  let H := J+num 8
  let D := resolutionT q L H
  RationalArgmin.selected slotScore (pred (count q))
    (samples q J (samplingPrecisionT D) (centeredVertex J S H i j))

private theorem denominator_positive (q J : PTm n) :
    Γ ⊢[PRAAx] le one (centerDenominator q J) := by
  unfold centerDenominator RetainedNonrealAxisCenter.shift
    NonrealEulerApproximateCenterPayment.shiftDenominator NonrealEulerCenterPayment.cubeScale
  exact pw_one_le (Common.one_le_succ _) _

/-- At any positive stored clock paying this radius, the original retained
Horner value rather than a later chosen observation has the axis floor. -/
theorem stored_vertex (q o J S H i j k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hn : Γ ⊢[PRAAx] withinAxis S H i j (num 4*centerDenominator q J))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (binaryLength (num 8*axisDenominator q J))) k) :
    Γ ⊢[PRAAx] lower (entry (values q J k (centeredVertex J S H i j)) (succ o))
      (lipschitz q J) (num 4*centerDenominator q J) := by
  let E := centerDenominator q J
  let s := binaryLength (num 8*axisDenominator q J)
  let t := centerClock q o J+s
  let a := centeredVertex J one zero one zero
  let b := centeredVertex J S H i j
  have hE : Γ ⊢[PRAAx] le one E := denominator_positive q J
  have h4 := positive_product _ _ (Common.one_le_succ (num 3)) hE
  have htime : Γ ⊢[PRAAx] le (centerClock q o J) t := le_add_right _ _
  have pay : Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s) := by
    have budget := (binary_length_correct (Γ := Γ) (num 8*axisDenominator q J)).andE₁
    have enough : Γ ⊢[PRAAx] le (num 6*E) (num 8*axisDenominator q J) :=
      le_of_eq_add (d := num 10*E) (by dsimp only [axisDenominator,E]; ipra_ring)
    exact le_trans (le_trans enough budget)
      (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right (unit s) (le_add_right one _)))
  have aSource : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J a :=
    vertex_source q o J one zero one zero hq ho (le_refl _)
      (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 31)))
      (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 3)))
      (zero_le _) (zero_le _)
  have bSource : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J b :=
    vertex_source q o J S H i j hq ho hS hl hr hj hH
  exact stored_collar q o J a b E s t k aSource bSource hE (le_add_left _ _) hk pay
    (distance_to_axis J S H i j _ hS h4 hn)
    (center_lower q o J t (Common.pos_of_one_le hq) ho htime)

/-- An actual report vertex inside the paid axis collar passes the minimizing slot test. -/
theorem minimum_of_axis (q J L S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8))))
    (hn : Γ ⊢[PRAAx] withinAxis S (J+num 8) i j (num 4*centerDenominator q J))
    (budget : Γ ⊢[PRAAx] precisionPays q J L) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let B := axisDenominator q J
  let s := binaryLength (num 8*B)
  have hB : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ Common.one_le_two (denominator_positive q J)
  have hSufficient := (binary_length_correct (Γ := Γ) (num 8*B)).andE₁
  have clock := (counted_budget_at_radius q J L B budget).andE₁
  apply minimum_of_selected_floor q J L S i j s B hB hSufficient budget
  refine .impI ?_
  let Δ := lt zero (count q) :: Γ
  let o := axisSelected q J L S i j
  let k := prescribedStage q J L
  let w := centeredVertex J S (J+num 8) i j
  have ho : Δ ⊢[PRAAx] lt o (count q) :=
    Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec slotScore _ _)
  have floor := stored_vertex (Γ := Δ) q o J S (J+num 8) i j k hq.wk ho
    hS.wk hl.wk hr.wk hj.wk (le_refl _) hn.wk clock.wk
  let E := centerDenominator q J
  have d := positive_product _ _ (Common.one_le_succ (num 3)) (denominator_positive (Γ := Δ) q J)
  have want : Δ ⊢[PRAAx] le (one*(num 4*E)) (lipschitz q J*(two*B)) := by
    exact le_congr
      (by dsimp only [B,axisDenominator,E]; ipra_ring) (.eqRefl _)
      (mul_le_mul_right (two*B) (le_add_right one _))
  exact PrincipalRawPoleSample.lower_weaken (entry (values q J k w) (succ o)) one (two*B)
      (lipschitz q J) (num 4*E) (positive_product _ _ Common.one_le_two hB.wk) d want floor

/-- The literal report length can pay the axis radius before the
underlying precision exponent is computed. -/
theorem precision_pays_of_length (q J L : PTm n)
    (h : Γ ⊢[PRAAx] le (unit (binaryLength (num 8*axisDenominator q J)+num 539)) (num 128*L)) :
    Γ ⊢[PRAAx] precisionPays q J L :=
  RetainedReportRadiusBudget.precision_pays_of_length q J L (axisDenominator q J) h

/-- The vertex lies outside the explicit disk around one. -/
def outsideRadius (q J S i j : PTm n) : Fm PTm n :=
  let H := J+num 8
  let D := num 4*centerDenominator q J
  lt (S*S) ((D*D)*ComplexLogarithmRemainder.normSq (RetainedAxisGridDistance.axisDisplacement S H i j))

/-- A vertex remains when the precision is too low or it is outside the axis radius. -/
def outsideAxis (q J L S i j : PTm n) : Fm PTm n :=
  let c := binaryLength (num 8*axisDenominator q J)+num 539
  lt (precisionExponentT q L (J+num 8)) c ⋎ outsideRadius q J S i j

/-- A paid clock removes the precision alternative in the axis test. -/
theorem outside_radius_of_precision (q J L S i j : PTm n)
    (paid : Γ ⊢[PRAAx] precisionPays q J L) (other : Γ ⊢[PRAAx] outsideAxis q J L S i j) :
    Γ ⊢[PRAAx] outsideRadius q J S i j :=
  other.orE (.botE _ (le_lt_absurd _ paid.wk Prf.hyp0)) Prf.hyp0

/-- A vertex in the residual strip can be supplied by the axis proof or
by its finite test on the residual predicate. -/
theorem minimum_of_outside_axis (q J L S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8))))
    (other : Γ ⊢[PRAAx] outsideAxis q J L S i j ⟶
      minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let H := J+num 8
  let D := num 4*centerDenominator q J
  let d := (D*D)*ComplexLogarithmRemainder.normSq (RetainedAxisGridDistance.axisDisplacement S H i j)
  let c := binaryLength (num 8*axisDenominator q J)+num 539
  let t := precisionExponentT q L H
  let Δ₁ := le c t :: Γ
  let Δ₂ := le d (S*S) :: Δ₁
  refine .orE (lt_or_le t c) (other.wk.impE (.orI₁ Prf.hyp0)) ?_
  refine .orE (lt_or_le (Γ := Δ₁) (S*S) d) (other.wk.wk.impE (.orI₂ Prf.hyp0)) ?_
  have hg : Δ₂ ⊢[PRAAx] precisionPays q J L := (show Δ₁ ⊢[PRAAx] le c t from Prf.hyp0).wk
  have near : Δ₂ ⊢[PRAAx] withinAxis S H i j D := Prf.hyp0
  exact minimum_of_axis q J L S i j hq.wk.wk hS.wk.wk hl.wk.wk hr.wk.wk hj.wk.wk near hg

open PrincipalRightGridFormula (denominatorT firstT)
open RetainedReportRightStripScan (excess leftMinimum)
open RightGridVertexMargin (liftGrid activeVertexContext)
open OneSidedReportScaleTerms (reportJT reportLT)

/-- The residual verifier uses the original active coordinates and right
clearance, with the paid real-axis neighborhood removed. -/
def leftMinimumOutsideAxis (q J L : PTm n) : Fm PTm n :=
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  .all (.all (lt (var 1) (liftGrid (succ (num 4*S))) ⟶
    lt (var 0) (liftGrid (succ (two*H*S))) ⟶ le (liftGrid (firstT q L H D)) (var 1) ⟶
    lt (var 1) (liftGrid S+liftGrid (excess q J L)) ⟶
    outsideAxis (liftGrid q) (liftGrid J) (liftGrid L) (liftGrid S) (var 1) (var 0) ⟶
    minimumAt (liftGrid q) (liftGrid J) (liftGrid D) (liftGrid S) (liftGrid H) (var 1) (var 0)))

private theorem active_left_guard (q L H D i : PTm n)
    (h : Γ ⊢[PRAAx] le (firstT q L H D) i) :
    Γ ⊢[PRAAx] le (denominatorT q L H D) (num 32*i) := by
  have edge : Γ ⊢[PRAAx] le (denominatorT q L H D) (two*firstT q L H D) :=
    le_of_eq_add (d := two*firstT q zero H D) (by unfold denominatorT firstT; ipra_ring)
  exact le_trans edge (le_trans (mul_le_mul_left two h)
    (mul_le_mul_right _ (le_of_eq_add (d := num 30) (by ipra_ring))))

/-- The original left scan follows from the explicitly smaller scan. -/
theorem left_minimum_of_outside_axis (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (other : Γ ⊢[PRAAx] leftMinimumOutsideAxis q J L) :
    Γ ⊢[PRAAx] leftMinimum q J L := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let P := excess q J L
  let up := @liftGrid n
  let Δ := lt (var 1) (up S+up P) :: activeVertexContext q L H D Γ
  have hS : Γ ⊢[PRAAx] le one S :=
    PrincipalRightGridFormula.denominator_positive _ _ _ _ hq hL (GaussianCoefficientNameBounds.unit_positive _)
  refine .allI (.allI (.impI (.impI (.impI (.impI ?_)))))
  unfold leftMinimumOutsideAxis at other
  have col : Δ ⊢[PRAAx] lt (var 1) (up (succ (num 4*S))) := hyp2.wk
  have row : Δ ⊢[PRAAx] lt (var 0) (up (succ (two*H*S))) := Prf.hyp1.wk
  have first : Δ ⊢[PRAAx] le (up (firstT q L H D)) (var 1) := Prf.hyp0.wk
  have remain : Δ ⊢[PRAAx] lt (var 1) (up S+up P) := Prf.hyp0
  have tested : Δ ⊢[PRAAx] outsideAxis (up q) (up J) (up L) (up S) (var 1) (var 0) ⟶
      minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0) :=
    (((other.allOpen.allOpen.wk.wk.wk.wk.impE col).impE row).impE first).impE remain
  have hH : up H = up J+num 8 := by simp only [up,H,Syn.shift,PTm.subst_add,PTm.subst_num]
  have hD : up D = resolutionT (up q) (up L) (up J+num 8) := by
    simp only [up,D,H,Syn.shift,PTm.subst_add,PTm.subst_num,PrincipalTaylorPrescribedAcceptance.subst_resolutionT]
  have realDen : up S = denominatorT (up q) (up L) (up H) (up D) := by
    simp only [up,S,Syn.shift,PrincipalRightGridFormula.subst_denominatorT]
  have first' : Δ ⊢[PRAAx] le (firstT (up q) (up L) (up H) (up D)) (var 1) := by
    simpa only [up,Syn.shift,PrincipalRightGridFormula.subst_firstT] using first
  have hl := active_left_guard (up q) (up L) (up H) (up D) (var 1) first'
  have hr : Δ ⊢[PRAAx] le (var 1) (num 4*up S) := by
    apply Order.le_of_lt_succ
    simpa only [up,Syn.shift,PTm.subst_mul,PTm.subst_num,PTm.subst_succ] using col
  have r : Δ ⊢[PRAAx] le (var 0) (two*up H*up S) := by
    apply Order.le_of_lt_succ
    simpa only [up,Syn.shift,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ] using row
  have hj : Δ ⊢[PRAAx] le (var 0) (two*(up S*(up J+num 8))) := by
    rw [← hH]
    exact le_congr (.eqRefl _) (by ipra_ring) r
  change Δ ⊢[PRAAx] minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)
  rw [hH,hD] at tested ⊢
  exact minimum_of_outside_axis (up q) (up J) (up L) (up S) (var 1) (var 0)
    (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk
    (Order.shift_one_le (Order.shift_one_le hS)).wk.wk.wk.wk (realDen.symm ▸ hl) hr hj
    tested

/-- The canonical report endpoint consumes the smaller retained predicate. -/
theorem reportOrdinalsAccepted_of_axis_complement (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] leftMinimumOutsideAxis q (reportJT q y) (reportLT N)) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  RetainedReportRightStripScan.reportOrdinalsAccepted_of_left N y q hq
    (left_minimum_of_outside_axis _ _ _ hq (QuarticTaylorBudgets.strictBinaryLength_positive _) h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisReportCollar
