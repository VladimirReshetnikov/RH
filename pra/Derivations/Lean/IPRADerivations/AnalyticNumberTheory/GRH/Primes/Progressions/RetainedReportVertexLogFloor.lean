import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportVertexMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskAffineNormMargin

/-! # Logarithm of the least retained sample at the counted report precision -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportVertexLogFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (samples values)
open RetainedReportVertexMinimum (minimumAt slotScore)
open QuadraticRightBoxGrid (centeredVertex)
open PrincipalRightGridFormula (samplingPrecisionT)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open CountedDiskMercatorLogStep (normNum normDen)
open CountedDiskDyadicLog (scaled logTwo)
open GaussianPositiveRationalLogarithm (sample)
open GaussianEuclideanDistanceName (fraction)
open RationalArithmetic (add negative)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open GaussianRationalMetric (squaredTolerance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the complex Taylor value in exactly the slot that minimizes the
nonprincipal stored squared norms at this vertex. -/
def selectedValue (q J D S H i j : PTm n) : PTm n :=
  let w := centeredVertex J S H i j
  let k := samplingPrecisionT D
  let r := RationalArgmin.selected slotScore (pred (count q)) (samples q J k w)
  entry (values q J k w) (succ r)

/-- At the counted exponent the finite rational logarithm of the selected
complex value suffices. The reserve pays the dyadic logarithm inversion
error at the observation precision. -/
def observation (z p t E : PTm n) : Fm PTm n :=
  le one (normNum z) ⋏
    rationalLE (negative (scaled (pred (t+t)) (logTwo p))) (add (fstT (sample p (normNum z) (normDen z))) E) ⋏
    rationalLE (add E (CountedDiskDyadicLogMargin.inversionError p t)) (fraction one (num 4))

/-- Logarithmic precision for the rational logarithm and one rounding unit. -/
def logPrecision (t : PTm n) : PTm n :=
  GaussianRootSchedule.binaryLength ((one+(num 4+two*(t+t)))*num 4)

/-- One unit of observation error plus the inversion error costs at most a
quarter at the computed precision. -/
theorem observation_of_scheduled_lower (z t : PTm n)
    (hn : Γ ⊢[PRAAx] le one (normNum z))
    (hlog : let p := logPrecision t
            let E := fraction one (GaussianCoefficientNameBounds.unit p)
            Γ ⊢[PRAAx] rationalLE (negative (scaled (pred (t+t)) (logTwo p)))
              (add (fstT (sample p (normNum z) (normDen z))) E)) :
    let p := logPrecision t
    Γ ⊢[PRAAx] observation z p t (fraction one (GaussianCoefficientNameBounds.unit p)) := by
  let W := num 4+two*(t+t)
  let V := GaussianCoefficientNameBounds.unit (logPrecision t)
  have hV : Γ ⊢[PRAAx] le one V := GaussianCoefficientNameBounds.unit_positive _
  have reserve : Γ ⊢[PRAAx] le ((one+W)*num 4) V :=
    (GaussianRootSchedule.binary_length_correct _).andE₁
  refine .andI hn (.andI hlog ?_)
  exact RationalArgmin.rationalLE_congr (CountedDiskDyadicLog.same_fraction_add one W V hV).eqSymm (.eqRefl _)
    (CountedDiskAffineNormMargin.fraction_order (one+W) one V (num 4) hV (Common.one_le_succ _)
      (le_congr (.eqRefl _) (one_mul V).eqSymm reserve))

theorem minimumAt_of_log (q J L S H i j p E : PTm n)
    (h : let t := succ (precisionExponentT q L H)
         let D := resolutionT q L H
         Γ ⊢[PRAAx] lt zero (count q) ⟶ observation (selectedValue q J D S H i j) p t E) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j := by
  let t := succ (precisionExponentT q L H)
  let D := resolutionT q L H
  let k := samplingPrecisionT D
  let w := centeredVertex J S H i j
  let R := samples q J k w
  let V := values q J k w
  let r := RationalArgmin.selected slotScore (pred (count q)) R
  let Δ := lt zero (count q) :: Γ
  refine .impI ?_
  have obs : Δ ⊢[PRAAx] observation (entry V (succ r)) p t E := h.wk.impE Prf.hyp0
  have hr : Δ ⊢[PRAAx] lt r (count q) := Foundations.FiniteHausdorff.index_lt
    Prf.hyp0 (RationalArgmin.selected_spec slotScore (pred (count q)) R)
  have live := GeneratedVertexRatioMargin.vertex_packet_live q J k S H i j r hr
  have liveV : Δ ⊢[PRAAx] lt (succ r) (Foundations.SequenceComposition.length V) :=
    lt_congr (.eqRefl _) ((GeneratedVertexNormSamples.samples_length q J k w).eqTrans
      (GeneratedVertexNormSamples.values_length q J k w).eqSymm) live
  have low := CountedDiskDyadicLogMargin.lower_norm (entry V (succ r)) p t E (Common.one_le_succ _)
    obs.andE₁ obs.andE₂.andE₁ obs.andE₂.andE₂
  have unit : Δ ⊢[PRAAx] squaredTolerance one D ≐ normalize (ZT.ofNat one) (D*D) := by
    unfold squaredTolerance
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with [one_mul one,.eqRefl (D*D)]
      using [RationalIntegerNormalization.subst_normalize,ZT.subst,ZT.ofNat]
  exact RationalArgmin.rationalLE_congr unit (GeneratedVertexNormSamples.samples_qnormSq q J k w (succ r) liveV) low

/-- Only the active report vertices with a nonempty nonprincipal block need
a log observation. The sampled character may differ at each vertex. -/
def gridObservations (q J L H p E : PTm n) : Fm PTm n :=
  let D := resolutionT q L H
  let S := PrincipalRightGridFormula.denominatorT q L H D
  let up := @RightGridVertexMargin.liftGrid n
  .all (.all (lt (var 1) (up (succ (num 4*S))) ⟶
    lt (var 0) (up (succ (two*H*S))) ⟶ le (up (PrincipalRightGridFormula.firstT q L H D)) (var 1) ⟶
    lt zero (count (up q)) ⟶
    observation (selectedValue (up q) (up J) (resolutionT (up q) (up L) (up H)) (up S) (up H) (var 1) (var 0))
      (up p) (succ (precisionExponentT (up q) (up L) (up H))) (up E)))

/-- The finite log observation of one computed character per active vertex
supplies every retained nonprincipal acceptance bit on the original mesh. -/
theorem reportOrdinalsAccepted_of_log (N y q p E : PTm n)
    (h : let J := OneSidedReportScaleTerms.reportJT q y
         Γ ⊢[PRAAx] gridObservations q J (OneSidedReportScaleTerms.reportLT N) (J+num 8) p E) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q := by
  let J := OneSidedReportScaleTerms.reportJT q y
  let L := OneSidedReportScaleTerms.reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := PrincipalRightGridFormula.denominatorT q L H D
  let up := @RightGridVertexMargin.liftGrid n
  let Δ := RightGridVertexMargin.activeVertexContext q L H D Γ
  apply RetainedReportVertexMinimum.reportOrdinalsAccepted_of_minimum
  refine .allI (.allI (.impI (.impI (.impI ?_))))
  have left : Δ ⊢[PRAAx] le (up (PrincipalRightGridFormula.firstT q L H D)) (var 1) := Prf.hyp0
  have conditions := (((h.allOpen.allOpen.wk.wk.wk.impE hyp2).impE Prf.hyp1).impE left)
  have hD : up D = resolutionT (up q) (up L) (up H) := by
    simp only [up,D,Syn.shift,PrincipalTaylorPrescribedAcceptance.subst_resolutionT]
  change Δ ⊢[PRAAx] minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)
  rw [hD]
  exact minimumAt_of_log _ _ _ _ _ _ _ _ _ conditions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportVertexLogFloor
