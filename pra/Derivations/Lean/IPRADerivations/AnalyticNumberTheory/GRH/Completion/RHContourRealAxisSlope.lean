import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCorrectedSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealPoleClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartFactor

/-! The weighted observation pays the native root slope on the real
unit interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append length)
open ActualScheduleClock (degreeProgram)
open ExplicitPartFactor (standard_natural_positive standard_natural_lower standard_natural_bounded)
open FarRightConcat (root_sum_congr)
open FarRightSums (untwistedRoots)
open FinitePolePilotIteration (stageObservation)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents)
open GaussianPositiveRealArithmetic (positive_congr positive_from_representation positiveTerms)
open GaussianRationalHorner (canonical ofGaussian_canonical qmul)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GeneratedExponentTables (count)
open OneBlockNodesStage (stageDemand stageK)
open PoleSumChart (polarApart)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RationalValueBounds (upper_congr upper_mono)
open RealSegmentMargin (positivityStage)
open RHContourChartPoles (pole)
open RHContourCorrectionPath (program guards)
open RHContourRealCentre (centres denominator index point_at)
open RHContourRealClocks (largest)
open RHContourRealJointStep (weight argument windows)
open RHContourRealPath (steps scale_positive)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def costAt (q A M E Mt : PTm n) :=
  let f := succ (count q)
  f*(one+(A+A*two)+one)+(f*(M*(two*E))+(one+f*M))+Mt

theorem at_node (K rb f r R S μ Q d q J k kp W E H : PTm 1)
    (g : Grid) (c : PTm 1) (amplitude : PTm 2) (C P x A B F M V A0 AR i Mt Gn Gd Mk : PTm n) :
    let ctr := centres J W E H
    let z := inst2 ctr i x
    let r₀ := inst1 r x
    let Ru := inst1 R x
    let Rt := inst1 S x
    let q₀ := inst1 q x
    let J₀ := inst1 J x
    let W₀ := inst1 W x
    let E₀ := inst1 E x
    let H₀ := inst1 H x
    let T := steps W₀ C E₀ H₀
    let p := ap3 (stageDemand g c) i (stageK g c T P i x) x
    let b := denominator W₀ E₀ H₀
    let a := monus (index W₀ E₀ H₀) i
    (Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR) →
    (Γ ⊢[PRAAx] lt i T) →
    (Γ ⊢[PRAAx] stageObservation (weight g amplitude) (argument g) (windows g c)
      degreeProgram (program K rb f r R S μ Q d ctr) i p x) →
    (Γ ⊢[PRAAx] positiveTerms amplitude (largest g c T P x) x) →
    (Γ ⊢[PRAAx] polarApart (inst1 rb x) r₀ Ru Rt z one F) →
    (Γ ⊢[PRAAx] factorsApart Ru (chartOne r₀) one F) →
    (Γ ⊢[PRAAx] factorsApart Rt (chartOne r₀) one F) →
    (Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) z) Mt one) →
    (Γ ⊢[PRAAx] le one W₀) → (Γ ⊢[PRAAx] le one E₀) → (Γ ⊢[PRAAx] le one H₀) →
    (Γ ⊢[PRAAx] le C E₀) → (Γ ⊢[PRAAx] le E₀ (two*C+one)) →
    (Γ ⊢[PRAAx] le a b) →
    (Γ ⊢[PRAAx] inst1 rb x ≐ pole J₀ C E₀) →
    (Γ ⊢[PRAAx] r₀ ≐ chartOrigin J₀) →
    (Γ ⊢[PRAAx] inst1 f x ≐ RHContourMellinModel.normalizer q₀) →
    (Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q₀ J₀ (inst1 k x))
      (PrincipalTaylorSplit.roots q₀ J₀ (inst1 kp x))) →
    (Γ ⊢[PRAAx] bounded (inst1 K x) Mk one) →
    (Γ ⊢[PRAAx] bounded (RHContourRealModelReference.anchor (inst1 f x) r₀ Ru Rt) Mk one) →
    (Γ ⊢[PRAAx] le (costAt q₀ A Mk E₀ Mt) Gn) →
    (Γ ⊢[PRAAx] b ≐ Gd) →
    (Γ ⊢[PRAAx] positivityStage ctr q₀ J₀ (inst1 k x) (inst1 kp x) (radiusPoint one b) Gn Gd i x) := by
  intro ctr z r₀ Ru Rt q₀ J₀ W₀ E₀ H₀ T p b a fixed hi obs nonneg far farU farT twist
    hW hE hH hC half left barrierRead originRead normalRead listRead hK hκ budget stepRead
  let nf := succ (count q₀)
  let step := radiusPoint one b
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos with [scale_positive _ _ _ hW hE hH] using [b,denominator]
  have can := RHContourRealCentre.position J₀ W₀ C E₀ H₀ i hW hE hH hC half (le_of_lt hi)
  have atBarrier := RHContourRealPoleClearance.clear J₀ W₀ C E₀ H₀ i hW hE hH hC (le_of_lt hi)
  have physical := RHContourRealPoleClearance.physical J₀ W₀ E₀ H₀ i hW hE hH
  have center : Γ ⊢[PRAAx] canonical z := by simp only [z,ctr,point_at]; exact can.andE₁
  have barrier : Γ ⊢[PRAAx] lower (qsub z (inst1 rb x)) one (two*E₀) := by
    simp only [z,ctr,point_at]
    exact lower_congr (qsub_congr (.eqRefl _) barrierRead.eqSymm) (.eqRefl _) (.eqRefl _) atBarrier.andE₁
  have axis : Γ ⊢[PRAAx] qsub z r₀ ≐ radiusPoint a b := by
    simp only [z,ctr,point_at]
    exact (qsub_congr (.eqRefl _) originRead).eqTrans physical
  have hnf : Γ ⊢[PRAAx] le one nf := Common.one_le_succ _
  have fpos := positive_congr normalRead.eqSymm (standard_natural_positive nf)
  have fb := bound_congr normalRead.eqSymm (.eqRefl _) (.eqRefl _) (standard_natural_bounded nf)
  have fl := lower_congr normalRead.eqSymm (.eqRefl _) (.eqRefl _) (standard_natural_lower nf)
  have finv := reciprocal_identity_of_lower (inst1 f x) nf one hnf (le_refl _) fl
  have hs := positive_from_representation step one b (ofGaussian_canonical _ _ hb) hb (radius_represents one b hb)
  have core := RHContourRealCorrectedSlope.at_unit_with_radius K rb f r R S μ Q d ctr g c amplitude
    T P x A B F M V A0 AR i a b nf (two*E₀) Mt step one b Mk fixed hi obs nonneg center far
    farU farT hb left axis (by ipra_pos with [hE]) barrier hK hκ fpos fb finv twist hs (radius_bounded one b hb) hb
  have rootRead := root_sum_congr listRead (congrFst listRead) (.eqRefl z)
  have cross : Γ ⊢[PRAAx] costAt q₀ A Mk E₀ Mt*b ≐ (costAt q₀ A Mk E₀ Mt*one)*Gd :=
    (congrMul (.eqRefl _) stepRead).eqTrans (by ipra_ring)
  have paid := upper_mono _ _ _ _ Gn Gd hb core
    (le_congr cross (.eqRefl _) (mul_le_mul_right b budget))
  exact upper_congr (congrFst (qmul_congr (.eqRefl step) rootRead)) (.eqRefl _) (.eqRefl _) (.eqRefl _) paid

#print axioms at_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisSlope
