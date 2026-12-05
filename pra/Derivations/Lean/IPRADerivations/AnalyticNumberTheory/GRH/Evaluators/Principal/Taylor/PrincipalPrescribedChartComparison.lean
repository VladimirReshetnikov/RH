import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedCofinalComparison

/-! Compare prescribed principal Taylor charts with different centers at
one physical point. Both charts see exactly the same corrected Dirichlet
prefix at a common cutoff and common phase and weight clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrescribedChartComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qadd qmul qadd_canonical)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone qadd_congr qsub_congr qmul_congr)
open GeneratedVertexNormSamples (principalValue)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalPrescribedCofinalComparison (shell length cost phaseFloor weightFloor against_prescribed_half)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorWideCutoffTail (reducedAnchor)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The finite corrected Dirichlet prefix is independent of the Taylor
chart center when the physical argument and the three clocks agree. -/
theorem raw_recenter (N q K p J T a b u v d : PTm n) :
    Γ ⊢[PRAAx] rawCorrected N q K p a b u v d (anchor J) (centeredQuery J a b u v d) ≐
      rawCorrected N q K p a b u v d (anchor T) (centeredQuery T a b u v d) := by
  let f (h : PTm n) := regularizingFactor (anchor h) (centeredQuery h a b u v d)
  let W := rawHead N q K p a b u v d
  have read (h : PTm n) : Γ ⊢[PRAAx] f h ≐ qsub (coordinate a b u v d) qone :=
    (GaussianReciprocalHorner.qsub_add_cancel (f h) qone (qadd_canonical _ _)).eqSymm.eqTrans
      (qsub_congr (PrincipalRawWeightDefect.chart_coordinate (anchor h) a b u v d _
        (QuarticTaylorBudgets.anchor_positive h) (.eqRefl _)) (.eqRefl qone))
  have distrib (x y : PTm n) : Γ ⊢[PRAAx] qmul (qadd x y) W ≐ qadd (qmul x W) (qmul y W) :=
    (qmul_commutative _ _).eqTrans ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
      (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
  exact qadd_congr ((distrib _ _).eqSymm.eqTrans ((qmul_congr ((read J).eqTrans (read T).eqSymm)
    (.eqRefl W)).eqTrans (distrib _ _))) (.eqRefl _)

/-- The original stages of either chart differ by at most 2/D, if
each stage pays its stated finite comparison cost at denominator D. -/
theorem prescribed (q J T L L' a b u v d D : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hL' : Γ ⊢[PRAAx] le (num 8) L') (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one d) (half : Γ ⊢[PRAAx] le b (two*a)) (hD : Γ ⊢[PRAAx] le one D)
    (phaseJ : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v d) (anchor J) one)
    (coordJ : Γ ⊢[PRAAx] bounded (coordinate a b u v d) (anchor J) one)
    (chartJ : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v d) (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (phaseT : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v d) (anchor T) one)
    (coordT : Γ ⊢[PRAAx] bounded (coordinate a b u v d) (anchor T) one)
    (chartT : Γ ⊢[PRAAx] bounded (centeredQuery T a b u v d) (radiusNumeratorAt 3 (succ (succ (reducedAnchor T)))) (num 4))
    (payJ : Γ ⊢[PRAAx] le (cost q J*D) (unit (prescribedStage q J L)))
    (payT : Γ ⊢[PRAAx] le (cost q T*D) (unit (prescribedStage q T L'))) :
    Γ ⊢[PRAAx] distanceBounded (principalValue q J (prescribedStage q J L) (centeredQuery J a b u v d))
      (principalValue q T (prescribedStage q T L') (centeredQuery T a b u v d)) two D := by
  let s := shell q J L
  let t := shell q T L'
  let p := phaseFloor q J L t a b u v d+phaseFloor q T L' s a b u v d
  let K := weightFloor q J L p b+weightFloor q T L' p b
  let X := rawCorrected (length q J L t) q K p a b u v d (anchor J) (centeredQuery J a b u v d)
  have left := against_prescribed_half q J L t K p a b u v d hq hL hb hd half phaseJ coordJ chartJ
    (le_add_right _ _) (le_add_right _ _)
  have right := against_prescribed_half q T L' s K p a b u v d hq hL' hb hd half phaseT coordT chartT
    (le_add_left _ _) (le_add_left _ _)
  have cut : Γ ⊢[PRAAx] length q T L' s ≐ length q J L t := by
    unfold length PrincipalRegularizedCofinalTail.cutoff
    exact congrMul (.eqRefl _) (congrAp2 powF (congrMul (.eqRefl _) (add_comm t s)) (.eqRefl _))
  have read : Γ ⊢[PRAAx] rawCorrected (length q T L' s) q K p a b u v d (anchor T) (centeredQuery T a b u v d) ≐ X := by
    refine (raw_recenter _ q K p T J a b u v d).eqTrans ?_
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with [cut,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
      using [PrincipalRegularizedCofinalTail.subst_rawCorrected]
  have l := distance_radius_mono _ _ _ _ one D (unit_positive _) hD (le_congr (.eqRefl _) (one_mul _).eqSymm payJ) left
  have r := distance_radius_mono _ _ _ _ one D (unit_positive _) hD (le_congr (.eqRefl _) (one_mul _).eqSymm payT) right
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl D)
    (distance_triangle_same _ X _ one one D hD (distance_symmetric _ _ _ _ hD l)
      (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) r))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrescribedChartComparison
