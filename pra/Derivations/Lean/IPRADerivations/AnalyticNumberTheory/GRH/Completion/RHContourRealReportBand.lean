import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealTwistedData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealPoleClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReportSeparation

/-! Read the selected report at the actual real centres, where
the physical exponent is at most two. The left end test is made
once at the last centre. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealReportBand

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open FarRightSums (twistedRoots)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (canonical qadd ofGaussian_canonical)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qadd_congr)
open GeneratedExponentTables (count)
open MarginStepClosedForm (le_monus_of_add_le)
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open RealSegmentVertex (real_vertex_canonical)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RHContourChartPoles (pole)
open RHContourRealCentre (point denominator index lastIndex index_split)
open RHContourRealPath (steps scale_positive)
open RHContourRealPoleClearance (physical)
open SegmentPositivityTwisted (coprimeTo subst_coprimeTo)
open TubeMarksNodes (factorsApart)
open TwistAuditCertificate (passNet subst_passNet)
open TwistThetaOrdinaryReportGrid (points subst_points)
open TwistThetaOrdinarySelectedRow (resolution phaseClock minimumSplitStage)
open TwistThetaReportCrossing (subst_resolution subst_phaseClock subst_minimumSplitStage)
open WeightedContourRH (chartOrigin chart_point_centered)
open WeightedContourTables (chartPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def report (q d Q J L H B ks k : PTm n) :=
  Primes.prime d ⋏ (par d ≐ one) ⋏ le one q ⋏ coprimeTo q d ⋏
  le one Q ⋏ le one L ⋏ le (q*d) Q ⋏ le one B ⋏ le H (J+num 12) ⋏
  le (minimumSplitStage ks B) k ⋏ le (phasePrecisionFloor (phaseClock B)) (succ ks) ⋏
  passNet q d J ks (points J (denominatorT Q L H (resolution Q J B)) H
    (firstT Q L H (resolution Q J B))) B

def abscissa (W E D t : PTm n) := monus (index W E D) t
def limit (q Q J B : PTm n) := succ (count q)*(two*derivativeCap Q J*B+one)

ipra_subst report [AnalyticNumberTheory.Fermat.subst_prime,subst_coprimeTo,subst_passNet,
  subst_points,subst_denominatorT,subst_firstT,subst_resolution,subst_phasePrecisionFloor,
  subst_phaseClock,subst_minimumSplitStage]
ipra_subst abscissa

theorem as_pole (J W E D t : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] point J W E D t ≐ pole J (abscissa W E D t) (denominator W E D) := by
  let x := point J W E D t
  let a := abscissa W E D t
  let V := denominator W E D
  let y := pole J a V
  let r := chartOrigin J
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [scale_positive W E D hW hE hD] using [V,denominator]
  have hx : Γ ⊢[PRAAx] canonical x := real_vertex_canonical _ _ _ hV
  have hy : Γ ⊢[PRAAx] canonical y := ofGaussian_canonical _ _ hV
  have read : Γ ⊢[PRAAx] qsub x r ≐ qsub y r :=
    (physical J W E D t hW hE hD).eqTrans (chart_point_centered J a V zero zero hV).eqSymm
  change Γ ⊢[PRAAx] x ≐ y
  refine .eqTrans (show Γ ⊢[PRAAx] x ≐ qadd (qsub x r) r by ipra_gauss_eq with [hx]) ?_
  exact (qadd_congr read (.eqRefl _)).eqTrans (by ipra_gauss_eq with [hy])

theorem left (W C E D L t : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*(two*E)) ((num 16*L)*(two*C+one)))
    (ht : Γ ⊢[PRAAx] le t (steps W C E D)) :
    Γ ⊢[PRAAx] le ((num 8*L+one)*denominator W E D) ((num 16*L)*abscissa W E D t) := by
  have last : Γ ⊢[PRAAx] le (lastIndex W C D) (abscissa W E D t) :=
    le_monus_of_add_le (by ipra_le! with [index_split W C E D hE hC,ht])
  refine le_trans ?_ (mul_le_mul_left _ last)
  ipra_le! with [mul_le_mul_right (W*D) cut] using [lastIndex,denominator,RHContourRealPath.scale]

theorem at_pole (q d Q J L H B ks k a V : PTm n)
    (src : Γ ⊢[PRAAx] report q d Q J L H B ks k) (hV : Γ ⊢[PRAAx] le one V)
    (lo : Γ ⊢[PRAAx] le ((num 8*L+one)*V) ((num 16*L)*a))
    (hi : Γ ⊢[PRAAx] le a (two*V)) :
    let R := twistedRoots q d J k
    let z := pole J a V
    Γ ⊢[PRAAx] factorsApart R z one (TwistThetaReportClearance.scale q d J B) ⋏
      bounded (rootSum R (length R) z) (limit q Q J B) one := by
  unfold report at src
  ipra_rcases src as ⟨prime,odd,hq,cop,hQ,hL,hd,hB,hH,late,phase,pass⟩
  exact RHContourRealTwistedData.at_real _ _ _ _ _ _ _ _ _ _ _ prime odd hq cop hQ hL hd
    hB hH late phase hV lo hi pass

theorem at_node (q d Q J L H B ks k W C E D t : PTm n)
    (src : Γ ⊢[PRAAx] report q d Q J L H B ks k)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le C E)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*(two*E)) ((num 16*L)*(two*C+one)))
    (ht : Γ ⊢[PRAAx] le t (steps W C E D))
    (hi : Γ ⊢[PRAAx] le (abscissa W E D t) (two*denominator W E D)) :
    let R := twistedRoots q d J k
    let z := point J W E D t
    Γ ⊢[PRAAx] factorsApart R z one (TwistThetaReportClearance.scale q d J B) ⋏
      bounded (rootSum R (length R) z) (limit q Q J B) one := by
  intro R z
  have hV : Γ ⊢[PRAAx] le one (denominator W E D) :=
    Common.one_le_mul _ _ Common.one_le_two (scale_positive W E D hW hE hD)
  have result := at_pole _ _ _ _ _ _ _ _ _ _ _ src hV (left W C E D L t hE hC cut ht) hi
  unfold R z
  ipra_transport result with [as_pole J W E D t hW hE hD]
    using [GaussianRationalRootLogDerivative.subst_rootSum,TubeMarksNodes.subst_factorsApart]

#print axioms as_pole
#print axioms left
#print axioms at_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealReportBand
