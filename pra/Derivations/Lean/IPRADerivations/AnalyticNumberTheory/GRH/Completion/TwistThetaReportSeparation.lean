import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReportCrossing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaLists

/-! A passing report gives a single clearance from the full twisted
list on every contour refinement. Its cost depends on the level and
the margin of the report, independently of the later Taylor split. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReportSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open ContourJoinNodeClear (onContour)
open FarRightSums (twistedRoots)
open GaussianRationalHorner (ofGaussian_canonical)
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open RetainedHorizontalContourGeometry (centered)
open RHContourSeparation (separated mesh hit)
open SegmentPositivityTwisted (coprimeTo subst_coprimeTo subst_twistedRoots)
open TubeMarksNodes (factorsApart)
open TwistAuditCertificate (passNet subst_passNet)
open TwistThetaOrdinaryReportGrid (points subst_points)
open TwistThetaOrdinarySelectedRow (resolution phaseClock minimumSplitStage)
open TwistThetaReportClearance (at_point scale scale_positive)
open TwistThetaReportCrossing (subst_resolution subst_phaseClock subst_minimumSplitStage)
open VerticalSchemaLists (apart_mono)

open private covered from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReportCrossing

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst scale [MarginFamilyCharacters.subst_charCap]

theorem at_node (q d Q J L H B ks k S X U A x j : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le ((num 8*L+one)*S) ((num 16*L)*X))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (cost : Γ ⊢[PRAAx] le (scale q d J B) S)
    (passes : Γ ⊢[PRAAx] passNet q d J ks (points J (denominatorT Q L H (resolution Q J B)) H
      (firstT Q L H (resolution Q J B))) B)
    (hA : Γ ⊢[PRAAx] le one A) (hon : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] factorsApart (twistedRoots q d J k) (centered J x (A*S) j (A*U)) one S := by
  let z := centered J x (A*S) j (A*U)
  ipra_rcases covered J L H S X U z hS hX hU (hit J S X U A x j hS hA hon) as ⟨cut,right,up,down⟩
  have far := at_point q d Q J L H B ks k z prime odd hq cop hQ hL hd hB hH lateness phase
    (ofGaussian_canonical _ _ (Common.one_le_mul _ _ hA hS)) passes cut right up down
  exact apart_mono _ _ _ _ _ _ (scale_positive _ _ _ _ hB) hS (mul_le_mul_left _ cost) far

theorem all_nodes (q d Q J L H B ks k S X U : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le ((num 8*L+one)*S) ((num 16*L)*X))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (cost : Γ ⊢[PRAAx] le (scale q d J B) S)
    (passes : Γ ⊢[PRAAx] passNet q d J ks (points J (denominatorT Q L H (resolution Q J B)) H
      (firstT Q L H (resolution Q J B))) B) :
    Γ ⊢[PRAAx] separated J S X U (twistedRoots q d J k) := by
  have hc : Γ ⊢[PRAAx] coprimeTo q d := cop
  unfold separated
  ipra_enter [hA] with [prime,odd,hq,hc,hQ,hL,hd,hB,hH,lateness,phase,hS,hX,hU,cost,passes]
    using [AnalyticNumberTheory.Fermat.subst_prime,subst_coprimeTo,subst_twistedRoots,
      subst_passNet,subst_points,subst_denominatorT,subst_firstT,subst_resolution,
      subst_phasePrecisionFloor,subst_phaseClock,subst_minimumSplitStage]
  unfold mesh
  ipra_enter [hon] with [prime,odd,hq,hc,hQ,hL,hd,hB,hH,lateness,phase,hS,hX,hU,cost,passes,hA]
    using [AnalyticNumberTheory.Fermat.subst_prime,subst_coprimeTo,subst_twistedRoots,
      subst_passNet,subst_points,subst_denominatorT,subst_firstT,subst_resolution,
      subst_phasePrecisionFloor,subst_phaseClock,subst_minimumSplitStage]
  exact at_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prime odd hq hc hQ hL hd hB hH lateness phase
    hS hX hU cost passes hA hon

#print axioms at_node
#print axioms all_nodes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReportSeparation
