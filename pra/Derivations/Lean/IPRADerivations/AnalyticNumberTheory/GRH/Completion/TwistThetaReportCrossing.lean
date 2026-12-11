import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReportClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountRoots

/-! From the finite report certificate to the two actual twisted
list conditions used by the contour contradiction. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReportCrossing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open ContourCountRoots (offSides)
open FarRightSums (twistedRoots)
open GaussianRationalL1 (rawDen)
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit crossingCount crossing_bit_cases crossing_bit_iff)
open SegmentPositivityTwisted (coprimeTo subst_coprimeTo subst_twistedRoots)
open TwistAuditCertificate (passNet subst_passNet)
open TwistThetaOrdinaryReportGrid (points subst_points)
open TwistThetaOrdinarySelectedRow (resolution phaseClock minimumSplitStage)
open TwistThetaReportClearance (entry_outside)
open scoped Fm

open private countBody countData count_body_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst resolution [TwistAuditTransfer.subst_lipCap]
ipra_subst phaseClock [GaussianRootSchedule.subst_binaryLength, TwistAuditTransfer.subst_stageBudget]
ipra_subst minimumSplitStage [GaussianRootSchedule.subst_binaryLength, PTm.subst_num]

private theorem covered (J L H S X U z : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le ((num 8*L+one)*S) ((num 16*L)*X))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (hit : Γ ⊢[PRAAx] crossingBit J S X U z ≐ one) :
    Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z) ⋏
      le (realPositive J z) (two*rawDen z+realNegative z) ⋏
      le (imagPositive z) (rawDen z*H+imagNegative z) ⋏
      le (imagNegative z) (rawDen z*H+imagPositive z) := by
  let D := rawDen z
  have read := (crossing_bit_iff J S X U z).iffMp hit
  change Γ ⊢[PRAAx] le (X*D+S*realNegative z) (S*realPositive J z) ⋏
    le (realPositive J z) (two*D+realNegative z) ⋏
    le (S*imagNegative z) (U*D+S*imagPositive z) ⋏
    le (S*imagPositive z) (U*D+S*imagNegative z) at read
  ipra_rcases read as ⟨left,right,down,up⟩
  have height := mul_le_mul_right D hU
  refine .andI (Common.mul_cancel_le hS ?_) (.andI right
    (.andI (Common.mul_cancel_le hS ?_) (Common.mul_cancel_le hS ?_)))
  · ipra_le! with [mul_le_mul_right D hX, mul_le_mul_left (num 16*L) left] using [D]
  · ipra_le! with [up,height] using [D]
  · ipra_le! with [down,height] using [D]

/-- Counting is by index, so repeated list entries pose no problem. -/
theorem zero_of_misses (J S X U R : PTm n)
    (miss : Γ ⊢[PRAAx] .all (lt (var 0) (length (Syn.shift R)) ⟶
      (crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
        (entry (Syn.shift R) (var 0)) ≐ zero))) :
    Γ ⊢[PRAAx] (crossingCount J S X U R ≐ zero) ⋏ offSides J S X U R := by
  refine .andI (LeanProofs.IPRA.sum_zero_of_bounded countBody (countData J S X U R) (length R) ?_)
    (.allI (.impI (.orI₁ (miss.allOpen.wk.impE Prf.hyp0))))
  ipra_enter [hi] using [countData, subst_length]
  exact (count_body_at _ _ _ _ _ (var 0)).eqTrans (miss.allOpen.wk.impE hi)

/-- Any closed contour rectangle inside the report rectangle has
twisted count zero and every twisted root is off its sides. -/
theorem empty_rectangle (q d Q J L H B ks k S X U : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le ((num 8*L+one)*S) ((num 16*L)*X))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (passes : Γ ⊢[PRAAx] passNet q d J ks (points J (denominatorT Q L H (resolution Q J B)) H
      (firstT Q L H (resolution Q J B))) B) :
    Γ ⊢[PRAAx] (crossingCount J S X U (twistedRoots q d J k) ≐ zero) ⋏
      offSides J S X U (twistedRoots q d J k) := by
  have hc : Γ ⊢[PRAAx] coprimeTo q d := cop
  apply zero_of_misses
  ipra_enter [hi] with [prime,odd,hq,hc,hQ,hL,hd,hB,hH,lateness,phase,hS,hX,hU,passes]
    using [AnalyticNumberTheory.Fermat.subst_prime,subst_coprimeTo,subst_twistedRoots,
      subst_passNet,subst_points,subst_denominatorT,subst_firstT,subst_resolution,
      subst_phasePrecisionFloor,subst_phaseClock,subst_minimumSplitStage]
  ipra_cases crossing_bit_cases (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
    (entry (twistedRoots (Syn.shift q) (Syn.shift d) (Syn.shift J) (Syn.shift k)) (var 0)) as [miss,hit]
  · exact miss
  · ipra_rcases covered _ _ _ _ _ _ _ hS.wk hX.wk hU.wk hit as ⟨cut,right,up,down⟩
    exact .botE _ (entry_outside _ _ _ _ _ _ _ _ _ _ prime.wk odd.wk hq.wk hc.wk hQ.wk hL.wk
      hd.wk hB.wk hH.wk lateness.wk phase.wk hi.wk passes.wk cut right up down)

#print axioms zero_of_misses
#print axioms empty_rectangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReportCrossing
