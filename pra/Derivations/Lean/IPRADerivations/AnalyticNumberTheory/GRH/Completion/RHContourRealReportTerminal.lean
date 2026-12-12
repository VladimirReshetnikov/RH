import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealReportExtension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumChart

/-! At the terminal centre the report controls the actual twisted
logarithmic derivative as well as the root gap. Combine both real
pole gaps with the regular and twisted list gaps on the whole path. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealReportTerminal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FarRightSums (twistedRoots)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum)
open JoinNoGoOrder (lower_mono)
open PoleSumChart (polarApart)
open RHContourChartPoles (pole)
open RHContourRealCentre (denominator point lastIndex index_split)
open RHContourRealPath (steps)
open RHContourRealReportBand (abscissa report at_node limit)
open TubeMarksNodes (factorsApart)
open TwistThetaReportClearance (scale)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem terminal (q d Q J L H B ks k W C E D : PTm n)
    (src : Γ ⊢[PRAAx] report q d Q J L H B ks k)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le C E)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*(two*E)) ((num 16*L)*(two*C+one))) :
    let R := twistedRoots q d J k
    let z := point J W E D (steps W C E D)
    Γ ⊢[PRAAx] factorsApart R z one (scale q d J B) ⋏
      bounded (rootSum R (length R) z) (limit q Q J B) one := by
  refine at_node q d Q J L H B ks k W C E D _ src hW hE hD hC cut (le_refl _) ?_
  unfold abscissa
  ipra_rw [index_split W C E D hE hC,add_monus']
  ipra_le! with [mul_le_mul_right (W*D) hC,mul_le_mul_right (W*D) hE]
    using [lastIndex,denominator,RHContourRealPath.scale]

theorem polar (q d Q J L H B ks k W C E D t F R : PTm n)
    (src : Γ ⊢[PRAAx] report q d Q J L H B ks k)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le C E)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*(two*E)) ((num 16*L)*(two*C+one)))
    (ht : Γ ⊢[PRAAx] le t (steps W C E D))
    (room : Γ ⊢[PRAAx] le (two*scale q d J B) W)
    (wide : Γ ⊢[PRAAx] le (two*scale q d J B) F)
    (origin : Γ ⊢[PRAAx] le (two*E) F)
    (regular : Γ ⊢[PRAAx] factorsApart R (point J W E D t) one F) :
    Γ ⊢[PRAAx] polarApart (pole J C E) (chartOrigin J) R (twistedRoots q d J k)
      (point J W E D t) one F := by
  have clear := RHContourRealPoleClearance.clear J W C E D t hW hE hD hC ht
  have twisted := RHContourRealReportExtension.clear q d Q J L H B ks k W C E D t F
    src hE hD hC cut ht room wide
  have den := Common.one_le_mul _ _ Common.one_le_two hE
  have hF := le_trans den origin
  exact .andI twisted (.andI regular (.andI
    (lower_mono _ _ _ _ _ den hF clear.andE₁ (mul_le_mul_left one origin))
    (lower_mono _ _ _ _ _ den hF clear.andE₂ (mul_le_mul_left one origin))))

#print axioms terminal
#print axioms polar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealReportTerminal
