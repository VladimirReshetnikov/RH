import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourChartPoles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReportClearance

/-! Read the selected twist's separation and logarithmic-derivative
budget at any real point in the certified strip. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealTwistedData

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open FarRightSums (twistedRoots)
open GeneratedExponentTables (count)
open GaussianRationalHorner (canonical ofGaussian_canonical)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum)
open PrincipalRightGridFormula (denominatorT firstT)
open RHContourChartPoles (coordinates pole)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open TubeMarksNodes (factorsApart)
open TwistAuditCertificate (passNet)
open TwistThetaOrdinaryReportGrid (points)
open TwistThetaOrdinarySelectedRow (resolution phaseClock minimumSplitStage)
open TwistThetaReportClearance (at_point_control scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same selected twist controls every real exponent between the
report's left edge and two. -/
theorem at_real (q d Q J L H B ks k a V : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (late : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hV : Γ ⊢[PRAAx] le one V)
    (left : Γ ⊢[PRAAx] le ((num 8*L+one)*V) ((num 16*L)*a))
    (right : Γ ⊢[PRAAx] le a (two*V))
    (pass : Γ ⊢[PRAAx] passNet q d J ks
      (points J (denominatorT Q L H (resolution Q J B)) H (firstT Q L H (resolution Q J B))) B) :
    let z := pole J a V
    Γ ⊢[PRAAx] factorsApart (twistedRoots q d J k) z one (scale q d J B) ⋏
      bounded (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) z)
        (succ (count q)*(two*derivativeCap Q J*B+one)) one := by
  intro z
  have cz : Γ ⊢[PRAAx] canonical z := ofGaussian_canonical _ _ hV
  ipra_rcases coordinates J a V z hV (.eqRefl _) as ⟨re,im⟩
  have hleft : Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z) := Common.mul_cancel_le hV (by
    ipra_le! with [mul_le_mul_left (rawDen z) left,re])
  have hright : Γ ⊢[PRAAx] le (realPositive J z) (two*rawDen z+realNegative z) :=
    Common.mul_cancel_le hV (by ipra_le! with [mul_le_mul_left (rawDen z) right,re])
  have hup : Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z) :=
    Common.mul_cancel_le hV (by ipra_le! with [im])
  have hdown : Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z) :=
    Common.mul_cancel_le hV (by ipra_le! with [im])
  exact at_point_control q d Q J L H B ks k z prime odd hq cop hQ hL hd hB hH late phase cz
    pass hleft hright hup hdown

#print axioms at_real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealTwistedData
