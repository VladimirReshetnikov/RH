import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStripResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGammaPolynomial

/-! The three ordinary strip factors use the same finite schedule and
coefficient length. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (qsub)
open TwistThetaCommonChartMesh (rightMesh)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryStripResidual (degree residual residual_length residual_evaluation)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedDegree storedLogCap storedPolynomials stored_lengths)
open TwistThetaRightGammaPolynomial (compactGammaPolynomial compact_gamma_length)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def storedGamma (t z h C : PTm n) : PTm n :=
  let J := uniformSchedule t z h C
  let W := rightMesh t (meshFactor t (coefficientCutoff t)) J.meshDemand J.eulerPanels
  compactGammaPolynomial J.columns W J.lowerTimeDenominator J.upperTime J.timeDenominator
    one J.rowClock z (radius h+one) (storedLogCap t J) J.rowClock

theorem gamma_length (t z h C : PTm n) :
    Γ ⊢[PRAAx] length (storedGamma t z h C) ≐ succ (storedDegree t z h C) :=
  compact_gamma_length _ _ _ _ _ _ _ _ _ _ _

def storedResidual (d t z h C : PTm n) : PTm n :=
  let P := storedPolynomials d t z h C
  let m := storedDegree t z h C
  residual P.1 P.2 (storedGamma t z h C) m m m

theorem stored_residual_length (d t z h C : PTm n) :
    let m := storedDegree t z h C
    Γ ⊢[PRAAx] length (storedResidual d t z h C) ≐ succ (degree m m m) := by
  intro m
  exact residual_length _ _ _ _ _ _

theorem stored_residual_at (d t z h C point : PTm n) :
    let P := storedPolynomials d t z h C
    let G := evaluate (storedGamma t z h C) point
    Γ ⊢[PRAAx] evaluate (storedResidual d t z h C) point ≐
      qsub (qmul (evaluate P.1 point) (evaluate P.2 point)) (qmul G G) := by
  intro P G
  ipra_rcases (stored_lengths (Γ := Γ) d t z h C) as ⟨hF, hM⟩
  exact residual_evaluation _ _ _ _ _ _ point hF hM (gamma_length t z h C)

#print axioms stored_residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredResidual
