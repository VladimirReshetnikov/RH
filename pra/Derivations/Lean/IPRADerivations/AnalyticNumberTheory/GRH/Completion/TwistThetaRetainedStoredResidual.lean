import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStripResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGammaPolynomial

/-! The primitive theta, its mollifier, and the corresponding parity's
Gamma polynomial have the same finite degree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianAffineExponentialFold (polynomial_fold_length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (qsub)
open TwistThetaCommonChartMesh (rightMesh)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryStripResidual (degree residual residual_length residual_evaluation)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedDegree storedLogCap)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaRetainedStoredRight (storedPolynomials)
open TwistThetaRightGammaPolynomial (compactGammaPolynomial compact_gamma_length)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def storedGamma (j t z Y C : PTm n) : PTm n :=
  let J := uniformSchedule t z Y C
  let W := rightMesh t (meshFactor t (coefficientCutoff t)) J.meshDemand J.eulerPanels
  compactGammaPolynomial J.columns W J.lowerTimeDenominator J.upperTime J.timeDenominator
    j J.rowClock z (radius Y+one) (storedLogCap t J) J.rowClock

theorem gamma_length (j t z Y C : PTm n) :
    Γ ⊢[PRAAx] length (storedGamma j t z Y C) ≐ succ (storedDegree t z Y C) :=
  compact_gamma_length _ _ _ _ _ _ _ _ _ _ _

theorem stored_lengths (d Q o s t z Y C : PTm n) :
    let P := storedPolynomials d Q o s t z Y C
    let L := succ (storedDegree t z Y C)
    Γ ⊢[PRAAx] (length P.1 ≐ L) ⋏ (length P.2 ≐ L) := by
  intro P L
  exact .andI (polynomial_fold_length _ _ _ _) (polynomial_fold_length _ _ _ _)

def storedResidual (d Q o s t z Y C : PTm n) : PTm n :=
  let P := storedPolynomials d Q o s t z Y C
  let m := storedDegree t z Y C
  residual P.1 P.2 (storedGamma (thetaParity Q o) t z Y C) m m m

theorem stored_residual_length (d Q o s t z Y C : PTm n) :
    let m := storedDegree t z Y C
    Γ ⊢[PRAAx] length (storedResidual d Q o s t z Y C) ≐ succ (degree m m m) :=
  residual_length _ _ _ _ _ _

theorem stored_residual_at (d Q o s t z Y C point : PTm n) :
    let P := storedPolynomials d Q o s t z Y C
    let G := evaluate (storedGamma (thetaParity Q o) t z Y C) point
    Γ ⊢[PRAAx] evaluate (storedResidual d Q o s t z Y C) point ≐
      qsub (qmul (evaluate P.1 point) (evaluate P.2 point)) (qmul G G) := by
  intro P G
  have lens := stored_lengths (Γ := Γ) d Q o s t z Y C
  exact residual_evaluation _ _ _ _ _ _ point lens.andE₁ lens.andE₂ (gamma_length (thetaParity Q o) t z Y C)

#print axioms stored_residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedStoredResidual
