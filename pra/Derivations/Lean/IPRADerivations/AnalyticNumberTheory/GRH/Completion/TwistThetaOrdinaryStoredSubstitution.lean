import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredMellinBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredResidual

/-! Substitution through the exact ordinary stored polynomial programs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaOrdinaryRightMeshSchedule (Schedule scheduleOnWindow accuracyDenominator cutoffDemand)
open TwistThetaOrdinaryStoredResidual (storedGamma storedResidual)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime uniformSchedule storedLogCap storedDegree storedPolynomials)
open TwistThetaOrdinaryStoredMellinBounds (storedPlainPrefix)

variable {n m : ℕ}

private def substSchedule (σ : Fin n → PTm m) (J : Schedule n) : Schedule m :=
  ⟨Syn.subst σ J.accuracyDenominator, Syn.subst σ J.gammaPrecision, Syn.subst σ J.columns,
    Syn.subst σ J.lowerTimeDenominator, Syn.subst σ J.upperTime, Syn.subst σ J.frozenPiClock,
    Syn.subst σ J.eulerPanels, Syn.subst σ J.meshDemand, Syn.subst σ J.detectorRefinement,
    Syn.subst σ J.timeDenominator, Syn.subst σ J.rowClock, Syn.subst σ J.characterPrecision,
    Syn.subst σ J.characterClock⟩

ipra_subst TwistThetaTruncationGrid.coefficientCutoff
ipra_subst TwistThetaRightCommonInterval.fineStart [Products.fact]
ipra_subst TwistThetaNativeReciprocalSchedule.tailScale
ipra_subst TwistThetaRightProductAssembly.productError
ipra_subst accuracyDenominator
ipra_subst TwistThetaGammaStripChart.radius
ipra_subst TwistThetaRightCutoffPayment.gridDemand
ipra_subst cutoffDemand
ipra_subst TwistThetaOrdinaryStripResidual.degree
ipra_subst TwistThetaOrdinaryStripResidual.residual
ipra_subst TwistThetaFineGammaFactor.rowClock [TwistThetaFineGammaFactor.referencePrecision,
  TwistThetaFrozenKernelUniformRows.rowError]
ipra_subst RetainedCharacterDyadicRadius.phaseClock

set_option maxHeartbeats 650000 in
private theorem subst_window (σ : Fin n → PTm m) (t z h E T k floor phase : PTm n) :
    substSchedule σ (scheduleOnWindow t z h E T k floor phase) =
      scheduleOnWindow (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ h) (Syn.subst σ E)
        (Syn.subst σ T) (Syn.subst σ k) (Syn.subst σ floor) (Syn.subst σ phase) := by
  simp [substSchedule, scheduleOnWindow, TwistThetaRightGridSchedule.commonClock,
    TwistThetaRightGridSchedule.meshDemand, TwistThetaOrdinaryRightGammaFactor.phaseClock,
    TwistThetaOrdinaryRightGammaFactor.eulerMesh, TwistThetaFineGammaFactor.referencePrecision,
    GaussianCompactRiemannName.mesh, GaussianCoefficientNameBounds.unit,
    TwistThetaNativeReciprocalSchedule.inverseClock, TwistThetaNativeReciprocalSchedule.convolutionError, TwistThetaGaussianShiftIdentity.piBound,
    TwistThetaOrdinaryRightGammaFactor.eulerLipschitz, pw, one, two]

ipra_subst TwistThetaRightGammaUniformWindow.scaleCap [GaussianExponentialInverseSamples.disk,
  TwistThetaGammaPiScale.exponentRadius]
ipra_subst TwistThetaRightGammaUniformWindow.gammaCap [GaussianGammaReciprocalInverse.lambdaDenominator]
ipra_subst TwistThetaRightGammaUniformWindow.inverseCapBound
ipra_subst TwistThetaRightGammaUniformWindow.compactCap [GaussianEulerCompactExhaustion.budget]
ipra_subst TwistThetaRightGammaUniformWindow.scaleClockCap [TwistThetaGammaPiScale.exponentRadius]
ipra_subst TwistThetaRightGammaUniformWindow.kernelClockCap
ipra_subst GaussianGammaIntegralCutoffs.height [GaussianGammaIntegralCutoffs.tailCoefficient]
ipra_subst TwistThetaGammaFrozenCompact.timeDenominator [TwistThetaGammaPiLog.piCap, GaussianGammaIntegralCutoffs.etaDen]
ipra_subst lowerTime [TwistThetaRightGammaUniformWindow.lowerEndpointCap, TwistThetaFineGammaFactor.referencePrecision]
ipra_subst upperTime [TwistThetaRightGammaUniformWindow.upperEndpointCap, TwistThetaFineGammaFactor.referencePrecision,
  GaussianGammaIntegralCutoffs.top]
ipra_subst TwistThetaRightGammaUniformWindow.frozenClockCap [TwistThetaFineGammaFactor.referencePrecision,
  TwistThetaGaussianFrozenDecay.frozenClock, TwistThetaGaussianShiftIdentity.piBound]
ipra_subst TwistThetaOrdinaryRightMeshPolynomial.originPolynomialError
ipra_subst TwistThetaStripMollifierPolynomialCap.approximationCost
ipra_subst TwistThetaCommonMellinChart.logCap
ipra_subst TwistThetaOrdinaryRightMeshPolynomial.sharedLogCap
ipra_subst TwistThetaMellinFrozenPower.cutoff
ipra_subst TwistThetaCommonMellinPolynomialGrid.originPolynomial [one]
ipra_subst TwistThetaRightGammaPolynomial.gammaSlice
ipra_subst TwistThetaRightGammaPolynomial.compactGammaPolynomial [one]

set_option maxHeartbeats 650000 in
private theorem subst_row_floor (σ : Fin n → PTm m) (t z h E T k C : PTm n) :
    Syn.subst σ (TwistThetaOrdinaryStoredRightProduct.polynomialRowFloor t z h E T k C) =
      TwistThetaOrdinaryStoredRightProduct.polynomialRowFloor (Syn.subst σ t) (Syn.subst σ z)
        (Syn.subst σ h) (Syn.subst σ E) (Syn.subst σ T) (Syn.subst σ k) (Syn.subst σ C) := by
  have chart := congrArg Schedule.timeDenominator (subst_window σ t z h E T k zero zero)
  simp [TwistThetaOrdinaryStoredRightProduct.polynomialRowFloor, substSchedule,
    TwistThetaPanelIntegralBound.panelPrecision, TwistThetaPanelSchedule.precision,
    TwistThetaTruncationGrid.rootScale, TwistThetaLeftMellinDetectorPolynomial.taylorPrecision,
    TwistThetaLeftMellinFineCells.thetaRadius, one] at chart ⊢
  rw [chart]

private theorem subst_uniform (σ : Fin n → PTm m) (t z h C : PTm n) :
    substSchedule σ (uniformSchedule t z h C) =
      uniformSchedule (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ h) (Syn.subst σ C) := by
  unfold uniformSchedule
  rw [subst_window]
  simp [subst_row_floor]

@[simp] private theorem subst_storedLogCap (σ : Fin n → PTm m) (t : PTm n) (J : Schedule n) :
    Syn.subst σ (storedLogCap t J) = storedLogCap (Syn.subst σ t) (substSchedule σ J) := by
  simp [storedLogCap, substSchedule]

@[simp] theorem subst_storedDegree (σ : Fin n → PTm m) (t z h C : PTm n) :
    Syn.subst σ (storedDegree t z h C) =
      storedDegree (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ h) (Syn.subst σ C) := by
  have chart := subst_uniform σ t z h C
  simp [storedDegree, ← chart, substSchedule, one]

@[simp] theorem subst_plainPolynomial (σ : Fin n → PTm m) (d t z h C : PTm n) :
    Syn.subst σ (storedPolynomials d t z h C).1 =
      (storedPolynomials (Syn.subst σ d) (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ h) (Syn.subst σ C)).1 := by
  have chart := subst_uniform σ t z h C
  simp [storedPolynomials, ← chart, substSchedule, one]

@[simp] theorem subst_mobiusPolynomial (σ : Fin n → PTm m) (d t z h C : PTm n) :
    Syn.subst σ (storedPolynomials d t z h C).2 =
      (storedPolynomials (Syn.subst σ d) (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ h) (Syn.subst σ C)).2 := by
  have chart := subst_uniform σ t z h C
  simp [storedPolynomials, ← chart, substSchedule, one]

@[simp] theorem subst_storedGamma (σ : Fin n → PTm m) (t z h C : PTm n) :
    Syn.subst σ (storedGamma t z h C) =
      storedGamma (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ h) (Syn.subst σ C) := by
  have chart := subst_uniform σ t z h C
  simp [storedGamma, ← chart, substSchedule, one]

@[simp] theorem subst_storedPlainPrefix (σ : Fin n → PTm m) (d t z h C : PTm n) :
    Syn.subst σ (storedPlainPrefix d t z h C) =
      storedPlainPrefix (Syn.subst σ d) (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ h) (Syn.subst σ C) := by
  have chart := subst_uniform σ t z h C
  simp [storedPlainPrefix, ← chart, substSchedule, one]

ipra_subst storedResidual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredSubstitution
