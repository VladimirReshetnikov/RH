import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddMeshSchedule

/-! Substitution through the hypotheses of the odd Fourier comparison.
The residue can be bound after the common finite mesh has been fixed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddMeshSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootComplement (complementProductBudget)
open CharacterRootPhaseCutoffs (productBudget)
open GaussianCoefficientNameBounds (unit)
open GaussianCyclicRootChord (denominator reserve)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianFourierCofinalTransform (gridWithRatioPanels)
open GaussianFourierEnlargedSpatialBudget (enlargedGrid)
open GaussianFourierIntegerMesh (enlargedGridWithRatio)
open TwistThetaOddFejerFunding (head collar coefficientError modeFloor accuracyFloor panelFloor)
open TwistThetaOddPeriodizedCofinalFourier (grid)
open TwistThetaPeriodizedCofinalFourier (chart)
open TwistThetaPeriodizedSpatialPayment (enlargement stepCost clockCost)

variable {n : ℕ}

def cutoff (M a J c d x : PTm n) : PTm n := (grid M a J c d x).cutoff

ipra_subst cutoff [grid, enlargedGrid, enlargedGridWithRatio, gridWithRatioPanels]
ipra_subst head [unit]
ipra_subst collar [unit]
ipra_subst modeFloor [unit]
ipra_subst coefficientError
ipra_subst accuracyFloor [unit]
ipra_subst panelFloor [chart, gridWithRatioPanels, TwistThetaPeriodizedCofinalFourier.panelMultiplier,
  TwistThetaPeriodizedCofinalFourier.phaseClock, enlargement, stepCost, clockCost, sampleBound,
  GaussianNameRingLaws.three, TwistThetaFrozenSpatialQuadrature.cellBudget,
  TwistThetaWrappedFiniteFourierPhase.forwardBudget, CharacterRootConjugateComplement.conjugateBudget,
  complementProductBudget, productBudget]
ipra_subst TwistThetaFejerCofinalInputs.phaseAmount [reserve, denominator, sampleBound,
  CharacterRootConjugateComplement.innerProductBudget, CharacterCyclicRootMultiplication.cyclicProductBudget,
  GaussianCyclicRootChord.phaseDenominator, GaussianCyclicRootChord.budget,
  CharacterRootConjugateComplement.conjugateBudget, CharacterRootWrappedProduct.wrapBudget,
  complementProductBudget, productBudget]
ipra_subst TwistThetaOddFejerCofinal.precision [TwistThetaOddFejerFunding.phaseClock,
  TwistThetaFejerCofinalInputs.phaseClock, TwistThetaGaussParseval.subst_separation_precision,
  CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
ipra_subst RetainedCharacterDyadicRadius.phaseClock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddMeshSubstitution
