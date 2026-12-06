import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntrySchedule

/-! Lift the exact fixed vertex clocks and observation input through a bounded row binder. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalMeshEntryTransport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded subst_qsub)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRootSchedule (subst_binaryLength)
open PrimeRemainderDirectTwistedColumn (twistCost)
open PrimeRemainderDirectTwistedFubini (subst_parameters)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderRationalActiveFold (observedInput observedRows)
open PrimeRemainderRationalActiveFoldTerminal (entryInput entryRows subst_entryInput)
open PrimeRemainderRationalActiveMeshEntry (terminal_free_entry_on_mesh)
open PrimeRemainderRationalEntrySchedule (coarseEntryPrice entryError rootPrice)
open PrimeRemainderRationalRateGap (coarseGap nodeGapCost)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (subst_weightData)
open RetainedCharacterColumnCancellation (relativeColumnPrecision subst_relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

theorem shift_node_gap (A i : PTm n) :
    Syn.shift (nodeGapCost A i) = nodeGapCost (Syn.shift A) (Syn.shift i) := by
  let a := Syn.shift A
  let j := Syn.shift i
  change Syn.shift ((i*(i*(two*A)))*(num 3*A*A+A+A)+i*(num 3*A*A+A)) =
    (j*(j*(two*a)))*(num 3*a*a+a+a)+j*(num 3*a*a+a)
  simp only [a,j,Syn.shift,PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

theorem shift_coarseEntryPrice (A Q i H e : PTm n) :
    Syn.shift (coarseEntryPrice A Q i H e) =
      coarseEntryPrice (Syn.shift A) (Syn.shift Q) (Syn.shift i) (Syn.shift H) (Syn.shift e) := by
  unfold coarseEntryPrice
  change Syn.subst _ _ = _
  simp only [PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,pw,subst_ap2,subst_unit]
  rw [show Syn.subst (fun k => var k.succ) (nodeGapCost A i) = nodeGapCost (Syn.shift A) (Syn.shift i)
    from shift_node_gap A i]
  rfl

theorem shift_twist_phase (d r : PTm n) :
    Syn.shift (twistPhaseClock d r) = twistPhaseClock (Syn.shift d) (Syn.shift r) := by
  simp only [Syn.shift,twistPhaseClock,subst_phasePrecisionFloor,CharacterHalfTurnReadback.halfTurnClock,
    RawExponentTableProgram.subst_totientT,CharacterCyclicRootMultiplication.cyclicProductBudget,
    CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
    CharacterRootQuarterFactors.separationFactor,CharacterRootQuarterProduct.fourthPowerBudget,
    CharacterRootQuarterSeparation.halfTurnDenominator,CharacterRootQuarterSeparation.halfTurnPrecision,
    subst_binaryLength,PTm.subst_num,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_ap2,pw]

theorem shift_observed_input (q d c l K b m : PTm n) :
    Syn.shift (observedInput q d c l K b m) = observedInput (Syn.shift q) (Syn.shift d)
      (Syn.shift c) (Syn.shift l) (Syn.shift K) (Syn.shift b) (Syn.shift m) := by
  simp only [observedInput,meanFactor,Syn.shift,subst_pairT,subst_qmul,subst_radiusPoint,PTm.subst_add,
    GaussianRationalReciprocal.subst_reciprocal,NonprincipalExponentCoefficient.subst_naturalPoint,
    LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi,subst_ap2,subst_parameters,subst_weightData]

theorem shift_entry_error (C : PTm n) : Syn.shift (entryError C) = entryError (Syn.shift C) := by
  simp only [entryError,twistCost,CharacterCyclicRootMultiplication.cyclicProductBudget,
    CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
    Syn.shift,subst_binaryLength,PTm.subst_num,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_ap2,pw]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalMeshEntryTransport
