import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockSubstFine

/-!
# Substitution lemmas for the later stages and the centre of the source configuration

Continuation of `NearRowsBlockSubstFine`: the equation `(f a b)[σ] = f a[σ] b[σ]` for the remaining
term-level functions of `PrimeRemainderPairedSourceConfiguration.originalSource` that had no public
substitution lemma.

* `subst_fineIndex`, `subst_pairFineDenominator`: the fine denominator;
* `subst_horizonRatio`, `subst_chartPrimePrecision`, `subst_sharedRatio`,
  `subst_gridCutoffExponent`, `subst_entryPrecision`: the scan ratio, the cutoff exponent and the
  entry precision of `PrimeRemainderSharedSourceStages.stages`;
* `subst_laterLogClock`, `subst_laterHarmonicHorizon`: the logarithm clock, whose mesh is the
  harmonic mesh of the source, and the harmonic horizon;
* `subst_center`: the centre observation `PrimeRemainderCenterObservation.center`.

The centre pair stored by `PrimeRemainderCenterObservation.withCenterObservation` is the rounding
of the real part of the centre observation `z` to a denominator `F`. Its two parts are named here

  `centerPosValue z F = ⌊F · re(z)⁺ / den(z)⌋`,   `centerNegValue z F = ⌊F · re(z)⁻ / den(z)⌋`

(with `re(z)⁺`, `re(z)⁻` the two parts of the signed numerator `re (rawGaussian z)` and
`den(z) = rawDen z`), and `subst_centerPosValue`, `subst_centerNegValue` are their substitution
lemmas. `NearRowsBlockTower.center_pos_read`, `center_neg_read` identify them with the stored
centre parts.

All statements are equalities of terms. There are no derivations and no hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockSubstStages

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GammaEulerConstantName (mesh subst_mesh)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalL1 (rawDen rawGaussian)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open NearRowsBlockSubstFine
open PrimeRemainderCenterObservation (center)
open PrimeRemainderChartCutoffGrowth (cutoffCoefficient)
open PrimeRemainderChartProgramReadback (subst_uniformCenterCap)
open PrimeRemainderDyadicScanClock (fineIndex)
open PrimeRemainderPairFineClock (chosenRowError pairFineDenominator)
open PrimeRemainderRationalEntrySchedule (entryError entryPrecision)
open PrimeRemainderSharedEulerClocks (laterHarmonicHorizon laterLogClock)
open PrimeRemainderSharedScanSchedule (chartPrimePrecision sharedRatio sharedTarget)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderZerothGridSchedule (horizonRatio)

variable {n m : ℕ}

theorem subst_fineIndex (σ : Fin n → PTm m) (a K W B e E C extra : PTm n) :
    Syn.subst σ (fineIndex a K W B e E C extra) =
      fineIndex (Syn.subst σ a) (Syn.subst σ K) (Syn.subst σ W) (Syn.subst σ B) (Syn.subst σ e)
        (Syn.subst σ E) (Syn.subst σ C) (Syn.subst σ extra) := by
  simp [fineIndex, subst_paidFineIndex, subst_scanCoefficient, PTm.subst_num]

theorem subst_pairFineDenominator (σ : Fin n → PTm m) (q r d J a K ext extra : PTm n) :
    Syn.subst σ (pairFineDenominator q r d J a K ext extra) =
      pairFineDenominator (Syn.subst σ q) (Syn.subst σ r) (Syn.subst σ d) (Syn.subst σ J)
        (Syn.subst σ a) (Syn.subst σ K) (Syn.subst σ ext) (Syn.subst σ extra) := by
  let body {k : ℕ} (q r d J a K ext extra : PTm k) : PTm k :=
    unit (fineIndex a K (cap q d J+cap r d J) (ext+(cutoffCoefficient q a+cutoffCoefficient r a))
      (PrimeRemainderChartCutoffGrowth.cutoffExponent a K)
      (chosenRowError q d J (pw a (num 3)) K+chosenRowError r d J (pw a (num 3)) K)
      (cap q d J+cap r d J) extra)
  change Syn.subst σ (body q r d J a K ext extra) =
    body (Syn.subst σ q) (Syn.subst σ r) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ a)
      (Syn.subst σ K) (Syn.subst σ ext) (Syn.subst σ extra)
  simp [body, subst_unit, subst_fineIndex, subst_uniformCenterCap, subst_cutoffCoefficient,
    subst_chartCutoffExponent, subst_chosenRowError, PTm.subst_num]

theorem subst_horizonRatio (σ : Fin n → PTm m) (A r target : PTm n) :
    Syn.subst σ (horizonRatio A r target) =
      horizonRatio (Syn.subst σ A) (Syn.subst σ r) (Syn.subst σ target) := by
  let body {k : ℕ} (A r target : PTm k) : PTm k :=
    two*(r+binaryLength (num 40*succ A)+binaryLength target)
  change Syn.subst σ (body A r target) = body (Syn.subst σ A) (Syn.subst σ r) (Syn.subst σ target)
  simp [body, subst_binaryLength, PTm.subst_num]

theorem subst_chartPrimePrecision (σ : Fin n → PTm m) (A D : PTm n) :
    Syn.subst σ (chartPrimePrecision A D) =
      chartPrimePrecision (Syn.subst σ A) (Syn.subst σ D) := by
  simp [chartPrimePrecision, subst_binaryLength]

theorem subst_sharedRatio (σ : Fin n → PTm m) (A W D demand : PTm n) :
    Syn.subst σ (sharedRatio A W D demand) =
      sharedRatio (Syn.subst σ A) (Syn.subst σ W) (Syn.subst σ D) (Syn.subst σ demand) := by
  simp [sharedRatio, sharedTarget, subst_chartPrimePrecision,
    PrimeRemainderMeshChargePayment.chargeTarget, subst_horizonRatio, PTm.subst_num]

theorem subst_gridCutoffExponent (σ : Fin n → PTm m) (b R : PTm n) :
    Syn.subst σ (PrimeRemainderZerothGridSchedule.cutoffExponent b R) =
      PrimeRemainderZerothGridSchedule.cutoffExponent (Syn.subst σ b) (Syn.subst σ R) := by
  simp [PrimeRemainderZerothGridSchedule.cutoffExponent, PTm.subst_num]

theorem subst_entryPrecision (σ : Fin n → PTm m) (r C : PTm n) :
    Syn.subst σ (entryPrecision r C) = entryPrecision (Syn.subst σ r) (Syn.subst σ C) := by
  simp [entryPrecision, entryError, PrimeRemainderDirectTwistedColumn.twistCost,
    CharacterCyclicRootMultiplication.cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
    CharacterRootPhaseCutoffs.productBudget, subst_binaryLength, PTm.subst_num]

theorem subst_laterLogClock (σ : Fin n → PTm m) (q d a Q X u e pMin : PTm n) :
    Syn.subst σ (laterLogClock q d a Q X u e pMin) =
      laterLogClock (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ a) (Syn.subst σ Q)
        (Syn.subst σ X) (Syn.subst σ u) (Syn.subst σ e) (Syn.subst σ pMin) := by
  simp only [laterLogClock, PrimeRemainderFixedGapMesh.logClock,
    RetainedVaryingEulerLogRecurrence.subst_namedClock,
    PrincipalRightVaryingMomentName.subst_momentClock,
    PrimeRemainderLocalMeshOperands.subst_meshBase,
    RetainedCharacterColumnCancellation.subst_relativeColumnPrecision,
    PrimeRemainderLegendreSampleReadback.twistPhaseClock,
    CharacterRootPhaseCutoffs.subst_phasePrecisionFloor, CharacterHalfTurnReadback.halfTurnClock,
    RawExponentTableProgram.subst_totientT, CharacterCyclicRootMultiplication.cyclicProductBudget,
    CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget,
    CharacterRootQuarterFactors.separationFactor, CharacterRootQuarterProduct.fourthPowerBudget,
    CharacterRootQuarterSeparation.halfTurnDenominator,
    CharacterRootQuarterSeparation.halfTurnPrecision, subst_binaryLength, PTm.subst_num,
    PTm.subst_mul, PTm.subst_add, PTm.subst_succ, PTm.subst_zero, subst_ap2, pw]

theorem subst_laterHarmonicHorizon (σ : Fin n → PTm m) (p S C D LMin : PTm n) :
    Syn.subst σ (laterHarmonicHorizon p S C D LMin) =
      laterHarmonicHorizon (Syn.subst σ p) (Syn.subst σ S) (Syn.subst σ C) (Syn.subst σ D)
        (Syn.subst σ LMin) := by
  simp only [laterHarmonicHorizon, subst_mesh, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
    PTm.subst_zero, pw, subst_ap2]

theorem subst_center (σ : Fin n → PTm m) (s q d J T : PTm n) :
    Syn.subst σ (center s q d J T) =
      center (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ T) := by
  simp [center]

/-- The positive part of the centre observation `z` rounded to the denominator `F`. -/
def centerPosValue (z F : PTm n) : PTm n := quo (F*(re (rawGaussian z)).pos) (rawDen z)

/-- The negative part of the centre observation `z` rounded to the denominator `F`. -/
def centerNegValue (z F : PTm n) : PTm n := quo (F*(re (rawGaussian z)).neg) (rawDen z)

theorem subst_centerPosValue (σ : Fin n → PTm m) (z F : PTm n) :
    Syn.subst σ (centerPosValue z F) = centerPosValue (Syn.subst σ z) (Syn.subst σ F) := by
  have e : (re (rawGaussian z)).subst σ = re (rawGaussian (Syn.subst σ z)) := by
    simp only [ComplexLogarithmRemainder.subst_re, GaussianRationalL1.subst_rawGaussian]
  have h : Syn.subst σ (re (rawGaussian z)).pos = (re (rawGaussian (Syn.subst σ z))).pos :=
    congrArg ZT.pos e
  simp only [centerPosValue, subst_ap2, PTm.subst_mul, GaussianRationalL1.subst_rawDen, h]

theorem subst_centerNegValue (σ : Fin n → PTm m) (z F : PTm n) :
    Syn.subst σ (centerNegValue z F) = centerNegValue (Syn.subst σ z) (Syn.subst σ F) := by
  have e : (re (rawGaussian z)).subst σ = re (rawGaussian (Syn.subst σ z)) := by
    simp only [ComplexLogarithmRemainder.subst_re, GaussianRationalL1.subst_rawGaussian]
  have h : Syn.subst σ (re (rawGaussian z)).neg = (re (rawGaussian (Syn.subst σ z))).neg :=
    congrArg ZT.neg e
  simp only [centerNegValue, subst_ap2, PTm.subst_mul, GaussianRationalL1.subst_rawDen, h]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockSubstStages
