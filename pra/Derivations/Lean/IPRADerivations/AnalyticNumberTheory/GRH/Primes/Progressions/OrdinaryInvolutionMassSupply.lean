import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerScheduledCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPrincipalBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrincipalLogContradiction

/-! A prescribed cap on the Gaussian prime mass of the ordinary twist
class is exceeded at a primitive recursive cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 1024

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionMassSupply

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianCoefficientNameBounds (unit subst_unit)
open GeneratedExponentTables (count subst_count)
open FactorialLevelEulerProduct (subst_modulus)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open CharacterHalfTurnReadback (halfTurnClock)
open RawExponentTableProgram (totientT)
open RetainedCharacterColumnCancellation (columnPrecision)
open CountedDiskMercatorRadialTelescope (logSample)
open PrimeWindowNearOneRawBound (growthRadius growthCap)
open PrimeWindowFixedConductorGuard (threshold)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionPrimeSignSum (classPrimeSum)
open OrdinaryInvolutionPrincipalBound (principalBudget principal_log_bounded)
open OrdinaryEulerScheduledCorrection
  (commonRoot subst_commonRoot retained_correction_bound principal_correction_bound)
open OrdinaryEulerCorrectionUniform (correctionBudget)
open OrdinaryEulerPrimeCutoff (primeLinearSum subst_primeLinearSum)
open OrdinaryRealLLogBounds (logCap)
open OrdinaryPrincipalRealLSchedule (rawStage phaseClock rootClock)
open OrdinaryPrincipalLogContradiction (pole_vs_bound)
open PrincipalTaylorCommonRowError (rawHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev J : PTm n := zero
private def X : PTm n := succ (threshold modulus J)
private def r : PTm n := OrdinaryRetainedRealLBound.rawClock modulus X+num 16
private def retainedCap : PTm n := correctionBudget+logCap (growthCap modulus one) (two*X)

private def depth (A : PTm n) := principalBudget A retainedCap correctionBudget+num 5

def denominator (A : PTm n) : PTm n :=
  X+growthRadius modulus one+collarScale modulus J+two*poleDenominator modulus*unit (depth A)+one

private def retainedMinimum (B : PTm n) :=
  RawCharacterFractionalLogTail.stage (RawCharacterFractionalLogName.tailIndex r zero B) zero B

def primeCutoff (A : PTm n) : PTm n :=
  modulus+PrincipalFactorialEulerAccuracy.minimum r (denominator A)+retainedMinimum (denominator A)

private def phase (t : PTm n) :=
  phasePrecisionFloor t+RetainedCharacterDyadicRadius.phaseClock zero+
    halfTurnClock (totientT modulus) t+phasePrecisionFloor (columnPrecision modulus t)

private def logClock (A M : PTm n) := binaryLength (succ (FactorialLevelEulerProduct.modulus modulus M)+succ (depth A))

/-- The real Euler weight clock is determined after the cutoff is fixed. -/
def weightClock (A : PTm n) := commonRoot r (primeCutoff A)

def classMass (A : PTm n) : PTm n :=
  let B := denominator A
  classPrimeSum (primeCutoff A) (weightClock A) (B+one) B

private theorem subst_fixed_threshold {m : ℕ} (σ : Fin n → PTm m) (q J₀ : PTm n) :
    Syn.subst σ (threshold q J₀) = threshold (Syn.subst σ q) (Syn.subst σ J₀) := by
  simp [threshold, PrimeWindowRealFixedConductor.valueDen, PrimeWindowRealFixedConductor.radiusDen,
    PrimeWindowRealFixedConductor.quotientCap, RetainedTaylorValueLipschitz.cap,
    RetainedTaylorUniformDerivativeBound.subst_derivativeCap, RetainedTaylorDegreeBudget.subst_magnitude,
    RetainedTaylorDegreeBudget.subst_outerNumerator, PrimeWindowNonrealNewmanGuard.threshold,
    PrimeWindowNonrealNewmanGuard.comparisonCap, PrimeWindowNonrealNewmanGuard.squareCap,
    NonrealEulerCenterPayment.requiredDenominator, PrimeWindowNearOneDerivativeBound.derivativeCap,
    PrimeWindowNearOneDerivativeBound.subst_inverseRadius, PrimeWindowNearOneDerivativeBound.subst_valueCap, pw]

private theorem retained_all (p r₀ M q J₀ B X₀ c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hqM : Γ ⊢[PRAAx] le q M)
    (hX : Γ ⊢[PRAAx] le one X₀) (hT : Γ ⊢[PRAAx] le (threshold q J₀) X₀)
    (hXB : Γ ⊢[PRAAx] le X₀ B) (hg : Γ ⊢[PRAAx] le (growthRadius q one) B)
    (hr : Γ ⊢[PRAAx] le (OrdinaryRetainedRealLBound.rawClock q X₀+num 16) r₀)
    (hM : Γ ⊢[PRAAx] le (RawCharacterFractionalLogTail.stage (RawCharacterFractionalLogName.tailIndex r₀ zero B) zero B) M)
    (hp : Γ ⊢[PRAAx] le (succ (FactorialLevelEulerProduct.modulus q M)) (unit p))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (commonRoot r₀ M)) c) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count q)) ⟶
      bounded (primeLinearSum (Syn.shift q) (var 0) (Syn.shift c) (Syn.shift (commonRoot r₀ M))
        (Syn.shift (B+one)) (Syn.shift B) (Syn.shift M))
        (Syn.shift (correctionBudget+logCap (growthCap q one) (two*X₀))) (Syn.shift (one : PTm n))) := by
  ipra_enter [ho] with [hq, hqM, hX, hT, hXB, hg, hr, hM, hp, hc]
    using [subst_count, subst_modulus, subst_unit, subst_phasePrecisionFloor, subst_commonRoot, subst_fixed_threshold,
      RawCharacterFractionalLogTail.subst_stage, RawCharacterFractionalLogName.subst_tailIndex,
      growthRadius, growthCap, PrimeWindowNearOneHeadScale.subst_headLogBudget, logCap,
      correctionBudget, CharacterRootPhaseCutoffs.productBudget,
      OrdinaryRetainedRealLBound.rawClock, RawCharacterPrunedSampling.subst_stridedComparisonCost,
      subst_binaryLength]
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  have bound := retained_correction_bound (sh p) (sh r₀) (sh q) (sh M) i (sh J₀) (sh B) (sh X₀) (sh c)
    hq ho hqM hX hT hXB hg hr hM hp hc
  have e := succ_eq_add_one (Γ := lt i (count (sh q)) :: Γ.map Fm.shift) (sh B)
  let Δ := lt i (count (sh q)) :: Γ.map Fm.shift
  have sumEq : Δ ⊢[PRAAx] primeLinearSum (sh q) i (sh c) (commonRoot (sh r₀) (sh M)) (succ (sh B)) (sh B) (sh M) ≐
      primeLinearSum (sh q) i (sh c) (commonRoot (sh r₀) (sh M)) (sh B+one) (sh B) (sh M) := by
    ipra_congr (primeLinearSum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, e, .eqRefl _, .eqRefl _] using [subst_primeLinearSum]
  exact GaussianRationalReciprocal.bound_congr sumEq (.eqRefl _) (.eqRefl _) bound

/-- Each prescribed natural cap is exceeded by the actual weighted
progression sum at its explicit finite cutoff. -/
theorem class_mass_exceeds (A : PTm n) : Γ ⊢[PRAAx] neg (bounded (classMass A) A one) := by
  ipra_enter [cap]
  let Δ := bounded (classMass A) A one :: Γ
  let B := denominator A
  let M := primeCutoff A
  let t := commonRoot r M
  let p := logClock A M
  let c := phase t
  let K := rootClock r modulus J M B+t
  let m := depth A
  let W := rawHead (GaussianDyadicRowTail.cutoff B (rawStage r modulus M B)) modulus K
    (phaseClock r modulus J M B) (B+one) B zero zero B
  let w := logSample p W
  have hq : Δ ⊢[PRAAx] le one (modulus : PTm n) := by unfold modulus; ipra_le!
  have hqM : Δ ⊢[PRAAx] le modulus M := by dsimp only [M, primeCutoff]; ipra_le!
  have hX : Δ ⊢[PRAAx] le one (X : PTm n) := Common.one_le_succ _
  have hT : Δ ⊢[PRAAx] le (threshold modulus J) (X : PTm n) := LeanProofs.IPRA.le_succ_self _
  have hXB : Δ ⊢[PRAAx] le X B := by dsimp only [B, denominator]; ipra_le!
  have hg : Δ ⊢[PRAAx] le (growthRadius modulus one) B := by dsimp only [B, denominator]; ipra_le!
  have hNear : Δ ⊢[PRAAx] le (collarScale modulus J) B := by dsimp only [B, denominator]; ipra_le!
  have hLarge : Δ ⊢[PRAAx] le (two*poleDenominator modulus*unit m) B := by dsimp only [B, m, denominator]; ipra_le!
  have hRet : Δ ⊢[PRAAx] le (retainedMinimum B) M := by dsimp only [M, B, primeCutoff]; ipra_le!
  have hPrin : Δ ⊢[PRAAx] le (PrincipalFactorialEulerAccuracy.minimum r B) M := by
    dsimp only [M, B, primeCutoff]; ipra_le!
  have hB := le_trans hX hXB
  have hr : Δ ⊢[PRAAx] le two (r : PTm n) := by dsimp only [r]; ipra_le!
  have hPrec : Δ ⊢[PRAAx] le (succ (FactorialLevelEulerProduct.modulus modulus M)) (unit p) :=
    le_trans (le_add_right _ _) (binary_length_correct _).andE₁
  have hLog : Δ ⊢[PRAAx] le (succ m) (unit p) := le_trans (le_add_left _ _) (binary_length_correct _).andE₁
  have hSign : Δ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c := by dsimp only [c, phase]; ipra_le!
  have hColumn : Δ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision modulus t)) c := by
    dsimp only [c, phase]; ipra_le!
  have hPhase : Δ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c := by
    dsimp only [c, phase]; ipra_le!
  have hRetiming : Δ ⊢[PRAAx] le (phasePrecisionFloor t) c := by dsimp only [c, phase]; ipra_le!
  have hCutoff : Δ ⊢[PRAAx] le M (unit t) := le_trans (LeanProofs.IPRA.le_succ_self _)
    (le_trans (binary_length_correct (succ M)).andE₁
      (GaussianExponentialReference.unit_monotone (le_add_left (binaryLength (succ M)) r)))
  have ret : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count modulus)) ⟶
      bounded (primeLinearSum modulus (var 0) (Syn.shift c) (Syn.shift t)
        (Syn.shift (B+one)) (Syn.shift B) (Syn.shift M)) (Syn.shift retainedCap) (Syn.shift (one : PTm n))) := by
    simpa only [Syn.shift, modulus, PTm.subst_num, t, retainedCap] using
      retained_all p r M modulus J B X c hq hqM hX hT hXB hg (le_refl _) hRet hPrec hRetiming
  have hCap : Δ ⊢[PRAAx] bounded (classPrimeSum M t (B+one) B) A one := by
    simpa only [Δ, classMass, weightClock, M, t, B] using cap
  have principal := principal_correction_bound p r modulus M J B m c K hq hqM hB hNear hLarge hPrin hr
    (le_add_right _ _) (le_add_left _ _) hPrec
  have hW : Δ ⊢[PRAAx] GaussianRationalHorner.canonical w := GaussianPositiveRationalLogarithm.sample_canonical _ _ _
  have upper := principal_log_bounded M t (B+one) B c t w A retainedCap correctionBudget hB (le_add_right _ _)
    hCutoff hPhase hSign hColumn hCap ret principal.andE₂ hW
  have falseBound := pole_vs_bound p m w (principalBudget A retainedCap correctionBudget) hLog principal.andE₁ upper
  have tooLarge : Δ ⊢[PRAAx] lt (principalBudget A retainedCap correctionBudget+num 4) m := by
    dsimp only [m, depth]; ipra_le!
  exact LeanProofs.IPRA.lt_irrefl _ _ (LeanProofs.IPRA.lt_of_lt_of_le tooLarge falseBound)

#print axioms class_mass_exceeds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionMassSupply
