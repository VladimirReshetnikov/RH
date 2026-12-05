import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealSieveBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftMargin
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical

/-! Real critical-strip lower bounds for the prescribed raw principal
sample at every prime modulus, including the original binary clock. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealPrimeMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (phi_prime)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalHorner (positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower)
open PrincipalTaylorPoleCorrection (mean boundaryValue)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open ComplexQuarticVariation (weightedPhase)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At every positive prime-aligned cutoff, the actual real Gaussian
sample has magnitude at least 1/16 on [1/2,1] after paying the stated
integer rounding budget. -/
theorem raw_lower (J q L K p a b tp tn den : PTm n) (primeQ : Γ ⊢[PRAAx] prime q)
    (hL : Γ ⊢[PRAAx] le one L) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den) (real : Γ ⊢[PRAAx] tp ≐ tn)
    (clock : Γ ⊢[PRAAx] le (num 128*((q*L)*(q*L))) (unit K)) :
    Γ ⊢[PRAAx] lower (rawCorrected (q*L) q K p a b tp tn den (anchor J) (centeredQuery J a b tp tn den)) one (num 16) := by
  let D := unit K
  let H := q*L
  let V := rootWeight K a b H
  let r := monus q one*L*V
  let s := weightedPhase K p a b tp tn den H
  have hq2 : Γ ⊢[PRAAx] le two q := primeQ.andE₁
  have hq := le_trans Common.one_le_two hq2
  have hb := le_trans ha hab
  have hp := unit_positive (Γ := Γ) K
  have dens : Γ ⊢[PRAAx] mean q ≐ radiusPoint (monus q one) q := radius_congr (phi_prime primeQ) (.eqRefl _)
  have wei := PrincipalRealAxisHead.real_weight K p a b tp tn den H hd real
  have inner := (qmul_congr (.eqRefl (radiusPoint H one)) wei).eqTrans
    ((radius_multiply H one V D (le_refl one) hp).eqTrans (radius_congr (.eqRefl _) (one_mul _)))
  have reduce : Γ ⊢[PRAAx] boundaryValue q H s ≐ radiusPoint r D :=
    (qmul_congr dens inner).eqTrans ((radius_multiply (monus q one) q (H*V) D hq hp).eqTrans
      ((radius_congr (by dsimp only [r,H]; ipra_ring) (mul_comm q D)).eqTrans (radius_rescale r D q hp hq)))
  have edge := reduce.eqTrans ((radius_rescale r D b hp hb).eqSymm.eqTrans
    (radius_congr (by dsimp only [r]; ipra_ring : Γ ⊢[PRAAx] r*b ≐ b*monus q one*L*V) (mul_comm D b)))
  exact PrincipalRealLeftMargin.of_numerator J H q K p a b tp tn den _ (num 16) hq hb hd
    (Common.one_le_succ _) real hab (PrincipalRealSieveBudget.numerator K a b q L ha hab half hq2 hL clock) edge

/-- The actual binary sampling precision pays the boundary rounding
budget at every strict-left positive rational, independently of modulus. -/
theorem rounding_budget (q J L a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (left : Γ ⊢[PRAAx] lt a b) :
    let k := PrincipalTaylorPrescribedBudget.prescribedStage q J L
    let s := PrincipalTaylorPrescribedAgreement.workingPrecision q J (CountedDiskPrincipalMeshComparator.precision q J L)
    let t := PrincipalTaylorPrescribedBudget.activeShell q J s k
    let N := RawCharacterPrunedSampling.shortCutoff q t
    let B := GaussianRootSchedule.binaryLength q+two*t
    let P := RawCharacterPrunedSampling.inputPrecision s N
    let K := PrincipalTaylorOuterRows.samplingClock q J k B P b
    Γ ⊢[PRAAx] le (num 128*(N*N)) (unit K) := by
  intro k s t N B P K
  let m := CountedDiskPrincipalMeshBudget.meshExponent q J L
  let x := GaussianRootSchedule.binaryLength N
  let T := RawCharacterCommonTaylorRow.observationClockAtRadius P B (anchor J) (QuarticTaylorBudgets.termCountFor q J k)
  have b2 : Γ ⊢[PRAAx] le two b := le_trans (Common.succ_le_succ ha) left
  have spos : Γ ⊢[PRAAx] le (num 3) s := by
    let F := GaussianRootSchedule.binaryLength (PrincipalTaylorOuterAgreement.comparisonCost q (anchor J))
    change Γ ⊢[PRAAx] le (num 3) (succ m+two+F)
    ipra_le sl (zero_le m)+sl (zero_le F)
  have tp : Γ ⊢[PRAAx] le P T := le_trans (le_add_right _ _) (le_add_right _ _)
  have bclock : Γ ⊢[PRAAx] le (two*P) (T*b) := le_trans (mul_le_mul_left two tp)
    (le_congr (mul_comm T two) (.eqRefl _) (mul_le_mul_left T b2))
  have pre : Γ ⊢[PRAAx] le (num 6+two*x) (two*P) := by
    change Γ ⊢[PRAAx] le (num 6+two*x) (two*(s+x))
    ipra_le 2*sl spos
  have due : Γ ⊢[PRAAx] le (num 7+two*x) K := le_trans
    (le_congr (by ipra_ring) (.eqRefl _) (Common.succ_le_succ (le_trans pre bclock))) (le_add_right _ _)
  have n := (GaussianRootSchedule.binary_length_correct (Γ := Γ) N).andE₁
  have e : Γ ⊢[PRAAx] num 128*(unit x*unit x) ≐ unit (num 7+two*x) :=
    ((congrMul (pw_numeral 2 7).eqSymm (pw_add two x x).eqSymm).eqTrans (pw_add two _ _).eqSymm).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _))
  exact le_trans (le_congr (.eqRefl _) e (mul_le_mul_left (num 128) (Common.mul_le_mul n n)))
    (GaussianExponentialReference.unit_monotone due)

/-- The original corrected raw report at every prime modulus and purely
real abscissa in [1/2,1) already pays the entire finite rounding budget. -/
theorem scheduled_lower (q J L a b tp tn : PTm n) (primeQ : Γ ⊢[PRAAx] prime q)
    (ha : Γ ⊢[PRAAx] le one a) (left : Γ ⊢[PRAAx] lt a b) (half : Γ ⊢[PRAAx] le b (two*a))
    (real : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] lower (CountedDiskPrincipalMeshComparator.rawSample q J L a b tp tn b) one (num 16) := by
  let k := PrincipalTaylorPrescribedBudget.prescribedStage q J L
  let s := PrincipalTaylorPrescribedAgreement.workingPrecision q J (CountedDiskPrincipalMeshComparator.precision q J L)
  let t := PrincipalTaylorPrescribedBudget.activeShell q J s k
  let N := RawCharacterPrunedSampling.shortCutoff q t
  let B := GaussianRootSchedule.binaryLength q+two*t
  let P := RawCharacterPrunedSampling.inputPrecision s N
  let K := PrincipalTaylorOuterRows.samplingClock q J k B P b
  have hb := le_trans ha (le_of_lt left)
  exact raw_lower J q _ K P a b _ _ b primeQ (unit_positive _) ha (le_of_lt left) half hb real
    (rounding_budget q J L a b ha left)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealPrimeMargin
