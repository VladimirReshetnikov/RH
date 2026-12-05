import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealPrimeMargin
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPowerReduction

/-! The original strict-left real comparator at every prime power.
The cutoff is aligned to the underlying prime while the square of that
full original cutoff pays for the integer rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealPrimePowerMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalRegularizedCofinalTail (subst_rawCorrected)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open QuarticTaylorCoefficientProgram (anchor)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cutoff_eq (H T q K p a b tp tn den A z : PTm n) (h : Γ ⊢[PRAAx] H ≐ T) :
    Γ ⊢[PRAAx] rawCorrected H q K p a b tp tn den A z ≐ rawCorrected T q K p a b tp tn den A z := by
  ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [h,.eqRefl q,.eqRefl K,.eqRefl p,.eqRefl a,.eqRefl b,.eqRefl tp,.eqRefl tn,.eqRefl den,.eqRefl A,.eqRefl z]
    using [subst_rawCorrected]

/-- At the literal signed report input for every prime-power modulus,
real abscissas in [1/2,1) have a uniform 1/16 lower bound. -/
theorem scheduled_lower (d e J L a b tp tn : PTm n) (hp : Γ ⊢[PRAAx] prime d)
    (ha : Γ ⊢[PRAAx] le one a) (left : Γ ⊢[PRAAx] lt a b) (half : Γ ⊢[PRAAx] le b (two*a))
    (real : Γ ⊢[PRAAx] tp ≐ tn) :
    let q := pw d (succ e)
    Γ ⊢[PRAAx] lower (CountedDiskPrincipalMeshComparator.rawSample q J L a b tp tn b) one (num 16) := by
  intro q
  let k := PrincipalTaylorPrescribedBudget.prescribedStage q J L
  let s := PrincipalTaylorPrescribedAgreement.workingPrecision q J (CountedDiskPrincipalMeshComparator.precision q J L)
  let t := PrincipalTaylorPrescribedBudget.activeShell q J s k
  let F := unit (two*t)
  let C := pw d e*F
  let N := RawCharacterPrunedSampling.shortCutoff q t
  let B := GaussianRootSchedule.binaryLength q+two*t
  let P := RawCharacterPrunedSampling.inputPrecision s N
  let K := PrincipalTaylorOuterRows.samplingClock q J k B P b
  let A := anchor J
  let z := centeredQuery J a b tp tn b
  have hb := le_trans ha (le_of_lt left)
  have hd := le_trans Common.one_le_two hp.andE₁
  have hC := positive_product _ _ (pw_one_le hd e) (unit_positive (two*t))
  have factor : Γ ⊢[PRAAx] N ≐ d*C := (congrMul (pw_succ d e) (.eqRefl F)).eqTrans (by dsimp only [C]; ipra_ring)
  have clock := PrincipalRealPrimeMargin.rounding_budget q J L a b ha left
  have mid := PrincipalRealPrimeMargin.raw_lower J d C K P a b tp tn b hp hC ha (le_of_lt left) half hb real
    (le_congr (congrMul (.eqRefl _) (congrMul factor factor)) (.eqRefl _) clock)
  have raw := (PrincipalPowerReduction.corrected_at d e N K P a b tp tn b A z hp).eqTrans
    (cutoff_eq N (d*C) d K P a b tp tn b A z factor)
  exact lower_congr raw.eqSymm (.eqRefl _) (.eqRefl _) mid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealPrimePowerMargin
