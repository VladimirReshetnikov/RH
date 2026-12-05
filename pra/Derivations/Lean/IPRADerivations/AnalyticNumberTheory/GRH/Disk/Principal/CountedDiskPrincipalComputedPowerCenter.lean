import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalFixedPrimePowerBand
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralEulerWindow
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! A computed least-prime-factor and valuation test pays the wider
real-axis center floor directly for a variable report modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalComputedPowerCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime lpf)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (lpf_prime' lpf_dvd' prime_dvd_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrVal not_dvd_prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open CountedDiskPrincipalMeshComparator (rawSample precision)
open CountedDiskPrincipalMeshBudget (meshExponent)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRootSchedule (subst_binaryLength)
open PrincipalRegularizedCofinalTail (subst_rawCorrected)
open PrincipalRightLiteralEulerWindow (subst_prescribedStage subst_workingPrecision subst_activeShell
  subst_shortCutoff subst_samplingClock)
open PrincipalTaylorPrescribedAcceptance (subst_majorantBits)
open QuarticTaylorCoefficientProgram (subst_anchor)
open RetainedLocalEvaluatorAgreement (subst_centeredQuery)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def candidate (q : PTm n) : PTm n :=
  let d := lpf q
  pw d (succ (pred (val d q)))

/-- The computed representation agrees exactly with every actual
positive power of a prime, even though the exponent is not an input. -/
theorem candidate_at_power (d e : PTm n) (hp : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] candidate (pw d (succ e)) ≐ pw d (succ e) := by
  let q := pw d (succ e)
  let p := lpf q
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁
    (le_congr (one_mul d) (pw_succ d e).eqSymm
      (mul_le_mul_right d (pw_one_le (le_trans Common.one_le_two hp.andE₁) e)))
  have hprime : Γ ⊢[PRAAx] prime p := lpf_prime' hq
  have factor : Γ ⊢[PRAAx] dvd p d := prime_dvd_pw hprime (lpf_dvd' hq)
  have equal : Γ ⊢[PRAAx] p ≐ d :=
    (eq_or_ne p d).orE Prf.hyp0
      (.botE _ (.impE (not_dvd_prime hprime.wk hp.wk Prf.hyp0) factor.wk))
  have e' : Γ ⊢[PRAAx] val p q ≐ succ e :=
    (congrVal equal (.eqRefl q)).eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt.val_pw (succ e) hp.andE₁)
  exact congrPw equal (congrSucc ((congrPred e').eqTrans (pred_succ e)))

private def center (q L a b : PTm n) : PTm n :=
  rawSample q zero L a b zero (b*zero) b

ipra_subst center [rawSample,precision,meshExponent,subst_majorantBits,subst_rawCorrected,subst_prescribedStage,
  subst_workingPrecision,subst_activeShell,subst_shortCutoff,subst_samplingClock,RawCharacterPrunedSampling.inputPrecision,
  subst_binaryLength,subst_anchor,subst_centeredQuery,two,one,PTm.subst_num,PTm.subst_zero,PTm.subst_succ]

private theorem center_congr {q q' : PTm n} (L a b : PTm n) (h : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] center q L a b ≐ center q' L a b := by
  ipra_congr (center (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h,.eqRefl L,.eqRefl a,.eqRefl b] using [subst_center]

/-- The computable prime-power test pays the stronger original
height-zero center floor at the actual variable modulus. -/
theorem floor_of_candidate (q L a b : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (matchPower : Γ ⊢[PRAAx] candidate q ≐ q)
    (ha : Γ ⊢[PRAAx] le one a) (right : Γ ⊢[PRAAx] lt a b) (left : Γ ⊢[PRAAx] le b (two*a)) :
    Γ ⊢[PRAAx] lower (rawSample q zero L a b zero (b*zero) b) one (num 16) := by
  have h := PrincipalRealPrimePowerMargin.scheduled_lower (lpf q) (pred (val (lpf q) q)) zero L a b zero (b*zero)
    (lpf_prime' hq) ha right left (mul_zero b).eqSymm
  exact lower_congr (center_congr L a b matchPower) (.eqRefl _) (.eqRefl _) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalComputedPowerCenter
