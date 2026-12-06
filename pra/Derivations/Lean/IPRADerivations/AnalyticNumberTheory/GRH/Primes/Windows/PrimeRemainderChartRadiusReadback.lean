import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeshRadius

/-! Scoped substitutions for the fixed coarse and fine chart radii. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartRadiusReadback

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderOriginalGermJet (principalThreshold retainedThreshold)
open PrimeRemainderPhysicalLocalTail (fineThreshold)
open PrimeRemainderPoleDerivativeChart (principalPairCap retainedPairCap)
open PrimeRemainderPrincipalRealLogDerivative (collarScale)
open RetainedAxisCenter (centerDenominator)

variable {n m : ℕ}

private theorem subst_principal_pair_cap (σ : Fin n → PTm m) (q J : PTm n) :
    Syn.subst σ (principalPairCap q J) = principalPairCap (Syn.subst σ q) (Syn.subst σ J) := by
  simp [principalPairCap,PrimeRemainderOriginalChartNormalization.principalCap,
    PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap,PrincipalRightUniformDerivative.outerNumerator,
    PrincipalRightUniformDerivative.innerNumerator,PTm.subst_num]

private theorem subst_collar (σ : Fin n → PTm m) (q J : PTm n) :
    Syn.subst σ (collarScale q J) = collarScale (Syn.subst σ q) (Syn.subst σ J) := by
  simp [collarScale,PrimeRemainderPrincipalRealLogDerivative.poleDenominator,
    PrincipalRightUniformDerivative.valueCap,PrincipalRightUniformDerivative.derivativeCap,
    PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap,
    PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,PTm.subst_num]

theorem subst_coarseFloor (σ : Fin n → PTm m) (q d J g : PTm n) :
    Syn.subst σ (coarseFloor q d J g) = coarseFloor (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ g) := by
  simp [coarseFloor,principalThreshold,retainedThreshold,subst_collar,subst_principal_pair_cap,
    PrimeRemainderPhysicalGermScale.meshThreshold,PrimeRemainderShiftedQuotientJet.shiftDenominator,
    PrimeRemainderGermDerivative.coefficientCap,PTm.subst_num]

theorem subst_fineFloor (σ : Fin n → PTm m) (q d J T : PTm n) :
    Syn.subst σ (fineFloor q d J T) = fineFloor (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ T) := by
  let floor {k : ℕ} (q d J T : PTm k) :=
    T*(two*collarScale q J+(fineThreshold (principalPairCap q J) (num 8*q) (num 16)+
      (fineThreshold (retainedPairCap q J) (centerDenominator q J) (num 256)+
        fineThreshold (retainedPairCap (q*d) J) (centerDenominator (q*d) J) (num 256))))
  change Syn.subst σ (floor q d J T) = floor (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ T)
  simp [floor,subst_collar,subst_principal_pair_cap,PTm.subst_num]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartRadiusReadback
