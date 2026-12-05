import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalLocalReadback

/-! Substitution laws for the actual local chart programs used in finite
families of original principal and retained rows. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalChartSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalPolynomialBuffers (added appendZero leftPad)
open GaussianRationalGridCoefficientEquality (difference)

variable {n m : ℕ}

ipra_subst CountedDiskPrincipalPoleCollar.polePoint
ipra_subst PrimeRemainderNormalizedChart.physicalChart
ipra_subst PrimeRemainderOriginalChartNormalization.retainedChart
ipra_subst PrimeRemainderPoleDerivativeChart.retainedNumerator
ipra_subst PrimeRemainderPoleDerivativeChart.retainedDenominator
ipra_subst PrimeRemainderPhysicalGermScale.numeratorInput [GaussianRationalReciprocal.qone]
ipra_subst PrimeRemainderPhysicalGermScale.denominatorInput
ipra_subst PrimeRemainderPhysicalGermScale.normalizedSample
ipra_subst PrimeRemainderChartCenter.retainedTable
ipra_subst PrimeRemainderPhysicalLocalTail.physicalPoint

private theorem numerator_def (P Q dP dQ : PTm n) :
    PrimeRemainderGermPolynomial.numerator P Q dP dQ =
      difference (leftPad (scaled (GaussianRationalSyntheticDivision.quotient P qzero dP) (evaluate Q qzero)) (succ dQ))
        (leftPad (scaled (added (leftPad (GaussianRationalSyntheticDivision.quotient Q qzero dQ) one) Q (succ dQ))
          (evaluate P qzero)) dP) (dP+dQ) := rfl

private theorem denominator_def (Q dQ : PTm n) :
    PrimeRemainderGermPolynomial.denominator Q dQ =
      scaled (added (leftPad Q one) (appendZero Q) (succ (succ dQ))) (evaluate Q qzero) := rfl

@[simp] theorem subst_numerator (σ : Fin n → PTm m) (P Q dP dQ : PTm n) :
    Syn.subst σ (PrimeRemainderGermPolynomial.numerator P Q dP dQ) =
      PrimeRemainderGermPolynomial.numerator (Syn.subst σ P) (Syn.subst σ Q) (Syn.subst σ dP) (Syn.subst σ dQ) := by
  simp [numerator_def]

@[simp] theorem subst_denominator (σ : Fin n → PTm m) (Q dQ : PTm n) :
    Syn.subst σ (PrimeRemainderGermPolynomial.denominator Q dQ) =
      PrimeRemainderGermPolynomial.denominator (Syn.subst σ Q) (Syn.subst σ dQ) := by
  simp [denominator_def]

ipra_subst PrimeRemainderPhysicalLocalTail.canceledNumerator
ipra_subst PrimeRemainderPhysicalLocalTail.canceledDenominator
ipra_subst PrimeRemainderComputedQuotientTail.quotientTable
ipra_subst PrimeRemainderLocalQuotientTail.localTable
ipra_subst PrimeRemainderPhysicalLocalTail.physicalLocalTable
ipra_subst PrimeRemainderPhysicalLocalTail.physicalLocalTruncation
ipra_subst PrimeRemainderOriginalLocalTail.retainedLocalTruncation
ipra_subst PrimeRemainderCenteredQuotient.shiftedDenominator [GaussianRationalReciprocal.qone]
ipra_subst PrimeRemainderOriginalLocalReadback.canceledObservation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalChartSubstitution
