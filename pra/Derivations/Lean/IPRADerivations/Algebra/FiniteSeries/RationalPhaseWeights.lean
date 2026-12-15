import IPRADerivations.Algebra.FiniteSeries.RationalVectorAverage
import IPRADerivations.Algebra.FiniteSeries.RationalPhaseAverage

/-! # Ordinary phase averages as vector averages

A phase exponent selects one basis vector. Equating the traces term
by term avoids imposing any condition on padding past the last sample. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (subst_coefficients)
open RationalAlgebra (multiply_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def phaseWeight : PTm 2 :=
  let m := fstT (var 1)
  rationalBasis m (rem (entry (sndT (var 1)) (var 0)) m)

def phaseWeights (m K T : PTm n) := sequence phaseWeight T (pairT m K)
ipra_subst phaseWeights [subst_sequence]

theorem phase_weight_at (m K T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] entry (phaseWeights m K T) i ≐ rationalBasis m (rem (entry K i) m) := by
  refine (sequence_decode phaseWeight hi).eqTrans ?_
  ipra_eval [phaseWeight,subst_rationalBasis,rem,subst_ap2,subst_entry]

theorem integral_phase_weights (p m K T : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRows p (phaseWeights m K T) T m := by
  unfold integralRows
  ipra_enter [hi] with [hp] using [subst_prime,subst_entry,subst_phaseWeights,subst_coefficients]
  ipra_rw [phase_weight_at _ _ _ _ hi] using [subst_coefficients]
  exact integral_rational_basis _ _ _ hp

private theorem vector_sample_congr (m N V u : PTm n) {X Y : PTm n} (e : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] vectorSample m N X V u ≐ vectorSample m N Y V u := by
  ipra_rw [e] using [subst_vectorSample]

theorem phase_vector_sample (m N K V u T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] inst2 phaseSamples i (pairT (phaseData m N K V) u) ≐
      inst2 vectorSamples i (pairT (phaseData m N (phaseWeights m K T) V) u) := by
  refine (phase_sample_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (vector_sample_at _ _ _ _ _ _).eqSymm)
  exact vector_sample_congr _ _ _ _ (phase_weight_at _ _ _ _ hi).eqSymm

theorem phase_average_as_vector (s N K V T M u : PTm n) :
    Γ ⊢[PRAAx] phaseAverage s N K V T M u ≐
      vectorAverage s N (phaseWeights (succ s) K T) V T M u := by
  refine multiply_congr ((rational_trace_sum _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (rational_trace_sum _ _ _ _).eqSymm)) (.eqRefl _)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_phaseData,subst_phaseWeights]
  refine (sample_trace_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (sample_trace_at _ _ _ _).eqSymm)
  exact rational_trace_congr _ (phase_vector_sample _ _ _ _ _ _ _ hi)

#print axioms integral_phase_weights
#print axioms phase_average_as_vector

end LeanProofs.IPRA.Algebra.FiniteSeries
