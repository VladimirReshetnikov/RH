import IPRADerivations.Algebra.FiniteSeries.RationalPhaseFamily

/-! # One scalar prefactor for a trace of cyclically shifted samples

Sum the vectors, take a normalized trace and divide by M. One table
works for all words, all shared right factors and all powers. Its
integrality requires only the two scalar denominators and the original
vector coefficients to be integral at the chosen prime. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalNaturalFractions (inverseNat unitWeight subst_inverseNat subst_unitWeight)
open RationalConvolutionLinear (scaleWeights weightedTable weighted_table_integral integral_scale_weights
  subst_scaleWeights subst_weightedTable)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalDeterminantPrimeIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phasePrefactor (s N K V T M : PTm n) :=
  weightedTable traceFamily (scaleWeights (inverseNat M) (unitWeights T) T)
    (traceFamilyData s (phaseFamily (succ s) N K V T) N) T N
ipra_subst phasePrefactor [subst_weightedTable,subst_scaleWeights,subst_inverseNat,subst_unitWeights,
  subst_traceFamilyData,subst_phaseFamily]

def phaseAverage (s N K V T M u : PTm n) :=
  unitWeight (rationalTrace (coordinateSum phaseSamples T (succ s)
    (pairT (phaseData (succ s) N K V) u)) s) M
ipra_subst phaseAverage [subst_unitWeight,subst_rationalTrace,subst_coordinateSum,subst_phaseData]

theorem integral_phase_prefactor (p s N K V T M : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (unit : Γ ⊢[PRAAx] neg (dvd p s))
    (hm : Γ ⊢[PRAAx] integral p (inverseNat M))
    (hv : Γ ⊢[PRAAx] integralMatrices p V T N (succ s)) :
    Γ ⊢[PRAAx] coefficients p (phasePrefactor s N K V T M) N :=
  weighted_table_integral traceFamily _ _ _ _ _ hp
    (integral_scale_weights _ _ _ _ hp hm (unit_weights_integral _ _ hp))
    (integral_trace_family _ _ _ _ _ hp hs unit (integral_phase_family _ _ _ _ _ _ hp hv))

theorem phase_average_word (s d L K V T M B r e t c : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d) :
    let N := wordBlock d L
    Γ ⊢[PRAAx] phaseAverage s N K V T M (readParams d L B r e t c) ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L (phasePrefactor s N K V T M))
        B r e t) c := by
  intro N
  have terms := matrix_trace_terms phaseSamples s d L _ T B r e t c _ w ht
    (phase_sample_terms s d L N K V T B r e t c)
  exact (multiply_congr (rational_trace_sum _ _ _ _) (.eqRefl _)).eqTrans
    (averaged_word_sum traceFamily (sampleTrace phaseSamples) _ _ _ _ _ _ _ _ _ _ _ M w ht terms)

#print axioms integral_phase_prefactor
#print axioms phase_average_word

end LeanProofs.IPRA.Algebra.FiniteSeries
