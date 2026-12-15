import IPRADerivations.Algebra.FiniteSeries.RationalVectorFamily

/-! # A common prefactor for a normalized sum of weighted cyclic samples

The number of terms and averaging denominator are independent.
Each weight has integral coordinates at the chosen prime. -/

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

def vectorAveragePrefactor (s N X V T M : PTm n) :=
  weightedTable vectorFamily (scaleWeights (inverseNat M) (unitWeights T) T)
    (phaseData s N X V) T N
ipra_subst vectorAveragePrefactor [subst_weightedTable,subst_scaleWeights,subst_inverseNat,subst_unitWeights,
  subst_phaseData]

def vectorAverage (s N X V T M u : PTm n) :=
  unitWeight (rationalTrace (coordinateSum vectorSamples T (succ s)
    (pairT (phaseData (succ s) N X V) u)) s) M
ipra_subst vectorAverage [subst_unitWeight,subst_rationalTrace,subst_coordinateSum,subst_phaseData]

theorem integral_vector_average_prefactor (p s N X V T M : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (unit : Γ ⊢[PRAAx] neg (dvd p s))
    (hm : Γ ⊢[PRAAx] integral p (inverseNat M))
    (hx : Γ ⊢[PRAAx] integralRows p X T (succ s))
    (hv : Γ ⊢[PRAAx] integralMatrices p V T N (succ s)) :
    Γ ⊢[PRAAx] coefficients p (vectorAveragePrefactor s N X V T M) N :=
  weighted_table_integral vectorFamily _ _ _ _ _ hp
    (integral_scale_weights _ _ _ _ hp hm (unit_weights_integral _ _ hp))
    (integral_vector_family _ _ _ _ _ _ hp hs unit hx hv)

theorem vector_average_word (s d L X V T M B r e t c : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d) :
    let N := wordBlock d L
    Γ ⊢[PRAAx] vectorAverage s N X V T M (readParams d L B r e t c) ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L (vectorAveragePrefactor s N X V T M))
        B r e t) c := by
  intro N
  have terms := vector_word_terms s d L X V T B r e t c w ht
  exact (multiply_congr (rational_trace_sum _ _ _ _) (.eqRefl _)).eqTrans
    (averaged_word_sum vectorFamily (sampleTrace vectorSamples) _ _ _ _ _ _ _ _ _ _ _ M w ht terms)

#print axioms integral_vector_average_prefactor
#print axioms vector_average_word

end LeanProofs.IPRA.Algebra.FiniteSeries
