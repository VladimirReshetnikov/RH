import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedPolynomial
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter

/-! # Rescaling a list of rational weights by a common factor

A denominator of the form (b²)^r is a unit at every prime not dividing b.
Both the dimension r and the list length may be internal numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalConvolutionLinear

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalNaturalFractions (inverseNat unitWeight)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize
  integral_sum integralTerms)
open RationalPolynomialPrimeIntegral (coefficients read subst_coefficients)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaleBody : PTm 2 :=
  multiply (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def scaleWeights (z W T : PTm n) := sequence scaleBody T (pairT z W)
ipra_subst scaleWeights [subst_sequence]

theorem scale_weight_at (z W T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] entry (scaleWeights z W T) i ≐ multiply z (entry W i) := by
  refine (sequence_decode scaleBody hi).eqTrans ?_
  ipra_eval [scaleBody,subst_multiply,subst_entry]

theorem integral_scale_weights (p z W T : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] integral p z) (hw : Γ ⊢[PRAAx] coefficients p W T) :
    Γ ⊢[PRAAx] coefficients p (scaleWeights z W T) T := by
  unfold coefficients
  ipra_enter [hi] with [hp,hz,hw] using [Fermat.subst_prime,subst_coefficients,subst_integral,
    subst_entry,subst_scaleWeights]
  exact integral_congr _ (scale_weight_at _ _ _ _ hi)
    (integral_multiply _ _ _ hp hz (read _ _ _ _ hw hi))

theorem integral_inverse_square_power (p b r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le one b) (unit : Γ ⊢[PRAAx] neg (dvd p b)) :
    Γ ⊢[PRAAx] integral p (inverseNat (pw (b*b) r)) := by
  refine integral_normalize _ _ _ hp (pw_one_le (Common.one_le_mul _ _ hb hb) r)
    (ModularArithmetic.prime_not_dvd_power _ _ _ hp ?_)
  exact .impI (.orE (euclid_lemma_at hp.wk .hyp0) (unit.wk.wk.impE .hyp0) (unit.wk.wk.impE .hyp0))

theorem integral_average (g : PTm 2) (p b r T y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le one b) (unit : Γ ⊢[PRAAx] neg (dvd p b))
    (h : Γ ⊢[PRAAx] integralTerms g p y T) :
    Γ ⊢[PRAAx] integral p (unitWeight (RationalFiniteSum.sum g T y) (pw (b*b) r)) :=
  integral_multiply _ _ _ hp (integral_sum g _ _ _ hp h) (integral_inverse_square_power _ _ _ hp hb unit)

#print axioms scale_weight_at
#print axioms integral_scale_weights
#print axioms integral_inverse_square_power
#print axioms integral_average

end LeanProofs.IPRA.Analysis.RationalConvolutionLinear
