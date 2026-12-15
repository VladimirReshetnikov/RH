import IPRADerivations.Algebra.FiniteSeries.RationalTrace
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightScaling

/-! # Scalar linearity and prime integrality of rational traces

The coordinate array has length t+1. Scaling its entries can be done
before or after applying the normalized trace. Only the integrality
statement needs a unit divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalConvolutionLinear (scaleWeights subst_scaleWeights scale_weight_at)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalPrimeDivisibility (nat_integral)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_add multiply_negative add_congr
  negative_congr)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalDeterminantPrimeIntegral (integral integral_add integral_negative integral_multiply
  integral_normalize integral_sum integralTerms subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rational_at_one_scaled (z W m : PTm n) :
    Γ ⊢[PRAAx] rationalAtOne (scaleWeights z W m) m ≐ multiply z (rationalAtOne W m) := by
  refine Prf.eqTrans ?_ (sum_homogeneous (entry (var 1) (var 0)) m z W)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_scaleWeights]
  refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
  simp only [RationalFiniteSum.term,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact scale_weight_at _ _ _ _ hi

theorem rational_trace_scaled (z W t : PTm n) :
    Γ ⊢[PRAAx] rationalTrace (scaleWeights z W (succ t)) t ≐ multiply z (rationalTrace W t) := by
  unfold rationalTrace RationalNaturalFractions.unitWeight
  refine Prf.eqTrans ?_ (multiply_associative _ _ _)
  refine multiply_congr (Prf.eqTrans ?_ (multiply_add _ _ _).eqSymm) (.eqRefl _)
  exact add_congr
    ((multiply_congr (scale_weight_at _ _ _ _ (Common.one_le_succ t)) (.eqRefl _)).eqTrans
      (multiply_associative _ _ _))
    ((negative_congr (rational_at_one_scaled _ _ _)).eqTrans (multiply_negative _ _).eqSymm)

theorem rational_at_one_integral (p W m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] coefficients p W m) :
    Γ ⊢[PRAAx] integral p (rationalAtOne W m) := by
  refine integral_sum _ _ _ _ hp ?_
  simpa only [integralTerms,coefficients,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one] using hw

theorem rational_trace_integral (p W t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one t) (unit : Γ ⊢[PRAAx] neg (dvd p t))
    (hw : Γ ⊢[PRAAx] coefficients p W (succ t)) :
    Γ ⊢[PRAAx] integral p (rationalTrace W t) := by
  have head := RationalPolynomialPrimeIntegral.read _ _ _ _ hw (Common.one_le_succ t)
  exact integral_multiply _ _ _ hp
    (integral_add _ _ _ hp (integral_multiply _ _ _ hp head (nat_integral _ _ hp))
      (integral_negative _ _ hp (rational_at_one_integral _ _ _ hp hw)))
    (integral_normalize _ _ _ hp ht unit)

#print axioms rational_at_one_scaled
#print axioms rational_trace_scaled
#print axioms rational_at_one_integral
#print axioms rational_trace_integral

end LeanProofs.IPRA.Algebra.FiniteSeries
