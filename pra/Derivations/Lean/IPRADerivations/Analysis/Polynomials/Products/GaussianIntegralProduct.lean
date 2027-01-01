import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients

/-! # Integer coefficients in Gaussian rational polynomial buffers

The ascending coefficient reader returns zero beyond the specified
degree. This makes the convolution estimate valid for every split,
including those outside either of the two factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianIntegralProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalDegreeConvolution (degreeTerm degreeConvolution product_exponent_at_degree)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside)
open GaussianRationalMonicReduction (singleton singleton_lookup subst_singleton)
open GaussianRationalPolynomialProduct (product subst_product)
open GaussianRationalSyntheticDivision (qone subst_qone)
open SourceCoefficientReductionIntegerReading
  (integral integral_zero integral_one integral_congr integral_select integral_sum integral_mul)
open SourceCoefficientReductionIntegralCoefficients
  (prefixIntegral subst_prefixIntegral prefix_integral_at)
open private degree_body_at from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem singleton_integral : Γ ⊢[PRAAx] prefixIntegral (singleton (qone : PTm n)) zero := by
  unfold prefixIntegral
  ipra_enter [hi] using [subst_singleton,subst_qone]
  exact integral_congr ((exponent_inside _ _ _ (Order.le_of_lt_succ hi)).eqTrans
    ((entry_congr (.eqRefl _) (zero_monus _)).eqTrans (singleton_lookup _))).eqSymm integral_one

theorem prefix_integral_all (A d i : PTm n) (ha : Γ ⊢[PRAAx] prefixIntegral A d) :
    Γ ⊢[PRAAx] integral (exponentCoefficient A d i) := by
  ipra_cases (lt_or_le d i) as [outside,inside] with [ha]
  · exact integral_congr (exponent_outside _ _ _ outside).eqSymm integral_zero
  · exact prefix_integral_at _ _ _ ha (Order.lt_succ_of_le inside)

theorem convolution_integral (A B d e l : PTm n)
    (ha : Γ ⊢[PRAAx] prefixIntegral A d) (hb : Γ ⊢[PRAAx] prefixIntegral B e) :
    Γ ⊢[PRAAx] integral (degreeConvolution A B d e l) := by
  unfold degreeConvolution
  refine integral_sum _ _ _ ?_
  ipra_enter [hi] with [ha,hb] using [subst_prefixIntegral]
  refine integral_congr (degree_body_at _ _ _ _ _ (var 0)).eqSymm ?_
  unfold degreeTerm
  exact integral_select _ _ _ integral_zero (integral_mul _ _
    (integral_congr (exponent_inside _ _ (var 0) (Order.le_of_lt_succ hi))
      (prefix_integral_at _ _ (var 0) ha hi))
    (prefix_integral_all _ _ _ hb))

theorem product_prefix_integral (A B d e : PTm n)
    (ha : Γ ⊢[PRAAx] prefixIntegral A d) (hb : Γ ⊢[PRAAx] prefixIntegral B e) :
    Γ ⊢[PRAAx] prefixIntegral (product A B d e) (d+e) := by
  unfold prefixIntegral
  ipra_enter [hi] with [ha,hb] using [subst_prefixIntegral,subst_product]
  exact integral_congr (product_exponent_at_degree _ _ _ _ _ (Order.le_of_lt_succ hi)).eqSymm
    (convolution_integral _ _ _ _ _ ha hb)

#print axioms singleton_integral
#print axioms prefix_integral_all
#print axioms convolution_integral
#print axioms product_prefix_integral

end LeanProofs.IPRA.Analysis.GaussianIntegralProduct
