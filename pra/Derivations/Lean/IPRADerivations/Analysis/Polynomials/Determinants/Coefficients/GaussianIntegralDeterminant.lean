import IPRADerivations.Analysis.Polynomials.Products.GaussianIntegralProduct

/-! # Integer coefficients of a polynomial determinant

Each stage of a permutation word multiplies the preceding buffer by one
matrix entry. The Leibniz sum then uses only integer signs and addition.
The coefficient bound does not require a shape or a pivot hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianIntegralDeterminant

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)
open GaussianIntegralProduct (singleton_integral product_prefix_integral)
open GaussianPolynomialDeterminant (coefficientTerm coefficientSum coefficient_body_at
  coefficient_leibniz determinant subst_determinant)
open GaussianPolynomialDeterminantTerms (cell subst_cell stage subst_stage stage_zero stage_succ)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open SourceCoefficientReductionIntegerReading (integral_congr integral_mul integral_sum)
open SourceCoefficientReductionIntegralCoefficients
  (integral_sign prefixIntegral subst_prefixIntegral prefix_integral_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralRow (M m L i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    prefixIntegral (cell (Syn.shift M) (Syn.shift i) (var 0)) (Syn.shift L))

def integralTable (M m L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    integralRow (Syn.shift M) (Syn.shift m) (Syn.shift L) (var 0))

ipra_subst integralRow [Syn.subst_shift,Syn.shift_subst,subst_prefixIntegral,subst_cell]
ipra_subst integralTable [Syn.subst_shift,Syn.shift_subst,subst_integralRow]

theorem integralTable_at {M m L i j : PTm n} (h : Γ ⊢[PRAAx] integralTable M m L)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] prefixIntegral (cell M i j) L := by
  ipra_elim h at i with [hi] using [integralTable,subst_integralRow]
    at j with [hj] using [integralRow,subst_prefixIntegral,subst_cell]

theorem stage_prefix_integral (M m L w j : PTm n) (h : Γ ⊢[PRAAx] integralTable M m L)
    (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] prefixIntegral (stage M m L w j) (j*L) := by
  ipra_binduct_upto j using [subst_prefixIntegral,subst_stage]
  · ipra_rw [stage_zero,zero_mul] using [subst_prefixIntegral]
    exact singleton_integral
  · ipra_step [ih,hi] with [h,hj] using [subst_integralTable,subst_prefixIntegral,subst_stage]
    have bound := lt_of_lt_of_le hi hj
    ipra_rw [stage_succ,succ_mul] using [subst_prefixIntegral]
    exact product_prefix_integral _ _ _ _ ih
      (integralTable_at h (digit_bound _ _ _ bound) bound)

theorem determinant_prefix_integral (M m L : PTm n) (h : Γ ⊢[PRAAx] integralTable M m L) :
    Γ ⊢[PRAAx] prefixIntegral (determinant M m L) (m*L) := by
  unfold prefixIntegral
  ipra_enter [hi] with [h] using [subst_integralTable,subst_determinant]
  refine integral_congr ((exponent_inside _ _ _ (Order.le_of_lt_succ hi)).eqTrans
    (coefficient_leibniz _ _ _ _ (Common.monus_le_self _ _))).eqSymm ?_
  unfold coefficientSum
  refine integral_sum _ _ _ ?_
  ipra_enter [_ht] with [hi,h] using [subst_integralTable,GaussianPolynomialDeterminantTerms.subst_data]
  refine integral_congr (coefficient_body_at _ _ _ (var 0) _).eqSymm ?_
  unfold coefficientTerm
  exact integral_mul _ _ (integral_sign _ _) (integral_congr
    (exponent_inside _ _ _ (Order.le_of_lt_succ hi))
    (prefix_integral_at _ _ _ (stage_prefix_integral _ _ _ _ _ h (le_refl _)) hi))

#print axioms integralTable_at
#print axioms stage_prefix_integral
#print axioms determinant_prefix_integral

end LeanProofs.IPRA.Analysis.GaussianIntegralDeterminant
