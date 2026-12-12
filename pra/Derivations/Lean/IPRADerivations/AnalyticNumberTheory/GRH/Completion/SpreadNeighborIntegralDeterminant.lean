import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCoprimeClearing
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant

/-! The Leibniz determinant of a matrix of signed integers is a
signed integer. This works with noncanonical Gaussian entries,
including the columns read from a marked inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (parity_cases digit_bound subst_count)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)
open GaussianScalarDeterminant (scalarDet scalar_leibniz signed_body_at factor_body_at rawProduct
  factorBody subst_factorData)
open SourceCoefficientReductionSignedScalar (signed_one signed_neg)
open SpreadNeighborIntegral (integer subst_integer integral subst_integral)
open SpreadNeighborIntegralProduct (multiply total)
open SpreadNeighborDiscriminantScalar (integer_signed)
open SpreadNeighborCoprimeClearing (replace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem one_integral : Γ ⊢[PRAAx] integer (GaussianRationalSyntheticDivision.qone : PTm n) :=
  replace signed_one (integer_signed _ _)

theorem sign (N w : PTm n) : Γ ⊢[PRAAx] integer (signPoint N w) := by
  ipra_rcases parity_cases N w as h | h
  · exact replace (sign_even _ _ h).eqSymm one_integral
  ipra_rw [sign_odd _ _ h,signed_one.eqSymm,signed_neg] using [subst_integer,
    GaussianRationalMetric.subst_qnegative]
  exact integer_signed _ _

theorem product (f : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integer (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] integer (qprod f N x) := by
  ipra_induct_upto N (trivial) using [subst_integer,subst_qprod]
  · exact replace (product_zero _ _).eqSymm one_integral
  · ipra_step [ih,hj] using [subst_integer,subst_qprod]
    ipra_rw [product_succ] using [subst_integer]
    exact multiply ih (h.allOpen.wk2.impE hj)

theorem term {A N : PTm n} (h : Γ ⊢[PRAAx] integral A N) (w : PTm n) :
    Γ ⊢[PRAAx] integer (rawProduct A N w) := by
  apply product
  ipra_enter [hi] with [h] using [subst_integer,subst_integral,subst_factorData]
  ipra_rw [factor_body_at] using [subst_integer]
  exact SpreadNeighborResidueMatrix.entry h (digit_bound _ _ _ hi) hi

theorem determinant {A N : PTm n} (h : Γ ⊢[PRAAx] integral A N) :
    Γ ⊢[PRAAx] integer (scalarDet A N) := by
  refine replace (scalar_leibniz _ _).eqSymm ?_
  apply total
  ipra_enter [_hi] with [h] using [subst_integer,subst_integral,subst_count]
  ipra_rw [signed_body_at] using [subst_integer]
  exact multiply (sign _ _) (term h _)

#print axioms determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralDeterminant
