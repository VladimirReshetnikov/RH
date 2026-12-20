import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerEvaluation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail

/-! # Evaluate a row of a padded polynomial table

The columns are indexed by exponents in increasing order. A single
column of Kronecker monomials evaluates every row at the same input,
even when the rows use different degree bounds.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianZeroTail
  (zeroTail sum_without_zero_tail)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
  (monomial subst_monomial point subst_point value terms term_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def columnBody : PTm 3 :=
  monomial (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0)

def monomialColumn (w b N W : PTm n) : PTm n :=
  table columnBody W one (point w b N)

ipra_subst monomialColumn [subst_table, subst_point]

theorem monomial_column_at (w b N W j : PTm n) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] cell (monomialColumn w b N W) j zero ≐ monomial w b N j := by
  ipra_table hj (le_refl _) [columnBody, point, subst_monomial]

theorem padded_value (w b N P d W : PTm n) (hd : Γ ⊢[PRAAx] le (succ d) W) :
    Γ ⊢[PRAAx] sum terms W (pairT (point w b N) (pairT P d)) ≐ value w b N P d := by
  refine sum_without_zero_tail _ _ _ _ hd ?_
  unfold zeroTail
  ipra_enter [_hw, hj] using [subst_point]
  exact (term_at _ _ _ _ _ (var 0)).eqTrans
    ((qmul_congr (.eqRefl _) (exponent_outside _ _ _ hj)).eqTrans (qmul_zero_right _))

/-- Evaluate a polynomial from any row containing its padded coefficients. -/
theorem value_dot (w b N P d W C i : PTm n) (hd : Γ ⊢[PRAAx] le (succ d) W)
    (row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift W) ⟶
      cell (Syn.shift C) (Syn.shift i) (var 0) ≐
        exponentCoefficient (Syn.shift P) (Syn.shift d) (var 0))) :
    Γ ⊢[PRAAx] value w b N P d ≐ scalarDot C (monomialColumn w b N W) W i zero := by
  refine (padded_value w b N P d W hd).eqSymm.eqTrans ?_
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_point, subst_monomialColumn, subst_scalarData]
  refine (term_at _ _ _ _ _ (var 0)).eqTrans ((qmul_commutative _ _).eqTrans ?_)
  exact (qmul_congr (row.allOpen.wk.impE hj).eqSymm (monomial_column_at _ _ _ _ _ hj).eqSymm).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm

#print axioms monomial_column_at
#print axioms value_dot

end LeanProofs.IPRA.Analysis.GaussianFillingAction
