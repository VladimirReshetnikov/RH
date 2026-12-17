import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion

/-! # Evaluation against a column of successive powers

A row listing coefficients in increasing degree order evaluates by
multiplication with a single column. The corresponding Horner buffer
stores the same coefficients in descending order.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPowerColumn

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (evaluate)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalPowerExpansion (term_body_at subst_data)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 3 := power (var 2) (var 0)

def powerColumn (z W : PTm n) : PTm n := table body W one z
ipra_subst powerColumn [subst_table]

theorem power_column_at (z W i : PTm n) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] cell (powerColumn z W) i zero ≐ power z i := by
  simpa [powerColumn, body] using table_lookup body W one z i zero hi (le_refl _)

theorem power_dot (z C P H i : PTm n) (hlen : Γ ⊢[PRAAx] length P ≐ succ H)
    (hrow : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ H)) ⟶
      cell (Syn.shift C) (Syn.shift i) (var 0) ≐ entry (Syn.shift P) (monus (Syn.shift H) (var 0)))) :
    Γ ⊢[PRAAx] scalarDot C (powerColumn z (succ H)) (succ H) i zero ≐ evaluate P z := by
  refine Prf.eqTrans ?_ (evaluate_power_sum P H z hlen).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_data, subst_scalarData, subst_powerColumn]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (hrow.allOpen.wk.impE hj) (power_column_at _ _ _ hj)).eqTrans
      (term_body_at _ _ _ _).eqSymm)

#print axioms power_column_at
#print axioms power_dot

end LeanProofs.IPRA.Analysis.GaussianPowerColumn
