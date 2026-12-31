import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSignedProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDifferentInverse
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceDifferent

/-! # Divisibility of the signed different column

For every positive modulus, testing the column after applying the
different matrix agrees with the power-basis remainder test used by
the trace lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicCompositeValues (phi_degree_positive)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicProgramTable (cyclotomicRow cyclotomic_row_length cyclotomic_row_shape)
open TerminalVacuumCyclotomicDifferent (different)
open RationalMonicAction (signed_product_criterion subst_coefficientsZero)
open RationalSignedPowerBasis (subst_polynomial)
open GaussianMonicTrace (subst_derivativeProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem different_column (f : ZB) (k x D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] Fm.iff (le one (ZB.testDiv (applyDifferent f) (rank k) (differentArgs k x) D))
      (dividesProduct f (succ k) x D) := by
  have hp := Common.one_le_succ (Γ := Γ) k
  unfold dividesProduct product
  ipra_rw [← cyclotomic_degree_phi _ hp] using
    [Fm.iff,subst_coefficientsZero,subst_derivativeProduct,subst_polynomial]
  exact signed_product_criterion f (cyclotomicRow (succ k)) (different k) (rank k) x D hd
    (phi_degree_positive _ hp) (cyclotomic_row_length _) (cyclotomic_row_shape _) (different_integers k)

#print axioms different_column

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
