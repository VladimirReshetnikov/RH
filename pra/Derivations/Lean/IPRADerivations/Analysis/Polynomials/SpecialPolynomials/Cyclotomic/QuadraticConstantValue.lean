import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalConstantValue
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticEvaluation

/-! # Constants in the quadratic presentation -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicConstant (constant)
open SpreadNeighborIntegralResidue (holds)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q m X a : PTm n}

theorem quadratic_value_constant (F R S W B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (read : Γ ⊢[PRAAx] holds (embed X) q a) :
    Γ ⊢[PRAAx] quadraticValue q F R S W B m (constant X m) (constant scalarZero m) ≐
      coeffScale q F a (coeffUnit q F R S) := by
  unfold quadraticValue
  ipra_rw [constant_row_value F R S W hq hm read,zero_value F R S W hq hm,empty_product]
    using [subst_coeffAdd,subst_coeffMul]
  exact (add_comm_vec _ _ _ _).eqTrans (empty_add_scale _ _ _ hq)

#print axioms quadratic_value_constant

end LeanProofs.IPRA.Analysis.RationalMonicAction
