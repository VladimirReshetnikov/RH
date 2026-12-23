import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticEvaluation

/-! # Affine combinations of two quadratic coefficient rows

Evaluation respects componentwise addition and scalar multiples for
any pair of evaluation points. No relation for either point is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows)
open RationalGaussianEmbedding (embed scalarOne)
open SpreadNeighborIntegralResidue (holds)
open TerminalVacuumCyclotomicAffineRows (affineRows)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q m G H K L A a : PTm n}

theorem quadratic_value_affine (F R S W B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero)
    (u : Γ ⊢[PRAAx] integerRows K m zero) (w : Γ ⊢[PRAAx] integerRows L m zero)
    (scale : Γ ⊢[PRAAx] holds (embed A) q a) :
    let E := quadraticValue q F R S W B m
    Γ ⊢[PRAAx] E (affineRows G K A m) (affineRows H L A m) ≐
      coeffAdd q F (E G H) (coeffScale q F a (E K L)) := by
  dsimp only [quadraticValue]
  ipra_rw [affine_value F R S W hq g u scale,affine_value F R S W hq h w scale,
    mul_add_vec _ _ _ _ _ _ _ hq,coeff_scalar_right _ _ _ _ _ _ _ hq hF,scalar_sum_vec _ _ _ _ _ hq]
    using [subst_coeffAdd,subst_coeffMul]
  exact coeff_add_interchange _ _ _ _ _ _ hq

theorem quadratic_value_add (F R S W B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero)
    (u : Γ ⊢[PRAAx] integerRows K m zero) (w : Γ ⊢[PRAAx] integerRows L m zero) :
    let E := quadraticValue q F R S W B m
    Γ ⊢[PRAAx] E (affineRows G K scalarOne m) (affineRows H L scalarOne m) ≐
      coeffAdd q F (E G H) (E K L) := by
  dsimp only [quadraticValue]
  ipra_rw [add_value F R S W hq g u,add_value F R S W hq h w,mul_add_vec _ _ _ _ _ _ _ hq]
    using [subst_coeffAdd,subst_coeffMul]
  exact coeff_add_interchange _ _ _ _ _ _ hq

#print axioms quadratic_value_affine
#print axioms quadratic_value_add

end LeanProofs.IPRA.Analysis.RationalMonicAction
