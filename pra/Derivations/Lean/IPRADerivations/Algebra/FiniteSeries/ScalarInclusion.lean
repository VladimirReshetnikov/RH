import IPRADerivations.Algebra.FiniteSeries.EvaluationHom
import IPRADerivations.Algebra.FiniteSeries.ScalarJetProduct

/-! # The scalars of a packet as the image of the dual numbers

The packet `𝔇 = (ℤ/q)[ε]/(ε²)` is the weighted packet of degree two with
relation `ε² = 0`. Evaluation at the zero element of any monic packet `𝔅` of
the same modulus is a coefficient homomorphism `𝔇 → 𝔅` (`scalar_hom`), and
its value on a vector `B` is the scalar `B₀·1` (`scalar_hom_value`).

So the image of this homomorphism is exactly the scalars of `𝔅`. A
construction that commutes with coefficient homomorphisms and is carried out
over `𝔇` therefore has scalar values in `𝔅`; this is used for the division
of polynomials with scalar coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open MonicCoefficients (monic_eval_weighted_hom)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem zero_power_succ (q J r s k : PTm n) :
    Γ ⊢[PRAAx] coeffPower q J r s (coeffZero q J) (succ k) ≐ coeffZero q J :=
  (coeff_power_succ q J r s (coeffZero q J) k).eqTrans (Coefficients.empty_product q J r s _)

/-- Evaluation at zero is a coefficient homomorphism from the dual numbers. -/
theorem scalar_hom (q S₂ J r s : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) :
    Γ ⊢[PRAAx] coeffHom packedEvalBody q two (weightedRoot q zero zero) S₂ q J r s
      (packedEvalData q J r s (coeffZero q J) two) :=
  monic_eval_weighted_hom q zero two S₂ zero J r s (coeffZero q J) hq (le_refl two) hJ hr
    ((zero_power_succ q J r s one).eqTrans
      (scale_by_zero q J _ (le_trans Common.one_le_two hq)).eqSymm)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- The value of evaluation at zero on a vector `B` is `B₀·1`. -/
theorem scalar_hom_value (q J r s B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q J r s (coeffZero q J) two B ≐
      coeffScale q J (entry B zero) (coeffUnit q J r s) := by
  have t0 : Γ ⊢[PRAAx] inst2 packedEvalTerm zero (crossData q J r s (coeffZero q J) B zero) ≐
      coeffScale q J (entry B zero) (coeffUnit q J r s) :=
    (monic_eval_term q J r s (coeffZero q J) B zero).eqTrans
      (scalar_right_congr q J _ (coeff_power_zero q J r s (coeffZero q J)))
  have t1 : Γ ⊢[PRAAx] inst2 packedEvalTerm one (crossData q J r s (coeffZero q J) B zero) ≐
      coeffZero q J :=
    (monic_eval_term q J r s (coeffZero q J) B one).eqTrans
      ((scalar_right_congr q J _ (zero_power_succ q J r s zero)).eqTrans
        (Coefficients.scalar_zero_vec q J _))
  unfold packedEval
  refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
  refine (sum_congr q J ((coeff_sum_succ _ _ _ _ _).eqTrans
    (sum_congr q J (coeff_sum_zero _ _ _ _) t0)) t1).eqTrans ?_
  refine (sum_congr q J (zero_scalar q J _ _ hq) (.eqRefl _)).eqTrans ?_
  exact (add_comm_vec q J _ _).eqTrans (zero_scalar q J _ _ hq)

#print axioms scalar_hom
#print axioms scalar_hom_value

end LeanProofs.IPRA.Algebra.FiniteSeries
