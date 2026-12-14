import IPRADerivations.Algebra.DividedPowers.TaylorEquations
import IPRADerivations.Algebra.FiniteSeries.PrefixProduct
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # The tangent of the translated Y coordinate

In the ordinary Taylor recurrence Y′ = 1 + 3X² − aY, the initial row
gives X(0) = Y(0) = 0, so the constant term is one. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_y_zero (q F R S a H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (init : Γ ⊢[PRAAx] entry H zero ≐ curveInitial q F R S) :
    Γ ⊢[PRAAx] taylorY q F R S a H zero ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  have z := readX_row init
  have sq := (cauchy_zero readX readX q F R S H H pos).eqTrans
    ((mul_pair_congr _ _ _ _ z z).eqTrans (empty_product _ _ _ _ _))
  have lin := (mul_pair_congr q F R S (.eqRefl a) (readY_row init)).eqTrans (empty_product _ _ _ _ _)
  have unit := coeff_unit_one q F R S hq hF hR
  have add : Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffZero q F) ≐ coeffUnit q F R S :=
    (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _) unit.eqSymm).eqTrans
      ((zero_scalar _ _ _ _ pos).eqTrans unit))
  unfold taylorY
  refine (sum_congr _ _ ?_ ((scalar_right_congr _ _ _ lin).eqTrans (scalar_zero_vec _ _ _))).eqTrans add
  exact (sum_congr _ _ (constant_zero _ _ _) ((scalar_right_congr _ _ _ sq).eqTrans
    (scalar_zero_vec _ _ _))).eqTrans add

#print axioms taylor_y_zero

end LeanProofs.IPRA.Algebra.DividedPowers
