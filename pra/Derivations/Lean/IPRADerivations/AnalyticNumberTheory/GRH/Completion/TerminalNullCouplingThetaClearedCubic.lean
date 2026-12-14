import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeCube
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.DividedPowers.CurveCubic

/-! # The translated cubic after factorial clearing

Multiply the identity of raw derivatives at order i by the weight
of that order. The weighted tables satisfy the usual Cauchy product
identity even when i! has no inverse in the coefficient packet. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_x_normal (p k F R S a b N i : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hi : Γ ⊢[PRAAx] le i N) :
    let x := inst2 readX i (clearedCurve p k F R S a b N)
    Γ ⊢[PRAAx] coeffScale (pw p k) F one x ≐ x := by
  have row := readX_row (derivative_row_at p k F N (curveHistory (pw p k) F R S a b N) i hi)
  refine (scalar_right_congr _ _ _ row).eqTrans (Prf.eqTrans ?_ row.eqSymm)
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [one_mul] using [subst_coeffScale]

theorem cleared_cubic (p k F R S a b N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hi : Γ ⊢[PRAAx] le i N) :
    let q := pw p k
    let C := clearedCurve p k F R S a b N
    Γ ⊢[PRAAx] coeffAdd q F (cauchy readY readY q F R S C C i)
        (coeffMul q F R S a (cauchy readX readY q F R S C C i)) ≐
      coeffAdd q F (inst2 readX i C)
        (cauchy (FiniteSeries.productBody readX readX) readX q F R S (FiniteSeries.productData q F R S C C) C i) := by
  intro q C
  let H := curveHistory q F R S a b N
  let w := weight p k (i+i) i
  have pos := le_trans Common.one_le_two hq
  have x := derivative_X_through p k F N H i hi
  have y := derivative_Y_through p k F N H i hi
  have yy := derivative_convolution _ _ _ _ _ _ _ R S _ _ _ _ _ hp hF y y
  have xy := derivative_convolution _ _ _ _ _ _ _ R S _ _ _ _ _ hp hF x y
  have left : Γ ⊢[PRAAx] coeffScale q F w (curveLeft q F R S a H i) ≐
      coeffAdd q F (cauchy readY readY q F R S C C i)
        (coeffMul q F R S a (cauchy readX readY q F R S C C i)) := by
    refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ yy ?_)
    exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) xy)
  have raw := curve_history_cubic q F R S a b N i hq hF hR hi
  refine left.eqSymm.eqTrans ((scalar_right_congr _ _ _ raw).eqTrans ?_)
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ ?_ (derivative_XXX _ _ _ _ _ _ _ _ hp hF hi))
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (readX_row (derivative_row_at p k F N H i hi)).eqSymm).eqTrans ?_
  exact (monic_unit_action q F R S _ hq hF hR).eqTrans (cleared_x_normal _ _ _ _ _ _ _ _ _ pos hi)

#print axioms cleared_x_normal
#print axioms cleared_cubic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
