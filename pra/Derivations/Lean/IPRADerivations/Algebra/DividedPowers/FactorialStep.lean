import IPRADerivations.Algebra.DividedPowers.FactorialRows
import IPRADerivations.Algebra.DividedPowers.FactorialScalars
import IPRADerivations.Algebra.DividedPowers.TaylorEquations

/-! # Transport each right hand side to derivative coordinates

Both nonlinear terms are handled by the same convolution lemma.
All the operations are forward multiplications in the coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients
open LeanProofs.IPRA.Analysis.Products (fact)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_swap (q F r s A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F r (coeffScale q F s A) ≐
      coeffScale q F s (coeffScale q F r A) := by
  refine (scale_mul _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq).eqSymm)
  ipra_rw [mul_comm] using [subst_coeffScale]

theorem factorial_next_X (q F R S a H N i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] coeffScale q F (fact i) (nextX q F R S a H i) ≐
      nextX q F R S a (factorialRows q F N H) i := by
  have row := factorial_row_at q F N H i hi
  refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ ?_ ?_)
  · exact (scale_swap _ _ _ _ _ hq).eqTrans (scalar_right_congr _ _ _ (readY_row row).eqSymm)
  · exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (readX_row row).eqSymm)

theorem factorial_next_Y (q F R S a H N i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] coeffScale q F (fact i) (taylorY q F R S a H i) ≐
      nextY q F R S a (factorialRows q F N H) i := by
  have pos := le_trans Common.one_le_two hq
  have x := factorial_X_through q F N H i hi
  have y := readY_row (factorial_row_at q F N H i hi)
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ ?_ ?_)
  · refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans
      (sum_congr _ _ (factorial_unit_constant _ _ _ _ _ hq hF hR) ?_)
    exact (scale_swap _ _ _ _ _ pos).eqTrans
      (scalar_right_congr _ _ _ (factorial_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ pos hF x x))
  · refine (scale_swap _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ ?_)
    exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) y.eqSymm)

theorem factorial_next_V (q F b H N i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] coeffScale q F one b ≐ b)
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] coeffScale q F (fact i) (nextV q F b H i) ≐
      nextV q F b (factorialRows q F N H) i :=
  (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ (factorial_constant _ _ _ _ hb)
    (readX_row (factorial_row_at _ _ _ _ _ hi)).eqSymm)

theorem factorial_next_T (q F R S H N i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] coeffScale q F (fact i) (taylorT q F R S H i) ≐
      nextT q F R S (factorialRows q F N H) i := by
  refine (scale_swap _ _ _ _ _ hq).eqTrans (scalar_right_congr _ _ _ ?_)
  exact factorial_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF
    (factorial_T_through _ _ _ _ _ hi) (factorial_V_through _ _ _ _ _ hi)

#print axioms scale_swap
#print axioms factorial_next_X
#print axioms factorial_next_Y
#print axioms factorial_next_V
#print axioms factorial_next_T

end LeanProofs.IPRA.Algebra.DividedPowers
